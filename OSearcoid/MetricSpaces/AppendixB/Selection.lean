import OSearcoid.MetricSpaces.AppendixB.Cardinality
import OSearcoid.MetricSpaces.AppendixB.Sets
import Mathlib.Data.Nat.Factorial.Basic

namespace OSearcoid.MetricSpaces.AppendixB

open Function Set
variable {X I : Type*}

def definition_b_18_1 (I X : Type*) [LinearOrder I] [Infinite I]
    (_order : EnumerativelyOrdered I) := I → X
abbrev SequenceOnOrderedDomain := definition_b_18_1

def p284_l31 [LinearOrder I] [Infinite I] (_order : EnumerativelyOrdered I)
    (sequence : I → X) := Bijective sequence
abbrev Enumeration := @p284_l31

theorem p284_l32 [LinearOrder I] [Infinite I] {order : EnumerativelyOrdered I}
    {sequence : I → X} (enumerates : p284_l31 order sequence) : Countable X := by
  letI := p284_l26 order
  exact enumerates.2.countable
abbrev AnEnumerationMakesTheTargetCountable := @p284_l32

theorem p284_l37 (S : Set ℕ) (infinite : S.Infinite) :
    Infinite S ∧ EnumerativelyOrdered S := by
  refine ⟨infinite_coe_iff.mpr infinite, ?_⟩
  intro A nonempty
  have least : ∃ x, IsLeast A x := by
    obtain ⟨x, member, minimal⟩ := wellFounded_lt.has_min A nonempty
    exact ⟨x, member, fun y inside => le_of_not_gt (minimal y inside)⟩
  refine ⟨?_, fun _ => least⟩
  rintro ⟨upper, bound⟩
  have finite : A.Finite := ((finite_Iic upper.val).preimage
    (Subtype.val_injective.injOn (s := (Subtype.val ⁻¹' Iic upper.val : Set S)))).subset
    (fun _ member => bound member)
  exact (theorem_b_6_4 finite nonempty).1
abbrev InfiniteSubsetsOfNaturalIndicesAreSequenceDomains := p284_l37

def definition_b_18_2 (sequence : ℕ → X) (positions : ℕ → ℕ)
    (_increasing : StrictMono positions) := sequence ∘ positions
abbrev SubsequenceByIncreasingPositions := @definition_b_18_2

abbrev definition_b_18_3 (n : ℕ+) (X : Type*) := Fin n.val → X
abbrev FiniteSequenceOfPositiveLength := definition_b_18_3

def definition_b_18_4 {K : Type*} [AddCommMonoid K] (terms : ℕ → K) (n : ℕ) :=
  ∑ i ∈ Finset.range (n + 1), terms i
abbrev SeriesOfPartialSums := @definition_b_18_4

def p285_l25 (n : ℕ+) := n.val ^ 2
abbrev SquareSequence := p285_l25

theorem p285_l26 : Nat.factorial 0 = 1 ∧
    ∀ n : ℕ, Nat.factorial (n + 1) = (n + 1) * Nat.factorial n :=
  ⟨rfl, Nat.factorial_succ⟩
abbrev RecursiveProductSequence := p285_l26

theorem p286_l05 (first : X) (step : ℕ → X → X) :
    ∃! s : ℕ → X, s 0 = first ∧ ∀ n, s (n + 1) = step n (s n) := by
  refine ⟨Nat.rec first step, ⟨rfl, fun _ => rfl⟩, ?_⟩
  rintro s ⟨initial, rule⟩
  funext n
  induction n with
  | zero => exact initial
  | succ n previous => rw [rule, previous]
abbrev RecurrenceDeterminesAUniqueSequence := @p286_l05

theorem p286_l11 (n : ℕ+) : SquareSequence n = n.val * n.val ∧
    n.val.factorial = ∏ k ∈ Finset.range n.val, (k + 1) := by
  refine ⟨sq _, ?_⟩
  generalize n.val = m
  induction m with
  | zero => simp
  | succ m previous => rw [Nat.factorial_succ, previous, Finset.prod_range_succ, mul_comm]
abbrev FiniteEvaluationOfBothRecipes := p286_l11

theorem p286_l28 (A : ℕ → Set X) (inhabited : ∀ i, (A i).Nonempty)
    (indices : Finset ℕ) : ∃ f : ℕ → X, ∀ i ∈ indices, f i ∈ A i := by
  induction indices using Finset.induction_on with
  | empty =>
    obtain ⟨x, _⟩ := inhabited 0
    exact ⟨fun _ => x, by simp⟩
  | @insert i indices fresh previous =>
    obtain ⟨f, valid⟩ := previous
    obtain ⟨x, member⟩ := inhabited i
    refine ⟨Function.update f i x, fun j inside => ?_⟩
    rcases Finset.mem_insert.mp inside with rfl | old
    · simpa using member
    · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact valid _ old
abbrev SelectOnAnyFiniteIndexSet := @p286_l28

def CountableSelection (X : Type*) :=
  ∀ A : ℕ → Set X, (∀ i, (A i).Nonempty) → ∃ f : ℕ → X, ∀ i, f i ∈ A i

def DependentSelection (X : Type*) :=
  ∀ graph : RelationGraph X X, graph.Nonempty → RelationRange graph ⊆ RelationDomain graph →
    ∃ path : ℕ → X, ∀ n, (path n, path (n + 1)) ∈ graph

theorem principle_b_19_1 (X : Type*) : CountableSelection X :=
  fun _ inhabited => Classical.axiom_of_choice inhabited
abbrev CountableChoice := principle_b_19_1

private theorem followSelector {graph : RelationGraph X X}
    (initial : RelationDomain graph) (next : RelationDomain graph → RelationDomain graph)
    (step : ∀ a, (a.val, (next a).val) ∈ graph) :
    ∃ path : ℕ → X, ∀ n, (path n, path (n + 1)) ∈ graph := by
  refine ⟨fun n => (next^[n] initial).val, fun n => ?_⟩
  change ((next^[n] initial).val, (next^[n.succ] initial).val) ∈ graph
  rw [iterate_succ_apply']; exact step _

theorem p287_l07 [Countable X] (choice : CountableSelection X) (graph : RelationGraph X X)
    (inhabited : graph.Nonempty) (serial : RelationRange graph ⊆ RelationDomain graph) :
    ∃ next : RelationDomain graph → RelationDomain graph,
      (∀ a, (a.val, (next a).val) ∈ graph) ∧
      ∃ path : ℕ → X, ∀ n, (path n, path (n + 1)) ∈ graph := by
  obtain ⟨⟨x, y⟩, edge⟩ := inhabited
  let initial : RelationDomain graph := ⟨x, y, edge⟩
  letI : Nonempty (RelationDomain graph) := ⟨initial⟩
  obtain ⟨listing, onto⟩ := exists_surjective_nat (RelationDomain graph)
  obtain ⟨values, valid⟩ := choice (fun n => {z | ((listing n).val, z) ∈ graph})
    (fun n => (listing n).property)
  have step (a : RelationDomain graph) : (a.val, values (surjInv onto a)) ∈ graph := by
    have picked : ((listing (surjInv onto a)).val, values (surjInv onto a)) ∈ graph :=
      valid _
    rwa [surjInv_eq onto] at picked
  let next (a : RelationDomain graph) : RelationDomain graph :=
    ⟨_, serial ⟨a.val, step a⟩⟩
  exact ⟨next, step, followSelector initial next step⟩
abbrev CountableCarrierAllowsSuccessorSelection := @p287_l07

theorem principle_b_19_2 (X : Type*) : DependentSelection X := by
  intro graph inhabited serial
  obtain ⟨⟨x, y⟩, edge⟩ := inhabited
  let initial : RelationDomain graph := ⟨x, y, edge⟩
  have successor (a : RelationDomain graph) : ∃ b : RelationDomain graph,
      (a.val, b.val) ∈ graph := by
    obtain ⟨z, next⟩ := a.property
    exact ⟨⟨z, serial ⟨a.val, next⟩⟩, next⟩
  exact followSelector initial (fun a => (successor a).choose) (fun a => (successor a).choose_spec)
abbrev DependentChoice := principle_b_19_2

/- A path need not start at index zero. Fill the omitted finite prefix separately. -/
theorem p287_l14 (dependent : DependentSelection (ℕ × X)) : CountableSelection X := by
  intro A inhabited
  let graph : RelationGraph (ℕ × X) (ℕ × X) :=
    {pair | pair.1.2 ∈ A pair.1.1 ∧ pair.2.1 = pair.1.1 + 1 ∧ pair.2.2 ∈ A pair.2.1}
  obtain ⟨first, inFirst⟩ := inhabited 0
  obtain ⟨second, inSecond⟩ := inhabited 1
  have serial : RelationRange graph ⊆ RelationDomain graph := by
    rintro ⟨n, x⟩ ⟨_, _, _, member⟩
    obtain ⟨y, next⟩ := inhabited (n + 1)
    exact ⟨(n + 1, y), member, rfl, next⟩
  obtain ⟨path, steps⟩ := dependent graph ⟨((0, first), (1, second)), inFirst, rfl, inSecond⟩ serial
  let start := (path 0).1
  have index (n : ℕ) : (path n).1 = start + n := by
    induction n with
    | zero => rfl
    | succ n previous => exact (steps n).2.1.trans (congrArg Nat.succ previous)
  obtain ⟨early, valid⟩ := p286_l28 A inhabited (Finset.range start)
  refine ⟨fun n => if n < start then early n else (path (n - start)).2, fun n => ?_⟩
  change (if n < start then early n else (path (n - start)).2) ∈ A n
  split
  · exact valid n (Finset.mem_range.mpr ‹n < start›)
  · have member : (path (n - start)).2 ∈ A (path (n - start)).1 := (steps _).1
    rwa [index, Nat.add_sub_of_le (le_of_not_gt ‹¬n < start›)] at member
abbrev DependentChoiceImpliesCountableChoice := @p287_l14

private theorem finiteLists [Infinite X] (n : ℕ) : ∃ f : Fin n → X, Injective f := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, fun x => Fin.elim0 x⟩
  | succ n previous =>
    obtain ⟨f, injective⟩ := previous
    obtain ⟨x, new⟩ := Infinite.exists_notMem_finset (Finset.univ.image f)
    have fresh (i) : x ≠ f i := fun equal => new (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, equal.symm⟩)
    refine ⟨Fin.cons x f, ?_⟩
    intro i j
    have reverse (i) : f i ≠ x := (fresh i).symm
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [fresh, reverse, injective.eq_iff]

/- Countable choice supplies the rows, not a sequence of dependent fresh picks. -/
theorem p287_l19 [Infinite X] (choice : CountableSelection (ℕ → X)) :
    ∃ sequence : ℕ → X, Injective sequence := by
  classical
  let rows (n : ℕ) := {row : ℕ → X | Injective (fun i : Fin (n + 1) => row i.val)}
  have available (n : ℕ) : (rows n).Nonempty := by
    obtain ⟨f, injective⟩ := finiteLists (X := X) (n + 1)
    refine ⟨fun k => if small : k < n + 1 then f ⟨k, small⟩ else f 0, ?_⟩
    change Injective (fun i : Fin (n + 1) => if small : i.val < n + 1 then f ⟨i.val, small⟩ else f 0)
    simpa only [dif_pos (Fin.isLt _)] using injective
  obtain ⟨row, good⟩ := choice rows available
  have fresh (used : Finset X) : ∃ k : ℕ, row used.card k ∉ used := by
    by_contra! exhausted
    let label (i : Fin (used.card + 1)) : used := ⟨_, exhausted i.val⟩
    have injective : Injective label := fun _ _ same => good used.card (congrArg Subtype.val same)
    have impossible := Fintype.card_le_of_injective label injective
    simp at impossible
  let pick (used : Finset X) := row used.card (Nat.find (fresh used))
  have pickFresh (used : Finset X) : pick used ∉ used :=
    Nat.find_spec (p := fun k => row used.card k ∉ used) (fresh used)
  let used : ℕ → Finset X := Nat.rec ∅ (fun _ earlier => insert (pick earlier) earlier)
  have nested : Monotone used := monotone_nat_of_le_succ (fun _ => Finset.subset_insert _ _)
  have distinct {m n : ℕ} (lt : m < n) : pick (used m) ≠ pick (used n) := by
    have old : pick (used m) ∈ used n :=
      nested (show m + 1 ≤ n from lt) (Finset.mem_insert_self _ _)
    exact fun same => pickFresh (used n) (same ▸ old)
  refine ⟨fun n => pick (used n), fun m n equal => ?_⟩
  exact le_antisymm (le_of_not_gt fun gt => distinct gt equal.symm)
    (le_of_not_gt fun lt => distinct lt equal)
abbrev DistinctSequenceUsingOnlyCountableRowSelection := @p287_l19

theorem theorem_b_19_3 [Infinite X] : ∃ sequence : ℕ → X, Injective sequence := by
  classical
  let graph : RelationGraph (Finset X × X) (Finset X × X) :=
    {pair | pair.1.2 ∉ pair.1.1 ∧ pair.2.1 = insert pair.1.2 pair.1.1 ∧ pair.2.2 ∉ pair.2.1}
  have extend (used : Finset X) (x : X) (fresh : x ∉ used) :
      (used, x) ∈ RelationDomain graph := by
    obtain ⟨next, new⟩ := Infinite.exists_notMem_finset (insert x used)
    exact ⟨(insert x used, next), fresh, rfl, new⟩
  obtain ⟨first, fresh⟩ := Infinite.exists_notMem_finset (∅ : Finset X)
  obtain ⟨second, step⟩ := extend ∅ first fresh
  obtain ⟨states, valid⟩ := principle_b_19_2 _ graph ⟨((∅, first), second), step⟩
    (by rintro ⟨used, x⟩ ⟨_, _, _, new⟩; exact extend used x new)
  have nested : Monotone (fun n => (states n).1) := by
    apply monotone_nat_of_le_succ
    intro n; rw [(valid n).2.1]; exact Finset.subset_insert _ _
  have distinct {m n : ℕ} (lt : m < n) : (states m).2 ≠ (states n).2 := by
    have inserted : (states m).2 ∈ (states (m + 1)).1 := by rw [(valid m).2.1]; simp
    have old := nested (show m + 1 ≤ n from lt) inserted
    exact fun same => (valid n).1 (same ▸ old)
  refine ⟨fun n => (states n).2, fun m n equal => ?_⟩
  exact le_antisymm (le_of_not_gt fun gt => distinct gt equal.symm)
    (le_of_not_gt fun lt => distinct lt equal)
abbrev DistinctTermsByDependentFiniteExtension := @theorem_b_19_3

theorem p287_l33 : ∃ A : ℕ → Set Bool, (∀ n, (A n).Nonempty) ∧
    ¬∃! sequence : ℕ → Bool, ∀ n, sequence n ∈ A n := by
  refine ⟨fun _ => univ, fun _ => univ_nonempty, fun unique => ?_⟩
  have equal : (fun _ : ℕ => false) = (fun _ => true) :=
    unique.unique (fun _ => trivial) (fun _ => trivial)
  exact Bool.false_ne_true (congrFun equal 0)
abbrev ChoiceConditionsNeedNotSpecifyUniqueTerms := p287_l33

theorem p287_l34 :
    (∃ graph : RelationGraph Bool Bool, graph.Nonempty ∧
      RelationRange graph ⊆ RelationDomain graph ∧
      ¬∃! path : ℕ → Bool, ∀ n, (path n, path (n + 1)) ∈ graph) ∧
    ¬∃! sequence : ℕ → ℕ, Injective sequence := by
  refine ⟨⟨univ, univ_nonempty, fun _ _ => ⟨false, trivial⟩, fun unique => ?_⟩,
    fun unique => ?_⟩
  · have equal : (fun _ : ℕ => false) = (fun _ => true) :=
      unique.unique (fun _ => trivial) (fun _ => trivial)
    exact Bool.false_ne_true (congrFun equal 0)
  · have equal : (id : ℕ → ℕ) = Nat.succ := unique.unique injective_id Nat.succ_injective
    exact Nat.zero_ne_one (congrFun equal 0)
abbrev SuccessorPathsAndDistinctTermListsCanAlsoBeNonunique := p287_l34

end OSearcoid.MetricSpaces.AppendixB

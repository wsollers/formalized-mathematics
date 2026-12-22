import Mathlib.Algebra.Order.Field.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Cover
import Mathlib.Order.Hom.Basic
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Logic.Relation

namespace Schroder.OrderedSets.Chapter01

variable {P Q R : Type*}

abbrev p018_l14 (P : Type*) := P → P → Prop
abbrev BinaryRelation := p018_l14

abbrev definition_1_1 (P : Type*) := PartialOrder P
abbrev PosetStructure := definition_1_1

variable [PartialOrder P] [PartialOrder Q] [PartialOrder R]

theorem p019_l15 {p q : P} (h : p ≤ q) (k : q ≤ p) : p = q := le_antisymm h k
abbrev NoTwoWayTies := @p019_l15

def p019_l20 (p q : P) : Prop := p ≤ q ∨ q ≤ p
abbrev ComparablePair := @p019_l20

theorem p019_l22 {p q : P} : p < q ↔ p ≤ q ∧ p ≠ q := lt_iff_le_and_ne
abbrev StrictComparison := @p019_l22

theorem example_1_2_2 (S : Set (Set P)) : Nonempty (PartialOrder S) := ⟨inferInstance⟩
abbrev InclusionOnFamilies := @example_1_2_2

theorem example_1_2_3 (X : Type*) : Nonempty (PartialOrder (Set X)) := ⟨inferInstance⟩
abbrev PowersetOrder := example_1_2_3

theorem example_1_2_8 (x y : P) : OrderDual.toDual x ≤ OrderDual.toDual y ↔ y ≤ x := Iff.rfl
abbrev DualComparison := @example_1_2_8

def p020_l45 (A B : Set P) : Prop :=
  (∀ a ∈ A, ∃ b ∈ B, a ≤ b) ∧ (∀ b ∈ B, ∃ a ∈ A, a ≤ b)
abbrev TwoSidedDomination := @p020_l45

theorem proposition_1_3 :
    (∀ A : Set P, p020_l45 A A) ∧
    (∀ A B C : Set P, p020_l45 A B → p020_l45 B C → p020_l45 A C) ∧
    (∃ A B : Set ℕ, p020_l45 A B ∧ p020_l45 B A ∧ A ≠ B) := by
  refine ⟨fun _ => ⟨fun a h => ⟨a, h, le_rfl⟩, fun a h => ⟨a, h, le_rfl⟩⟩, ?_, ?_⟩
  · intro A B C h k
    constructor
    · intro a ha
      obtain ⟨b, hb, ab⟩ := h.1 a ha
      obtain ⟨c, hc, bc⟩ := k.1 b hb
      exact ⟨c, hc, ab.trans bc⟩
    · intro c hc
      obtain ⟨b, hb, bc⟩ := k.2 c hc
      obtain ⟨a, ha, ab⟩ := h.2 b hb
      exact ⟨a, ha, ab.trans bc⟩
  · have both (A B : Set ℕ) (ha : 1 ∈ A) (hb : 4 ∈ B)
        (al : ∀ a ∈ A, a ≤ 4) (bu : ∀ b ∈ B, 1 ≤ b) : p020_l45 A B :=
      ⟨fun a h => ⟨4, hb, al a h⟩, fun b h => ⟨1, ha, bu b h⟩⟩
    have ne : ({1, 2, 4} : Set ℕ) ≠ {1, 3, 4} := by
      intro he
      have h : 2 ∈ ({1, 3, 4} : Set ℕ) := he ▸ (show 2 ∈ ({1, 2, 4} : Set ℕ) by simp)
      simp at h
    refine ⟨{1, 2, 4}, {1, 3, 4}, both _ _ ?_ ?_ ?_ ?_, both _ _ ?_ ?_ ?_ ?_, ne⟩
    all_goals simp
abbrev TwoSidedDominationLaws := @proposition_1_3

theorem exercise_1_3_a : (∀ a : P, ¬a < a) ∧ (∀ a b c : P, a < b → b < c → a < c) :=
  ⟨lt_irrefl, fun _ _ _ h k => h.trans k⟩
abbrev IrreflexiveTransitiveStrictPart := @exercise_1_3_a

theorem exercise_1_4 {n : ℕ} (a : Fin (n + 1) → P) (m : Monotone a)
    (h : a (Fin.last n) ≤ a 0) (i : Fin (n + 1)) : a i = a 0 :=
  le_antisymm ((m (Fin.le_last i)).trans h) (m (Fin.zero_le i))
abbrev ClosedAscendingSequence := @exercise_1_4

abbrev definition_1_4 (V : Type*) := SimpleGraph V
abbrev UndirectedGraph := definition_1_4

abbrev definition_1_5 (x y : P) := x ⋖ y
abbrev LowerCover := @definition_1_5

abbrev definition_1_7 (P : Type*) [PartialOrder P] [Finite P] : P → P → Prop := (· ⋖ ·)
abbrev HasseDiagram := @definition_1_7

abbrev definition_1_8 (r : P → P → Prop) := Relation.TransGen r
abbrev TransitiveClosure := @definition_1_8

theorem proposition_1_9 (r : P → P → Prop) {x y z : P}
    (h : definition_1_8 r x y) (k : definition_1_8 r y z) : definition_1_8 r x z :=
  Relation.TransGen.trans h k
abbrev ConcatenatePaths := @proposition_1_9

theorem exercise_1_7 (r : P → P → Prop) (x y : P) :
    Relation.TransGen r x y ↔ ∀ s : P → P → Prop, IsTrans P s → r ≤ s → s x y := by
  constructor
  · intro h s hs hr
    letI : IsTrans P s := hs
    exact Relation.transGen_minimal hr x y h
  · intro h
    exact h (Relation.TransGen r) inferInstance (fun _ _ e => Relation.TransGen.single e)
abbrev IntersectionOfTransitiveExtensions := @exercise_1_7

theorem exercise_1_8 (r : P → P → Prop) : IsTrans P (Relation.TransGen r) := inferInstance
abbrev ClosureOnArbitraryCarriers := @exercise_1_8

abbrev definition_1_11 (f : P → Q) := Monotone f
abbrev PreservesOrder := @definition_1_11

theorem proposition_1_13 {f : P → Q} {g : Q → R} (h : Monotone f) (k : Monotone g) :
    Monotone (g ∘ f) := k.comp h
abbrev MonotoneComposite := @proposition_1_13

abbrev definition_1_14 (P Q : Type*) [PartialOrder P] [PartialOrder Q] := P ≃o Q
abbrev PosetIsomorphism := @definition_1_14

theorem proposition_1_15 (f : P → Q) :
    (∃ e : P ≃o Q, ⇑e = f) ↔ Function.Bijective f ∧ ∀ x y, x ≤ y ↔ f x ≤ f y := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.bijective, fun _ _ => e.le_iff_le.symm⟩
  · rintro ⟨hb, ho⟩
    exact ⟨{ toEquiv := Equiv.ofBijective f hb, map_rel_iff' := (ho _ _).symm }, rfl⟩
abbrev BijectiveComparisonTest := @proposition_1_15

theorem proposition_1_16 (e : P ≃o Q) (g : Q ≃o R) : ∃ i : P ≃o R, ⇑i = g ∘ e :=
  ⟨e.trans g, rfl⟩
abbrev ComposeOrderIsomorphisms := @proposition_1_16

theorem exercise_1_11_b (f : P → Q) : Monotone f ↔ ∀ a b, a < b → f a ≤ f b := by
  refine ⟨fun h _ _ ab => h ab.le, ?_⟩
  intro h a b ab
  rcases ab.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact h _ _ lt
abbrev StrictInputMonotonicityTest := @exercise_1_11_b

theorem exercise_1_12_a (e : P ≃o Q) {x y : P} (h : x ⋖ y) : e x ⋖ e y :=
  (apply_covBy_apply_iff e).2 h
abbrev CoversTransport := @exercise_1_12_a

theorem exercise_1_13 (e : P ≃o Q) (g : Q ≃o R) : ∃ i : P ≃o R, ⇑i = g ∘ e :=
  proposition_1_16 e g
abbrev CompositeWitness := @exercise_1_13

abbrev definition_1_17 (P : Type*) [PartialOrder P] := P →o P
abbrev OrderedEndomorphism := @definition_1_17

def definition_1_18 (P : Type*) [PartialOrder P] : Prop :=
  ∀ f : P → P, Monotone f → ∃ x, Function.IsFixedPt f x
abbrev FixedPointProperty := @definition_1_18

abbrev definition_1_20 (P : Type*) [PartialOrder P] := P ≃o P
abbrev PosetAutomorphism := @definition_1_20

def definition_1_23 (P : Type*) [PartialOrder P] : Prop := ∃ e : P ≃o P, ∀ x, e x ≠ x
abbrev Automorphic := @definition_1_23

theorem exercise_1_18 [IsEmpty P] : ¬ definition_1_18 P := by
  intro h
  obtain ⟨x, _⟩ := h id monotone_id
  exact isEmptyElim x
abbrev EmptyFailsFixedPointProperty := @exercise_1_18

theorem exercise_1_21_a (e : P ≃o P) (f : P → P) :
    (∃ x, f x = x) ↔ ∃ y, e.symm (f (e y)) = y := by
  constructor
  · rintro ⟨x, h⟩
    exact ⟨e.symm x, by rw [e.apply_symm_apply, h]⟩
  · rintro ⟨y, h⟩
    exact ⟨e y, e.symm.injective (h.trans (e.symm_apply_apply y).symm)⟩
abbrev FixedPointUnderConjugation := @exercise_1_21_a

theorem proposition_1_26 (S : Set P) : Nonempty (PartialOrder S) := ⟨inferInstance⟩
abbrev SubtypeInheritsOrder := @proposition_1_26

abbrev definition_1_27 (S : Set P) := ↥S
abbrev InducedSubposet := @definition_1_27

abbrev definition_1_30 (P Q : Type*) [PartialOrder P] [PartialOrder Q] := P ↪o Q
abbrev PosetEmbedding := @definition_1_30

abbrev definition_1_36 (x : P) := IsBot x
abbrev LeastPoint := @definition_1_36

theorem exercise_1_24 (f : P → Q) (h : ∀ x y, x ≤ y ↔ f x ≤ f y) : Function.Injective f := by
  intro x y eq
  exact le_antisymm ((h x y).2 eq.le) ((h y x).2 eq.ge)
abbrev ReflectionForcesInjection := @exercise_1_24

theorem exercise_1_7_containment (r s : P → P → Prop) [IsTrans P s] (h : r ≤ s) :
    Relation.TransGen r ≤ s := Relation.transGen_minimal h
abbrev ClosureMinimality := @exercise_1_7_containment

theorem proposition_1_10 [LocallyFiniteOrder P] (x y : P) :
    x ≤ y ↔ Relation.ReflTransGen (· ⋖ ·) x y := le_iff_reflTransGen_covBy
abbrev RecoverComparisonFromCovers := @proposition_1_10

theorem exercise_1_11_a_iii [LocallyFiniteOrder P] (f : P → Q) :
    Monotone f ↔ ∀ x y, x ⋖ y → f x ≤ f y :=
  monotone_iff_forall_covBy f
abbrev MonotoneOnCovers := @exercise_1_11_a_iii

theorem exercise_1_12_b [LocallyFiniteOrder P] [LocallyFiniteOrder Q] (f : P → Q) :
    (∃ e : P ≃o Q, ⇑e = f) ↔ Function.Bijective f ∧ ∀ x y, x ⋖ y ↔ f x ⋖ f y := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.bijective, fun _ _ => (apply_covBy_apply_iff e).symm⟩
  · rintro ⟨bij, hc⟩
    let e := Equiv.ofBijective f bij
    have hm := (exercise_1_11_a_iii f).mpr (fun x y h => ((hc x y).mp h).le)
    have hi : Monotone e.symm := by
      apply (exercise_1_11_a_iii e.symm).mpr
      intro x y h
      apply CovBy.le
      apply (hc _ _).mpr
      change e (e.symm x) ⋖ e (e.symm y)
      simpa only [e.apply_symm_apply] using h
    refine (proposition_1_15 f).mpr ⟨bij, fun x y => ⟨fun h => hm h, ?_⟩⟩
    intro h
    have k : e.symm (e x) ≤ e.symm (e y) := hi h
    simpa only [e.symm_apply_apply] using k
abbrev IsomorphismByCovers := @exercise_1_12_b

theorem exercise_1_9 : (0 : ℝ) ≤ 1 ∧ ¬Relation.ReflTransGen (· ⋖ ·) (0 : ℝ) 1 := by
  refine ⟨zero_le_one, ?_⟩
  intro h
  have aux (x : ℝ) (hx : Relation.ReflTransGen (· ⋖ ·) (0 : ℝ) x) : x = 0 := by
    cases hx with
    | refl => rfl
    | tail _ e => exact (not_covBy e).elim
  exact one_ne_zero (aux 1 h)
abbrev DenseOrderNotRecovered := exercise_1_9

theorem exercise_1_11_c : (∀ x y : ℝ, x ⋖ y → -x ≤ -y) ∧ ¬Monotone (fun x : ℝ => -x) := by
  refine ⟨fun _ _ h => (not_covBy h).elim, ?_⟩
  intro h
  have hx : -(0 : ℝ) ≤ -1 := h zero_le_one
  exact (not_le_of_gt zero_lt_one) (neg_le_neg_iff.mp hx)
abbrev VacuousCoverTest := exercise_1_11_c

theorem exercise_1_12_c : ∃ f : ℝ → ℝ, Function.Bijective f ∧ (∀ x y, x ⋖ y ↔ f x ⋖ f y) ∧
    ¬∃ e : ℝ ≃o ℝ, ⇑e = f := by
  refine ⟨fun x => -x, (show Function.Involutive (fun x : ℝ => -x) from fun x => neg_neg x).bijective,
    fun _ _ => ⟨fun h => (not_covBy h).elim, fun h => (not_covBy h).elim⟩, ?_⟩
  rintro ⟨e, he⟩
  exact exercise_1_11_c.2 (he ▸ (show Monotone ⇑e from e.monotone))
abbrev DenseCoverBijection := exercise_1_12_c

abbrev definition_1_32 (P Q : Type*) [PartialOrder P] [PartialOrder Q] := Nonempty (P ≃o Q)
abbrev SameOrderType := @definition_1_32

noncomputable def definition_1_33 (P C : Type*) [PartialOrder P] [Finite P] [PartialOrder C] : ℕ :=
  Nat.card {x : P // Nonempty ({y : P // y ≠ x} ≃o C)}
noncomputable abbrev CardMultiplicity := @definition_1_33

universe u

def SameDeck (P Q : Type u) [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q] : Prop :=
  ∀ (C : Type u) [PartialOrder C], definition_1_33 P C = definition_1_33 Q C

def definition_1_35 (P : Type u) [PartialOrder P] [Finite P] : Prop :=
  ∀ (Q : Type u) [PartialOrder Q] [Finite Q], SameDeck P Q → Nonempty (P ≃o Q)
abbrev Reconstructible := @definition_1_35

def definition_1_38 {ι X : Type*} (F : ι → Type*) [∀ i, PartialOrder (F i)] (v : ι → X) : Prop :=
  ∀ i j, Nonempty (F i ≃o F j) → v i = v j
abbrev OrderInvariant := @definition_1_38

def definition_1_39 {ι X : Type*} (F : ι → Type*) [∀ i, PartialOrder (F i)]
    [∀ i, Finite (F i)] (v : ι → X) : Prop :=
  definition_1_38 F v ∧ ∀ i j, SameDeck (F i) (F j) → v i = v j
abbrev ReconstructibleParameter := @definition_1_39

def definition_1_35_class {ι : Type*} (F : ι → Type u) [∀ i, PartialOrder (F i)] [∀ i, Finite (F i)] : Prop :=
  ∀ i, definition_1_35 (F i)
abbrev ReconstructibleFamily := @definition_1_35_class

def definition_1_35_recognizable {ι : Type*} (F : ι → Type u) [∀ i, PartialOrder (F i)]
    [∀ i, Finite (F i)] : Prop :=
  ∀ i (Q : Type u) [PartialOrder Q] [Finite Q], SameDeck (F i) Q → ∃ j, Nonempty (F j ≃o Q)
abbrev RecognizableFamily := @definition_1_35_recognizable

theorem exercise_1_2_corrected {ι : Type*} [Nonempty ι] (r : ι → P → P → Prop)
    (h : ∀ i, IsPartialOrder P (r i)) : IsPartialOrder P (fun x y => ∀ i, r i x y) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  exact { refl := fun x j => (h j).refl x
          trans := fun x y z a b j => (h j).trans x y z (a j) (b j)
          antisymm := fun x y a b => (h i).antisymm x y (a i) (b i) }
abbrev NonemptyIntersectionOfOrders := @exercise_1_2_corrected

theorem exercise_1_2_counterexample : ¬ IsPartialOrder Bool (fun x y => ∀ _ : Empty, x = y) := by
  intro h
  have eq := h.antisymm false true (fun i => nomatch i) (fun i => nomatch i)
  cases eq
abbrev EmptyIntersectionIsUniversal := exercise_1_2_counterexample

theorem exercise_1_3_b (r : P → P → Prop) (irr : ∀ x, ¬r x x)
    (tr : ∀ x y z, r x y → r y z → r x z) : IsPartialOrder P (fun x y => r x y ∨ x = y) := by
  refine { refl := fun _ => Or.inr rfl, trans := ?_, antisymm := ?_ }
  · rintro x y z (h | rfl) (k | rfl)
    · exact Or.inl (tr x y z h k)
    · exact Or.inl h
    · exact Or.inl k
    · exact Or.inr rfl
  · rintro x y (h | e) (k | d)
    · exact (irr x (tr x y x h k)).elim
    · exact d.symm
    · exact e
    · exact e
abbrev ReflexiveClosureOfStrictOrder := @exercise_1_3_b

theorem example_1_2_6 : IsPartialOrder ℕ (· ∣ ·) :=
  { refl := dvd_refl, trans := fun _ _ _ => dvd_trans, antisymm := fun _ _ => Nat.dvd_antisymm }
abbrev DivisibilityOrder := example_1_2_6

theorem example_1_6_4 : (∀ x y : ℝ, ¬x ⋖ y) ∧ (∀ x y : ℚ, ¬x ⋖ y) :=
  ⟨fun _ _ => not_covBy, fun _ _ => not_covBy⟩
abbrev DenseNumberSystemsHaveNoCovers := example_1_6_4

end Schroder.OrderedSets.Chapter01

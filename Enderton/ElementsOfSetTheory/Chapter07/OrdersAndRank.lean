import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Order.WellFounded

noncomputable section
namespace Enderton.ElementsOfSetTheory.Chapter07

open ZFSet
universe u
variable {A B C : Type u}

theorem p184_l03 {r : A → A → Prop} (h : WellFounded r) (P : A → Prop)
    (step : ∀ x, (∀ y, r y x → P y) → P x) (x : A) : P x := h.induction x step
abbrev TransfiniteInduction := @p184_l03

theorem theorem_7C (r : A → A → Prop) (h : ∀ S : Set A, (∀ x, (∀ y, r y x → y ∈ S) → x ∈ S) →
    ∀ x, x ∈ S) : WellFounded r := ⟨h {x | Acc r x} (fun x hx => Acc.intro x hx)⟩
abbrev InductionImpliesWellFounded := @theorem_7C

abbrev p194_l27 (r : A → A → Prop) (s : B → B → Prop) := RelIso r s
abbrev StructureIsomorphism := @p194_l27

theorem theorem_7E (r : A → A → Prop) (s : B → B → Prop) (t : C → C → Prop) :
    Nonempty (p194_l27 r r) ∧ (Nonempty (p194_l27 r s) → Nonempty (p194_l27 s r)) ∧
    (Nonempty (p194_l27 r s) → Nonempty (p194_l27 s t) → Nonempty (p194_l27 r t)) :=
  ⟨⟨RelIso.refl _⟩, fun h => h.map RelIso.symm, fun h k => h.elim fun e => k.map fun f => e.trans f⟩
abbrev IsomorphismLaws := @theorem_7E

def p201_l14 (x : ZFSet) := IsWellOrder _ (Subrel (· ∈ ·) (· ∈ x))
abbrev MembershipWellOrder := @p201_l14

theorem p201_l18 (x : ZFSet) : x.IsOrdinal ↔ x.IsTransitive ∧ p201_l14 x := isOrdinal_iff_isWellOrder
abbrev OrdinalCharacterization := @p201_l18

theorem theorem_7L {x : ZFSet} (h : x.IsTransitive) (w : p201_l14 x) : x.IsOrdinal ∧ x.rank.toZFSet = x := by
  have t := (p201_l18 x).mpr ⟨h,w⟩
  exact ⟨t, t.toZFSet_rank_eq⟩
abbrev OrdinalRecovery := @theorem_7L

theorem theorem_7M_a {x y : ZFSet} (h : x.IsOrdinal) (m : y ∈ x) : y.IsOrdinal := h.mem m
abbrev ElementsAreOrdinals := @theorem_7M_a

theorem theorem_7M_b {x y z : ZFSet} (h : z.IsOrdinal) (a : x ∈ y) (b : y ∈ z) : x ∈ z := h.mem_trans a b
abbrev OrdinalTransitivity := @theorem_7M_b

theorem theorem_7M_c (a : Ordinal) : a.toZFSet ∉ a.toZFSet := mem_irrefl _
abbrev OrdinalIrreflexivity := @theorem_7M_c

theorem theorem_7M_d {x y : ZFSet} (h : x.IsOrdinal) (k : y.IsOrdinal) :
    (x ∈ y ∧ x ≠ y ∧ y ∉ x) ∨ (x = y ∧ x ∉ y ∧ y ∉ x) ∨ (y ∈ x ∧ x ≠ y ∧ x ∉ y) := by
  rcases h.mem_trichotomous k with t | rfl | t
  · exact .inl ⟨t, fun e => mem_irrefl y (e ▸ t), mem_asymm t⟩
  · exact .inr (.inl ⟨rfl, mem_irrefl _, mem_irrefl _⟩)
  · exact .inr (.inr ⟨t, fun e => mem_irrefl y (e ▸ t), mem_asymm t⟩)
abbrev OrdinalTrichotomy := @theorem_7M_d

theorem corollary_7N_a {x : ZFSet} (t : x.IsTransitive) (h : ∀ y ∈ x, IsOrdinal y) : x.IsOrdinal :=
  isOrdinal_iff_forall_mem_isOrdinal.mpr ⟨t,h⟩
abbrev TransitiveFamilyOfOrdinals := @corollary_7N_a

theorem corollary_7N_b : IsOrdinal (∅ : ZFSet.{u}) := isOrdinal_empty
abbrev ZeroOrdinal := @corollary_7N_b

theorem corollary_7N_c {x : ZFSet} (h : x.IsOrdinal) : IsOrdinal (insert x x) := isOrdinal_succ h
abbrev SuccessorOrdinal := @corollary_7N_c

theorem corollary_7N_d {x : ZFSet} (h : ∀ y ∈ x, IsOrdinal y) : IsOrdinal (⋃₀ x) := by
  apply corollary_7N_a (IsTransitive.sUnion' fun y hy => (h y hy).isTransitive)
  intro z hz
  obtain ⟨y,hy,k⟩ := mem_sUnion.mp hz
  exact theorem_7M_a (h y hy) k
abbrev UnionOrdinal := @corollary_7N_d

theorem p204_l22 : ¬ ∃ x : ZFSet.{u}, ∀ y, IsOrdinal y → y ∈ x := by
  rintro ⟨x,h⟩
  have bad := rank_lt_of_mem (h _ (Ordinal.isOrdinal_toZFSet x.rank))
  rw [Ordinal.rank_toZFSet] at bad
  exact lt_irrefl _ bad
abbrev BuraliForti := @p204_l22

theorem theorem_7P_a (A B : Type u) : Cardinal.mk A = Cardinal.mk B ↔ Nonempty (A ≃ B) := Cardinal.eq
abbrev CardinalEquality := @theorem_7P_a

abbrev p212_l30 := ZFSet.vonNeumann
abbrev CumulativeStage := @p212_l30

theorem theorem_7S (x : ZFSet) (o : Ordinal) : x ∈ p212_l30 o ↔ ∃ a < o, x ⊆ p212_l30 a := mem_vonNeumann'
abbrev StageMembership := @theorem_7S

theorem lemma_7T (o : Ordinal) : (p212_l30 o).IsTransitive := isTransitive_vonNeumann o
abbrev StageTransitivity := @lemma_7T

theorem theorem_7U (a b : Ordinal.{u}) : (b < a → p212_l30 b ⊆ p212_l30 a) ∧ p212_l30.{u} 0 = ∅ ∧
    p212_l30 (a+1) = (p212_l30 a).powerset ∧
    (Order.IsSuccLimit a → p212_l30 a = ⋃ i : Set.Iio a, p212_l30 i) :=
  ⟨fun h => vonNeumann_subset_of_le h.le, vonNeumann_zero, vonNeumann_add_one a,
    fun h => vonNeumann_of_isSuccPrelimit h.isSuccPrelimit⟩
abbrev StageEquations := @theorem_7U

theorem theorem_7V_a {a b : ZFSet} (h : a ∈ b) : a.rank < b.rank := rank_lt_of_mem h
abbrev RanksDecrease := @theorem_7V_a

theorem theorem_7X : (∀ x : ZFSet.{u}, x ∉ x) ∧ (∀ x y : ZFSet.{u}, x ∈ y → y ∉ x) ∧
    ¬ ∃ f : ℕ → ZFSet.{u}, ∀ n, f (n+1) ∈ f n := by
  refine ⟨mem_irrefl, fun _ _ => mem_asymm, ?_⟩
  rintro ⟨f,h⟩
  exact (wellFounded_iff_isEmpty_descending_chain.mp mem_wf).false ⟨f,h⟩
abbrev MembershipCyclesImpossible := @theorem_7X

theorem exercise_7_28 (x : ZFSet) (a : Ordinal) : x ∈ p212_l30 a ↔ x.rank < a := mem_vonNeumann
abbrev RankCriterion := @exercise_7_28

theorem exercise_7_29 (x y : ZFSet.{u}) : x ∉ x ∧ (x ∈ y → y ∉ x) := ⟨theorem_7X.1 x, theorem_7X.2.1 x y⟩
abbrev ShortCycles := @exercise_7_29

theorem exercise_7_30 (a b : ZFSet) : rank {a,b} = max (Order.succ a.rank) (Order.succ b.rank) ∧
    a.powerset.rank = Order.succ a.rank ∧ rank (⋃₀ a) ≤ a.rank :=
  ⟨rank_pair a b, rank_powerset a, rank_sUnion_le a⟩
abbrev RankIdentities := @exercise_7_30

theorem exercise_7_39 (x : ZFSet) : x.IsOrdinal ↔ x.IsTransitive ∧ ∀ y ∈ x, IsTransitive y :=
  isOrdinal_iff_forall_mem_isTransitive
abbrev TransitiveSetsCriterion := @exercise_7_39

end Enderton.ElementsOfSetTheory.Chapter07

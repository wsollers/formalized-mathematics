import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Countable
import Mathlib.Data.Fintype.Card

noncomputable section
namespace Enderton.ElementsOfSetTheory.Chapter06

open Cardinal
universe u
variable {A B C : Type u}

def p139_l17 (A B : Type u) := Nonempty (A ≃ B)
abbrev Equinumerous := @p139_l17

theorem theorem_6A : Equivalence p139_l17.{u} :=
  ⟨fun A => ⟨Equiv.refl A⟩, fun h => h.map Equiv.symm,
    fun h k => h.elim fun e => k.map fun f => e.trans f⟩
abbrev EquinumerosityLaws := @theorem_6A

theorem theorem_6B_a : ¬p139_l17 ℕ ℝ := by
  rintro ⟨e⟩
  have h := Cardinal.mk_congr e
  rw [mk_nat, mk_real] at h
  exact aleph0_lt_continuum.ne h
abbrev RealsOutnumberNaturals := @theorem_6B_a

theorem theorem_6B_b (A : Type u) : ¬ p139_l17 A (Set A) := by
  rintro ⟨e⟩
  exact (Cardinal.cantor (#A)).ne ((Cardinal.mk_congr e).trans Cardinal.mk_set)
abbrev PowerSetLarger := @theorem_6B_b

theorem p143_l07 : p139_l17 ℝ (Set ℕ) := Cardinal.eq.mp (mk_real.trans mk_set_nat.symm)
abbrev RealsAndSubsetsOfNaturals := @p143_l07

theorem exercise_6_5 : Equivalence p139_l17.{u} := theorem_6A
abbrev BijectionCalculus := @exercise_6_5

abbrev p143_l34 (A : Type u) := Finite A
abbrev FiniteCarrier := @p143_l34

theorem corollary_6C [Finite A] (S : Set A) (h : p139_l17 A S) : S = Set.univ := by
  obtain ⟨e⟩ := h
  have onto := Finite.surjective_of_injective (f := fun a => (e a : A))
    (fun _ _ k => e.injective (Subtype.ext k))
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro x _
  obtain ⟨a, rfl⟩ := onto x
  exact (e a).property
abbrev FinitePigeonhole := @corollary_6C

theorem corollary_6D_a {S : Set A} (hne : S ≠ Set.univ) (h : p139_l17 A S) : ¬ Finite A :=
  fun hfin => hne (@corollary_6C A hfin S h)
abbrev ProperCopyInfinite := @corollary_6D_a

theorem corollary_6D_b : Infinite ℕ := inferInstance
abbrev InfiniteNaturals := @corollary_6D_b

theorem exercise_6_7 [Finite A] (f : A → A) : Function.Injective f ↔ Function.Surjective f := Finite.injective_iff_surjective
abbrev FiniteEndomorphism := @exercise_6_7

theorem p151_l48 (A : Type u) : #(Set A) = 2 ^ #A := Cardinal.mk_set
abbrev PowerSetCardinality := @p151_l48

theorem theorem_6I (a b c : Cardinal) : (a+b = b+a ∧ a*b = b*a) ∧
    (a+(b+c) = (a+b)+c ∧ a*(b*c) = (a*b)*c) ∧ a*(b+c) = a*b+a*c ∧
    a^(b+c) = a^b*a^c ∧ (a*b)^c = a^c*b^c ∧ (a^b)^c = a^(b*c) :=
  ⟨⟨add_comm .., mul_comm ..⟩, ⟨(add_assoc ..).symm, (mul_assoc ..).symm⟩, mul_add ..,
    Cardinal.power_add .., Cardinal.mul_power, Cardinal.power_mul.symm⟩
abbrev CardinalIdentities := @theorem_6I

theorem exercise_6_10 (a b c : Cardinal) : a^(b+c) = a^b * a^c := Cardinal.power_add ..
abbrev PowerOverSum := @exercise_6_10

theorem exercise_6_11 (a b c : Cardinal) : (a*b)^c = a^c*b^c := Cardinal.mul_power
abbrev ProductToPower := @exercise_6_11

def p155_l06 (A B : Type u) := Nonempty (A ↪ B)
abbrev DominatedBy := @p155_l06

theorem p157_l18 (h : p155_l06 A B) (k : p155_l06 B A) : p139_l17 A B :=
  Cardinal.eq.mp (le_antisymm ((Cardinal.le_def A B).mpr h) ((Cardinal.le_def B A).mpr k))
abbrev MutualEmbeddings := @p157_l18

theorem theorem_6M_1 (R : A → B → Prop) : ∃ f : {a // ∃ b, R a b} → B, ∀ a, R a.val (f a) :=
  ⟨fun a => Classical.choose a.property, fun a => Classical.choose_spec a.property⟩
abbrev RelationSelector := @theorem_6M_1

theorem theorem_6M_2 (F : A → Type*) (h : ∀ a, Nonempty (F a)) : Nonempty (∀ a, F a) :=
  ⟨fun a => Classical.choice (h a)⟩
abbrev NonemptyProduct := @theorem_6M_2

theorem theorem_6M_3 (A : Type u) : ∃ f : {S : Set A // S.Nonempty} → A, ∀ S, f S ∈ S.val :=
  ⟨fun S => Classical.choose S.property, fun S => Classical.choose_spec S.property⟩
abbrev SubsetSelector := @theorem_6M_3

theorem theorem_6M_5 (A B : Type u) : p155_l06 A B ∨ p155_l06 B A :=
  (le_total (#A) (#B)).imp (Cardinal.le_def A B).mp (Cardinal.le_def B A).mp
abbrev ComparableCarriers := @theorem_6M_5

theorem theorem_6N (A : Type u) [Infinite A] : ℵ₀ ≤ #A := aleph0_le_mk A
abbrev InfiniteLowerBound := @theorem_6N

theorem p169_l09 (A : Type u) : #A ≤ ℵ₀ ↔ Countable A := mk_le_aleph0_iff
abbrev CountableByCardinal := @p169_l09

theorem theorem_6Q {S : Set (Set A)} (h : S.Countable) (k : ∀ s ∈ S, s.Countable) : (⋃₀ S).Countable := h.sUnion k
abbrev CountableUnion := @theorem_6Q

theorem lemma_6R {a : Cardinal} (h : ℵ₀ ≤ a) : a*a = a := Cardinal.mul_eq_self h
abbrev InfiniteSquare := @lemma_6R

def p175_l36 : Prop := ¬ ∃ a : Cardinal.{0}, ℵ₀ < a ∧ a < 𝔠
abbrev ContinuumHypothesis := @p175_l36

end Enderton.ElementsOfSetTheory.Chapter06

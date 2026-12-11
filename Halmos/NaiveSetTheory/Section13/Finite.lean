import Halmos.NaiveSetTheory.Section13.Arithmetic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.EquivFin

/-! Equinumerosity and finite sets, including empty domains and codomains. -/
namespace Halmos.NaiveSetTheory.Section13
universe u v
variable {α : Type u} {β : Type v}

abbrev prose_candidate_P060L025 (E : Set α) (F : Set β) := Nonempty (E ≃ F)
abbrev Equinumerous := @prose_candidate_P060L025
theorem EquinumerousBridge (E : Set α) (F : Set β) :
    Equinumerous E F ↔ ∃ f : E → F, Function.Bijective f := by
  constructor
  · rintro ⟨e⟩; exact ⟨e, e.bijective⟩
  · rintro ⟨f, hf⟩; exact ⟨Equiv.ofBijective f hf⟩
theorem theorem_P060L027 (X : Set α) :
    Equivalence (fun E F : {s : Set α // s ⊆ X} => Equinumerous E.val F.val) :=
  ⟨fun _ => ⟨Equiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩
abbrev EquinumerosityOnPowerSetIsEquivalence := @theorem_P060L027

theorem theorem_P060L028 (n : ℕ) (E : Set (Fin n)) (h : E ⊂ Set.univ) :
    ∃ k < n, Nonempty (E ≃ Fin k) := by
  classical
  letI := Fintype.ofFinite E
  refine ⟨Fintype.card E, ?_, ⟨Fintype.equivFin E⟩⟩
  have hc := Set.ncard_lt_ncard h
  rw [Set.ncard_univ, Nat.card_fin] at hc
  simpa only [Set.fintypeCard_eq_ncard] using hc
abbrev ProperSubsetOfNaturalEquinumerousSmaller := theorem_P060L028

theorem prose_candidate_P060L036 :
    Function.Bijective (fun n : ℕ => (⟨n + 1, Nat.succ_ne_zero n⟩ : {n : ℕ // n ≠ 0})) := by
  constructor
  · intro m n h
    have := congrArg Subtype.val h
    change m + 1 = n + 1 at this
    omega
  · rintro ⟨n, hn⟩
    refine ⟨n - 1, ?_⟩
    apply Subtype.ext
    dsimp
    omega
abbrev OmegaEquinumerousNonzeroNaturals := prose_candidate_P060L036

theorem theorem_P060L040 (n : ℕ) (E : Set (Fin n)) (h : E ⊂ Set.univ) :
    ¬ Nonempty (Fin n ≃ E) := by
  rintro ⟨e⟩
  have hc := Set.ncard_lt_ncard h
  have he := Nat.card_congr e
  simp only [Nat.card_fin, Nat.card_coe_set_eq] at he
  simp [← he] at hc
abbrev NaturalNotEquinumerousProperSubset := theorem_P060L040

abbrev prose_candidate_P061L010 (E : Set α) := E.Finite
abbrev FiniteSet := @prose_candidate_P061L010
theorem FiniteSetBridge (E : Set α) : FiniteSet E ↔ ∃ n, Nonempty (E ≃ Fin n) :=
  finite_iff_exists_equiv_fin
abbrev definition_P061L010O02 (E : Set α) := E.Infinite
abbrev InfiniteSet := @definition_P061L010O02
theorem exercise_P061L011 : ¬ ∃ n, Nonempty (ℕ ≃ Fin n) := by
  intro h
  have : Finite ℕ := finite_iff_exists_equiv_fin.mpr h
  exact not_finite ℕ
abbrev OmegaInfiniteByDefinition := exercise_P061L011

theorem theorem_P061L015 (E : Set α) {m n : ℕ} (e : E ≃ Fin m) (f : E ≃ Fin n) : m = n :=
  Fin.equiv_iff_eq.mp ⟨e.symm.trans f⟩
abbrev NaturalRepresentativeUnique := @theorem_P061L015
theorem theorem_P061L019 (E F : Set α) (hE : E.Finite) (h : F ⊂ E) : ¬ Equinumerous E F := by
  rintro ⟨e⟩
  exact (ne_of_lt (Set.ncard_lt_ncard h hE)) (Set.ncard_congr' e).symm
abbrev FiniteNotEquinumerousProperSubset := @theorem_P061L019

theorem exercise_P061L021 : (Set.univ : Set ℕ).Infinite := by
  intro hfin
  let f : ℕ → {n : ℕ // n ≠ 0} := fun n => ⟨n + 1, Nat.succ_ne_zero n⟩
  have e : ℕ ≃ {n : ℕ // n ≠ 0} := Equiv.ofBijective f prose_candidate_P060L036
  have hp : {n : ℕ | n ≠ 0} ⊂ Set.univ := by
    refine Set.ssubset_univ_iff.mpr ?_
    intro he
    have : (0 : ℕ) ∈ {n : ℕ | n ≠ 0} := he.symm ▸ Set.mem_univ 0
    exact this rfl
  exact theorem_P061L019 Set.univ _ hfin hp ⟨(Equiv.Set.univ ℕ).trans e⟩
abbrev OmegaInfiniteByProperSubset := exercise_P061L021

theorem prose_candidate_P061L024 (E F : Set α) (hF : F.Finite) (h : E ⊆ F) : E.Finite := hF.subset h
abbrev SubsetOfFiniteIsFinite := @prose_candidate_P061L024
noncomputable abbrev prose_candidate_P061L025 (E : {E : Set α // E.Finite}) := E.val.ncard
noncomputable abbrev FiniteCardinality := @prose_candidate_P061L025
theorem FiniteCardinalityBridge (E : Set α) (hE : E.Finite) : Nonempty (E ≃ Fin E.ncard) := by
  letI := hE.fintype
  exact ⟨Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard E)⟩
theorem theorem_P061L027 (X : Set α) :
    ∃ f : {E : Set α // E ⊆ X ∧ E.Finite} → ℕ,
      ∀ E, Nonempty (E.val ≃ Fin (f E)) :=
  ⟨fun E => E.val.ncard, fun E => FiniteCardinalityBridge E.val E.property.2⟩
abbrev FiniteCardinalityOperator := @theorem_P061L027
theorem theorem_P061L030 (E F : Set α) (hF : F.Finite) (h : E ⊆ F) : E.ncard ≤ F.ncard :=
  Set.ncard_le_ncard h hF
abbrev FiniteCardinalityMonotone := @theorem_P061L030
theorem theorem_P061L035 (E F : Set α) (hE : E.Finite) (hF : F.Finite) : (E ∪ F).Finite := hE.union hF
abbrev FiniteBinaryUnion := @theorem_P061L035
theorem theorem_P061L035O02 (E F : Set α) (hE : E.Finite) (hF : F.Finite) (h : Disjoint E F) :
    (E ∪ F).ncard = E.ncard + F.ncard := Set.ncard_union_eq h hE hF
abbrev FiniteDisjointUnionCardinality := @theorem_P061L035O02

theorem theorem_P061L037 (m n : ℕ) : Nonempty ({k : ℕ // k ∈ Set.Ico m (m + n)} ≃ Fin n) := by
  refine ⟨{ toFun := fun k => ⟨k.val - m, by have := k.property; simp only [Set.mem_Ico] at this; omega⟩
            invFun := fun k => ⟨m + k.val, by simp only [Set.mem_Ico]; have := k.isLt; omega⟩
            left_inv := ?_, right_inv := ?_ }⟩
  · intro k
    apply Subtype.ext
    have := k.property
    simp only [Set.mem_Ico] at this
    dsimp
    omega
  · intro k
    apply Fin.ext
    dsimp
    omega
abbrev SumTailEquinumerousRight := theorem_P061L037
theorem prose_candidate_P061L038 (E : Set α) (F : Set β) (hE : E.Finite) (hF : F.Finite) :
    (E ×ˢ F).Finite := hE.prod hF
abbrev FiniteCartesianProduct := @prose_candidate_P061L038
theorem theorem_P061L038O02 (E : Set α) (F : Set β) (hE : E.Finite) (hF : F.Finite) :
    Finite (F → E) := by
  letI := hE.to_subtype
  letI := hF.to_subtype
  infer_instance
abbrev FiniteFunctionSet := @theorem_P061L038O02
theorem theorem_P061L039 (E : Set α) (F : Set β) : (E ×ˢ F).ncard = E.ncard * F.ncard := Set.ncard_prod
abbrev FiniteProductCardinality := @theorem_P061L039
theorem theorem_P061L039O02 (E : Set α) (F : Set β) (hF : F.Finite) :
    Nat.card (F → E) = E.ncard ^ F.ncard := by
  letI := hF.to_subtype
  exact Nat.card_fun
abbrev FiniteFunctionSetCardinality := @theorem_P061L039O02
theorem exercise_P061L046 (E : Set α) (hE : E.Finite) :
    (𝒫 E).Finite ∧ (𝒫 E).ncard = 2 ^ E.ncard := ⟨hE.powerset, Set.ncard_powerset E hE⟩
abbrev FinitePowerSetCardinalityRevisited := @exercise_P061L046
theorem exercise_P061L046O02 (E : Set ℕ) (hE : E.Finite) (hne : E.Nonempty) :
    ∃ k ∈ E, ∀ m ∈ E, m ≤ k := Set.exists_max_image E id hE hne
abbrev NonemptyFiniteNaturalsHaveGreatest := exercise_P061L046O02
theorem exercise_P061L049 (C : Set (Set α)) (hC : C.Finite) (h : ∀ E ∈ C, E.Finite) :
    (⋃₀ C).Finite := hC.sUnion h
abbrev FiniteUnionOfFiniteSets := @exercise_P061L049

end Halmos.NaiveSetTheory.Section13

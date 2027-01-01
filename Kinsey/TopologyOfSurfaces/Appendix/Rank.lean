import Kinsey.TopologyOfSurfaces.Appendix.Presentations
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Finiteness.Finsupp

namespace Kinsey.TopologyOfSurfaces.Appendix
noncomputable section
open Submodule

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def definition_a_5_1 (s : Set G) : Prop :=
  ∀ x : G, ∃ k : ℤ, k ≠ 0 ∧ k • x ∈ span ℤ s
abbrev SpansUpToMultiples := @definition_a_5_1

theorem p256_l28 {ι : Type} [Fintype ι] (v : ι → G) :
    SpansUpToMultiples (Set.range v) ↔
    ∀ x : G, ∃ k : ℤ, k ≠ 0 ∧ ∃ a : ι → ℤ, ∑ i, a i • v i = k • x := by
  simp only [SpansUpToMultiples, definition_a_5_1, mem_span_range_iff_exists_fun]
abbrev FiniteSpanningEquation := @p256_l28

abbrev definition_a_5_2 (s : Set G) := LinearIndepOn ℤ id s
abbrev IntegralIndependence := @definition_a_5_2

theorem p257_l02 (s : Set G) [Fintype s] :
    IntegralIndependence s ↔ ∀ a : s → ℤ, ∑ i, a i • (i : G) = 0 → ∀ i, a i = 0 := by
  change LinearIndependent ℤ (fun i : s => (i : G)) ↔ _
  exact Fintype.linearIndependent_iff
abbrev IndependentCoefficientsVanish := @p257_l02

theorem p256_l31_counterexample :
    (∀ x ∈ ({1} : Set (ZMod 2)), x ∉ span ℤ (({1} : Set (ZMod 2)) \ {x})) ∧
    ¬IntegralIndependence ({1} : Set (ZMod 2)) := by
  constructor
  · simp
  · intro h
    change LinearIndepOn ℤ id ({1} : Set (ZMod 2)) at h
    have he := h.eq_zero_of_smul_mem_span (Set.mem_singleton (1 : ZMod 2)) (2 : ℤ)
      (by rw [id_eq, show (2 : ℤ) • (1 : ZMod 2) = 0 by decide]; exact zero_mem _)
    exact (by decide : (2 : ℤ) ≠ 0) he
abbrev NoRedundancyDoesNotImplyIndependence := p256_l31_counterexample

theorem p256_l31_corrected (s : Set G) :
    IntegralIndependence s ↔
    -- all coefficients `k` excluded because of Errata Kinsey-026
    ∀ x ∈ s, ∀ k : ℤ, k • x ∈ span ℤ (s \ {x}) → k = 0 := by
  constructor
  · intro h x hx k hk
    change LinearIndepOn ℤ id s at h
    exact h.eq_zero_of_smul_mem_span hx k (by simpa using hk)
  · intro h
    apply linearIndependent_iff_eq_zero_of_smul_mem_span.mpr
    intro i k hk
    apply h i.val i.property k
    refine span_mono (s := (id ∘ (Subtype.val : s → G)) '' (Set.univ \ {i})) ?_ hk
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j.property, fun he => hj.2 (Subtype.ext he)⟩
abbrev ExcludeNonzeroMultiples := @p256_l31_corrected

def definition_a_5_3 (s : Set G) : Prop :=
  SpansUpToMultiples s ∧ IntegralIndependence s
abbrev IsRankBasis := @definition_a_5_3

theorem p257_l05 {s t : Set G} (hs : IsRankBasis s) (ht : t ⊆ s)
    (hspan : SpansUpToMultiples t) : t = s := by
  refine Set.Subset.antisymm ht fun x hx => ?_
  by_contra hn
  obtain ⟨k, hk, he⟩ := hspan x
  have hsub : t ⊆ s \ {x} := by
    intro y hy
    refine ⟨ht hy, ?_⟩
    intro he
    exact hn ((Set.mem_singleton_iff.mp he) ▸ hy)
  exact hk ((p256_l31_corrected _).mp hs.2 x hx k (span_mono hsub he))
abbrev MinimalSpanningSet := @p257_l05

lemma emptyBasisOfFinite (A : Type) [AddCommGroup A] [Finite A] (s : Set A) :
    IsRankBasis s ↔ s = ∅ := by
  have h : SpansUpToMultiples (∅ : Set A) := by
    intro x
    obtain ⟨n, hn, he⟩ := (is_add_torsion_of_finite x).exists_nsmul_eq_zero
    exact ⟨n, by omega, by simp [natCast_zsmul, he]⟩
  refine ⟨fun hs => (p257_l05 hs (Set.empty_subset _) h).symm, ?_⟩
  rintro rfl
  exact ⟨h, by simp [IntegralIndependence, definition_a_5_2]⟩

theorem p257_l08 (s : Set (ZMod 1)) : IsRankBasis s ↔ s = ∅ :=
  emptyBasisOfFinite _ s
abbrev EmptyTrivialBasis := p257_l08

theorem p257_l09 (s : Set G) (h : IntegralIndependence s) : (0 : G) ∉ s := by
  intro hz
  exact one_ne_zero ((p256_l31_corrected s).mp h 0 hz 1 (by simp))
abbrev ZeroIsDependent := @p257_l09

theorem p257_l11 : IsRankBasis ({1} : Set ℤ) := by
  refine ⟨fun x => ⟨1, one_ne_zero, mem_span_singleton.mpr ⟨x, by simp⟩⟩, ?_⟩
  exact LinearIndepOn.singleton' (by simp)
abbrev IntegerBasis := p257_l11

theorem p257_l12 : IsRankBasis ({(1,0),(0,1)} : Set (ℤ × ℤ)) := by
  constructor
  · intro x
    exact ⟨1, one_ne_zero, mem_span_pair.mpr ⟨x.1, x.2, by ext <;> simp⟩⟩
  · have hi : LinearIndependent ℤ (fun x : ({1} : Set ℤ) => (x : ℤ)) := p257_l11.2
    have h := hi.inl_union_inr hi
    change LinearIndepOn ℤ id
      (LinearMap.inl ℤ ℤ ℤ '' {1} ∪ LinearMap.inr ℤ ℤ ℤ '' {1}) at h
    simpa only [IntegralIndependence, definition_a_5_2, Set.image_singleton,
      LinearMap.inl_apply, LinearMap.inr_apply, Set.singleton_union] using h
abbrev IntegerPlaneBasis := p257_l12

theorem p257_l14 (s : Set (ZMod 2)) : IsRankBasis s ↔ s = ∅ := emptyBasisOfFinite _ s
abbrev EmptyBitBasis := p257_l14

theorem p257_l17 : IsRankBasis ({(1,0)} : Set (ℤ × ZMod 2)) := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨2, by decide, mem_span_singleton.mpr ⟨2*a, ?_⟩⟩
    have hb : (2 : ℤ) • b = 0 := (by decide : ∀ t : ZMod 2, (2 : ℤ) • t = 0) b
    apply Prod.ext
    · simp [zsmul_eq_mul]
    · simp [hb]
  · apply LinearIndepOn.singleton'
    intro k hk
    simpa using congrArg Prod.fst hk
abbrev MixedBasis := p257_l17

abbrev definition_a_6 (G : Type) [AddCommGroup G] := Module.finrank ℤ G
abbrev IntegralRank := definition_a_6

lemma maximalSpans {ι : Type} (v : ι → G) (hv : Function.Surjective v) :
    ∃ s : Set ι, LinearIndepOn ℤ v s ∧ SpansUpToMultiples (v '' s) := by
  obtain ⟨s, hi, hm⟩ := exists_maximal_linearIndepOn ℤ v
  refine ⟨s, hi, fun x => ?_⟩
  obtain ⟨i, rfl⟩ := hv x
  by_cases h : i ∈ s
  · exact ⟨1, one_ne_zero, by rw [one_smul]; exact subset_span ⟨i, h, rfl⟩⟩
  · exact hm i h

theorem p257_l19 (A : Type) [AddCommGroup A] : ∃ s : Set A, IsRankBasis s := by
  obtain ⟨s, hi, hs⟩ := maximalSpans (id : A → A) Function.surjective_id
  exact ⟨s, by simpa using hs, hi⟩
abbrev ExistenceOfRankBasis := p257_l19

private lemma finrankOfSpanningMultiples {R : Type} [CommRing R] [IsDomain R]
    [Module R G] [Module.Finite R G] (N : Submodule R G)
    (hN : ∀ x : G, ∃ k : R, k ≠ 0 ∧ k • x ∈ N) :
    Module.finrank R G = Module.finrank R N := by
  have hz : Module.finrank R (G ⧸ N) = 0 := by
    apply Module.finrank_eq_zero_iff_isTorsion.mpr
    intro q
    obtain ⟨x, rfl⟩ := N.mkQ_surjective q
    obtain ⟨k, hk, h⟩ := hN x
    refine ⟨⟨k, mem_nonZeroDivisors_of_ne_zero hk⟩, ?_⟩
    change k • N.mkQ x = 0
    rw [← map_smul, mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h
  rw [← N.finrank_quotient_add_finrank, hz, zero_add]

theorem p257_l21 [Module.Finite ℤ G] {s : Set G} (hs : IsRankBasis s) :
    s.Finite ∧ IntegralRank G = Nat.card s := by
  classical
  have hi : LinearIndepOn ℤ id s := hs.2
  letI : Finite s := hi.linearIndependent_restrict.finite
  letI := Fintype.ofFinite s
  refine ⟨Set.toFinite _, ?_⟩
  have he := finrankOfSpanningMultiples (span ℤ s) hs.1
  simpa [IntegralRank, definition_a_6, Nat.card_eq_fintype_card] using
    he.trans (finrank_span_set_eq_card hi)
abbrev RankCountsBasis := @p257_l21

theorem theorem_a_7 [Module.Finite ℤ G] {s t : Set G}
    (hs : IsRankBasis s) (ht : IsRankBasis t) : Nat.card s = Nat.card t :=
  (p257_l21 hs).2.symm.trans (p257_l21 ht).2
abbrev BasisCardinalityInvariant := @theorem_a_7

theorem exercise_a_4 [Module.Finite ℤ G] {s t : Set G}
    (hs : IsRankBasis s) (ht : IsRankBasis t) : Nat.card s = Nat.card t :=
  theorem_a_7 hs ht
abbrev ProveBasisCardinality := @exercise_a_4

lemma finiteRankZero (A : Type) [AddCommGroup A] [Finite A] : IntegralRank A = 0 :=
  Module.finrank_eq_zero_iff_isTorsion.mpr
    (AddMonoid.isTorsion_iff_isTorsion_int.mp is_add_torsion_of_finite)

theorem theorem_a_8 (G H : Type) [AddCommGroup G] [AddCommGroup H]
    [Module.Finite ℤ G] [Module.Finite ℤ H] :
    IntegralRank (G × H) = IntegralRank G + IntegralRank H := by
  let f := LinearMap.snd ℤ G H
  have e := (f.quotKerEquivOfSurjective LinearMap.snd_surjective).finrank_eq
  have d := (LinearEquiv.ofInjective (LinearMap.inl ℤ G H) LinearMap.inl_injective).finrank_eq
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
  rw [e, show LinearMap.ker f = LinearMap.range (LinearMap.inl ℤ G H) from
    LinearMap.ker_snd ℤ G H, ← d, add_comm] at h
  exact h.symm
abbrev DirectSumRank := theorem_a_8

theorem exercise_a_5 (G H : Type) [AddCommGroup G] [AddCommGroup H]
    [Module.Finite ℤ G] [Module.Finite ℤ H] :
    IntegralRank (G × H) = IntegralRank G + IntegralRank H :=
  theorem_a_8 G H
abbrev ProveRankAddition := exercise_a_5

theorem p257_l26 :
    IntegralRank (ZMod 1) = 0 ∧ IntegralRank ℤ = 1 ∧ IntegralRank (ZMod 2) = 0 ∧
    IntegralRank (ℤ × ℤ) = 2 ∧ IntegralRank (ℤ × ZMod 2) = 1 := by
  have hi : IntegralRank ℤ = 1 := by simp [IntegralRank, definition_a_6]
  rw [theorem_a_8, theorem_a_8, hi, finiteRankZero (ZMod 1), finiteRankZero (ZMod 2)]
  decide
abbrev FiveSampleRanks := p257_l26

end
end Kinsey.TopologyOfSurfaces.Appendix

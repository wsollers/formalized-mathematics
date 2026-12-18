import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Noetherian.Defs

namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixD
open Set

variable {R : Type*} [CommRing R] [nt : Nontrivial R]
include nt

theorem definition_D_3 (S : Set R) :
    (∃ I : Ideal R, (I : Set R) = S) ↔
      0 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧ (∀ r : R, ∀ x ∈ S, r * x ∈ S) := by
  constructor
  · rintro ⟨I, rfl⟩
    exact ⟨I.zero_mem, fun _ hx _ hy => I.add_mem hx hy, fun r _ => I.mul_mem_left r⟩
  · rintro ⟨z, a, m⟩
    exact ⟨{ carrier := S
             zero_mem' := z
             add_mem' := fun hx hy => a _ hx _ hy
             smul_mem' := by intro r x hx; exact m r x hx }, rfl⟩
abbrev IdealClosureCriterion := @definition_D_3

theorem p227_l09 (S : Set R) :
    (∃ I : Ideal R, (I : Set R) = S) ↔
      (∃ H : AddSubgroup R, (H : Set R) = S) ∧
      {x | ∃ r : R, ∃ y ∈ S, r * y = x} = S := by
  constructor
  · rintro ⟨I, rfl⟩
    refine ⟨⟨I.toAddSubgroup, rfl⟩, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨r, y, hy, rfl⟩
      exact I.mul_mem_left r hy
    · exact fun hx => ⟨1, x, hx, one_mul x⟩
  · rintro ⟨⟨H, rfl⟩, e⟩
    refine (definition_D_3 _).mpr ⟨H.zero_mem, fun _ hx _ hy => H.add_mem hx hy, ?_⟩
    intro r x hx
    exact (Set.ext_iff.mp e (r * x)).mp ⟨r, x, hx, rfl⟩
abbrev AdditiveSubgroupAbsorbingRing := @p227_l09

theorem p227_l10 (S : Set R) :
    Ideal.span S = sInf {I : Ideal R | S ⊆ I} := rfl
abbrev GeneratedIdealIntersection := @p227_l10

theorem p227_l11 (I : Ideal R) :
    I.FG ↔ ∃ (k : ℕ) (f : Fin k → R), Ideal.span (range f) = I :=
  Submodule.fg_iff_exists_fin_generating_family
abbrev FiniteIdealGenerators := @p227_l11

theorem p227_l12 (I : Ideal R) :
    I.IsPrincipal ↔ ∃ x : R, I = Ideal.span {x} := by
  rw [Submodule.isPrincipal_iff] <;> rfl
abbrev PrincipalIdealCriterion := @p227_l12

theorem p227_l13 [IsDomain R] :
    IsPrincipalIdealRing R ↔ ∀ I : Ideal R, I.IsPrincipal := by
  constructor
  · rintro ⟨h⟩; exact h
  · exact fun h => ⟨h⟩
abbrev PrincipalIdealDomainCriterion := @p227_l13

theorem p227_l14 : IsNoetherianRing R ↔ ∀ I : Ideal R, I.FG :=
  isNoetherianRing_iff_ideal_fg R
abbrev NoetherianCriterion := @p227_l14

theorem p227_l16 (A : Set (Ideal R)) :
    ∃ I : Ideal R, ∀ x : R, x ∈ I ↔ ∀ J ∈ A, x ∈ J :=
  ⟨sInf A, fun _ => ⟨fun h _ hJ => Ideal.mem_sInf.mp h hJ,
    fun h => Ideal.mem_sInf.mpr fun ⦃J⦄ hJ => h J hJ⟩⟩
abbrev ArbitraryIntersectionIdeal := @p227_l16

theorem p227_l17 {k : ℕ} (f : Fin k → R) (x : R) :
    x ∈ Ideal.span (range f) ↔ ∃ c : Fin k → R, ∑ i, c i * f i = x :=
  Ideal.mem_span_range_iff_exists_fun
abbrev FiniteIdealCombinations := @p227_l17

theorem p227_l21 {k : ℕ} (f : Fin k → R) :
    IsLeast {I : Ideal R | range f ⊆ I} (Ideal.span (range f)) ∧
      (Ideal.span (range f) : Set R) = {x | ∃ c : Fin k → R, ∑ i, c i * f i = x} :=
  ⟨⟨Ideal.subset_span, fun _ h => Ideal.span_le.mpr h⟩, Set.ext (p227_l17 f)⟩
abbrev SmallestIdealOfCombinations := @p227_l21

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixD

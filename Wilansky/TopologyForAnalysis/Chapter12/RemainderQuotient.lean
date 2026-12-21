import Wilansky.TopologyForAnalysis.Chapter08.Beta
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology Chapter04 Chapter08

variable {X : Type*} [TopologicalSpace X] [T35Space X]

private abbrev remainder (X : Type*) [TopologicalSpace X] :=
  (range (eta (X := X)))ᶜ

private def traceAtInfinity (X : Type*) [TopologicalSpace X] :
    C(Beta X,ℝ) →+ C(↥(remainder X),ℝ) where
  toFun F := F.restrict (remainder X)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem problem_12_3_205_extension (f : C(X,ℝ)) :
    f ∈ BoundedContinuousFunctions X ↔ ∃! F : C(Beta X,ℝ), F ∘ eta = f := by
  constructor
  · intro bounded
    obtain ⟨F,agrees⟩ := problem_8_3_1 f bounded
    refine ⟨F,agrees,fun G same => ?_⟩
    apply DFunLike.ext'
    apply Continuous.ext_on etaDense G.continuous F.continuous
    rintro _ ⟨x,rfl⟩
    exact congrFun (same.trans agrees.symm) x
  rintro ⟨F,agrees,_⟩
  by_contra unbounded
  exact problem_8_3_2 unbounded ⟨F,agrees⟩
abbrev BoundedFunctionsIdentifiedWithUniqueBetaExtensions := @problem_12_3_205_extension -- 287:10

theorem problem_12_3_205_kernel (F : C(Beta X,ℝ)) :
    F ∈ (traceAtInfinity X).ker ↔
      ∀ ε : ℝ, 0 < ε → IsCompact {x : X | ε ≤ |F (eta x)|} := by
  change F.restrict (remainder X) = 0 ↔ _
  constructor
  · intro vanishes ε positive
    let K := {z : Beta X | ε ≤ |F z|}
    have compact : IsCompact K := (isClosed_le continuous_const F.continuous.abs).isCompact
    apply etaEmbedding.isInducing.isCompact_preimage' compact
    intro z large
    by_contra outside
    have zero : F z = 0 := DFunLike.congr_fun vanishes (⟨z,outside⟩ : ↥(remainder X))
    exact positive.not_ge (by simpa [zero] using (show ε ≤ |F z| from large))
  intro compact
  ext z
  change F z.val = 0
  by_contra nonzero
  let ε := |F z.val| / 2
  have positive := abs_pos.mpr nonzero
  let K := {x : X | ε ≤ |F (eta x)|}
  have closed : IsClosed (eta '' K) := ((compact ε (half_pos positive)).image etaContinuous).isClosed
  have cover : (Set.univ : Set (Beta X)) ⊆ {y | |F y| ≤ ε} ∪ eta '' K := by
    rw [← (show Dense (range (eta (X := X))) from etaDense).closure_eq]
    apply closure_minimal _ ((isClosed_le F.continuous.abs continuous_const).union closed)
    rintro _ ⟨x,rfl⟩
    exact (le_total |F (eta x)| ε).imp_right fun hit => ⟨x,hit,rfl⟩
  obtain ⟨x,_,same⟩ := (cover (mem_univ z.val)).resolve_left (not_le.mpr (half_lt_self positive))
  exact z.property ⟨x,same⟩
abbrev RemainderKernelExactlyVanishingAtInfinity := @problem_12_3_205_kernel -- 287:10

theorem problem_12_3_205 [LocallyCompactSpace X] :
    Nonempty ((C(Beta X,ℝ) ⧸ (traceAtInfinity X).ker) ≃+ C(↥(remainder X),ℝ)) := by
  have closed : IsClosed (remainder X) := (problem_8_3_105.mp inferInstance).isClosed_compl
  have onto : Function.Surjective (traceAtInfinity X) :=
    fun f => ContinuousMap.exists_restrict_eq closed f
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective (traceAtInfinity X) onto⟩
abbrev LocallyCompactFunctionQuotientIsRemainderFunctionGroup := @problem_12_3_205 -- 287:10 ContinuousMap.exists_restrict_eq

end Wilansky.TopologyForAnalysis.Chapter12

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The finest locally convex topology on an infinite-dimensional vector space.
Every linear functional is continuous, so it is the Mackey topology of the
algebraic dual. Requiring all but finitely many of countably many coordinates
to vanish gives proper closed subspaces that cover the space. -/

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology

namespace FinestConvex
variable (E : Type*) [AddCommGroup E] [Module ℝ E]

def family : SeminormFamily ℝ E (Seminorm ℝ E) := id

abbrev topology : TopologicalSpace E := (family E).moduleFilterBasis.topology

variable {E}

theorem seminorms : @WithSeminorms ℝ E _ _ _ _ (family E) (topology E) :=
  @WithSeminorms.mk ℝ E _ _ _ _ (family E) (topology E) rfl

theorem finest [s : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] : topology E ≤ s := by
  have target := with_gaugeSeminormFamily (𝕜 := ℝ) (E := E)
  refine continuous_id_iff_le.mp (WithSeminorms.continuous_of_isBounded
    seminorms target (LinearMap.id : E →ₗ[ℝ] E) fun i => ?_)
  exact ⟨{(gaugeSeminormFamily ℝ E i).comp LinearMap.id}, 1, by simp [family]⟩

theorem functionals (f : E →ₗ[ℝ] ℝ) : @Continuous E ℝ (topology E) _ f := by
  letI := topology E
  have known := seminorms (E := E)
  refine known.continuous_of_isBounded (norm_withSeminorms ℝ ℝ) f fun _ => ?_
  exact ⟨{(normSeminorm ℝ ℝ).comp f}, 1, by simp [family]⟩

theorem meagre (large : ¬ FiniteDimensional ℝ E) : @IsMeagre E (topology E) univ := by
  letI := topology E
  have known := seminorms (E := E)
  haveI := known.topologicalAddGroup
  haveI := known.continuousSMul
  let b := Module.Basis.ofVectorSpace ℝ E
  haveI : Infinite (Module.Basis.ofVectorSpaceIndex ℝ E) := by
    by_contra h
    haveI := not_infinite_iff_finite.mp h
    exact large (Module.Finite.of_basis b)
  let e := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℝ E)
  let H (n : ℕ) : Submodule ℝ E := ⨅ m : Ici n, LinearMap.ker (b.coord (e m))
  have mem (n : ℕ) (x : E) : x ∈ H n ↔ ∀ m ≥ n, b.repr x (e m) = 0 := by simp [H]
  have cover : (⋃ n, (H n : Set E)) = univ := iUnion_eq_univ_iff.mpr fun x => by
    have : {m | b.repr x (e m) ≠ 0}.Finite :=
      (b.repr x).hasFiniteSupport.preimage e.injective.injOn
    obtain ⟨n, hn⟩ := this.bddAbove
    exact ⟨n + 1, (mem _ x).mpr fun m hm => by_contra fun h => by
      have := hn h; omega⟩
  rw [← cover]
  refine isMeagre_iUnion fun n => ?_
  have closed : IsClosed (H n : Set E) := by
    have : (H n : Set E) = ⋂ m : Ici n, {x | b.coord (e m) x = 0} := by ext; simp [mem]
    rw [this]
    exact isClosed_iInter fun m => isClosed_eq (functionals _) continuous_const
  refine (closed.isNowhereDense_iff.mpr ?_).isMeagre
  by_contra h
  have top := (H n).eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.mpr h)
  have := (mem n (b (e n))).mp (top ▸ Submodule.mem_top) n le_rfl
  simp at this

end FinestConvex

-- Supplied proof of Table 2 and Note 1 (printed pp. 334, 366, PDF 354:35, 386:8-9).
theorem p354_l35_a {E : Type*} [norm : NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (large : ¬ FiniteDimensional ℝ E) :
    ¬ IsMeagre (univ : Set E) ∧ ∃ t : TopologicalSpace E,
      @IsTopologicalAddGroup E t _ ∧ @ContinuousSMul ℝ E _ _ t ∧
      @LocallyConvexSpace ℝ E _ _ _ _ t ∧ t ≤ norm.toUniformSpace.toTopologicalSpace ∧
      (∀ f : E →ₗ[ℝ] ℝ, @Continuous E ℝ t _ f) ∧
      (∀ s : TopologicalSpace E, @IsTopologicalAddGroup E s _ → @ContinuousSMul ℝ E _ _ s →
        @LocallyConvexSpace ℝ E _ _ _ _ s → t ≤ s) ∧
      @IsMeagre E t univ := by
  refine ⟨not_isMeagre_of_isOpen isOpen_univ univ_nonempty, FinestConvex.topology E, ?_, ?_, ?_,
    FinestConvex.finest, FinestConvex.functionals, fun s h1 h2 h3 => @FinestConvex.finest E _ _ s h1 h2 h3,
    FinestConvex.meagre large⟩
  all_goals
    letI := FinestConvex.topology E
    have known := FinestConvex.seminorms (E := E)
  · exact known.topologicalAddGroup
  · exact known.continuousSMul
  · exact known.toLocallyConvexSpace
abbrev FinestConvexTopologyMeagre := @p354_l35_a

end Wilansky.TopologyForAnalysis.Appendix

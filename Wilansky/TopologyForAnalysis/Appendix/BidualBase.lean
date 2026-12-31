import Wilansky.TopologyForAnalysis.Chapter03.Sequences
import Wilansky.TopologyForAnalysis.Chapter12.InvariantMetrization
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Bornology
open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

private def dualTest (U : Set E) (n : ℕ) : Set (E →L[ℝ] ℝ) :=
  {f | ∀ x ∈ U, ‖f x‖ ≤ (n : ℝ)}

private lemma boundedTest {U : Set E} (near : U ∈ 𝓝 0) (n : ℕ) :
    IsVonNBounded ℝ (dualTest U n) := by
  apply ContinuousLinearMap.isVonNBounded_iff.mpr
  intro S bounded
  obtain ⟨r,positive,dilate⟩ := (bounded near).exists_pos
  have cover : S ⊆ r • U := dilate r (by rw [Real.norm_eq_abs,abs_of_pos positive])
  apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
  refine ⟨‖r‖ * n,?_⟩
  rintro _ ⟨f,hf,x,hx,rfl⟩
  obtain ⟨y,hy,rfl⟩ := cover hx
  change ‖f (r • y)‖ ≤ ‖r‖ * (n : ℝ)
  rw [map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (hf y hy) (norm_nonneg _)

-- If no test contains S, the escaping evaluations are unbounded on
-- the range of one null sequence, contrary to strong boundedness.
private lemma testsCofinal {U : ℕ → Set E} (base : (𝓝 0).HasAntitoneBasis U)
    {S : Set (E →L[ℝ] ℝ)} (bounded : IsVonNBounded ℝ S) :
    ∃ n, S ⊆ dualTest (U n) n := by
  by_contra missing
  have escape (n : ℕ) : ∃ f ∈ S, ∃ x ∈ U n, (n : ℝ) < ‖f x‖ := by
    by_contra! upper
    exact missing ⟨n,fun _ hf => upper _ hf⟩
  choose f inside x small large using escape
  have null : Tendsto x atTop (𝓝 0) := base.tendsto small
  have joint := ContinuousLinearMap.isVonNBounded_image2_apply bounded
    (null.isVonNBounded_range ℝ)
  obtain ⟨r,bound⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp joint
  obtain ⟨n,exceeds⟩ := exists_nat_gt r
  exact (exceeds.trans (large n)).not_ge (bound _ ⟨f n,inside n,x n,mem_range_self n,rfl⟩)

theorem p369_l14 [LocallyConvexSpace ℝ E] [MetrizableSpace E] :
    MetrizableSpace ((E →L[ℝ] ℝ) →L[ℝ] ℝ) := by
  let D := E →L[ℝ] ℝ
  let B := D →L[ℝ] ℝ
  obtain ⟨U,base⟩ := (𝓝 (0 : E)).exists_antitone_basis
  obtain ⟨V,scalar⟩ := (𝓝 (0 : ℝ)).exists_antitone_basis
  let W (p : ℕ × ℕ) := {g : B | ∀ f ∈ dualTest (U p.1) p.1, g f ∈ V p.2}
  have strong := ContinuousLinearMap.hasBasis_nhds_zero (σ := RingHom.id ℝ) (E := D) (F := ℝ)
  haveI : (𝓝 (0 : B)).IsCountablyGenerated := by
    apply (Chapter03.p047_l27 0).mpr
    refine ⟨_,countable_range W,?_,?_⟩
    · rintro _ ⟨⟨n,m⟩,rfl⟩
      exact strong.mem_iff.mpr ⟨(dualTest (U n) n,V m),
        ⟨boundedTest (base.mem n) n,scalar.mem m⟩,Subset.rfl⟩
    intro A near
    obtain ⟨⟨S,T⟩,⟨bounded,around⟩,inside⟩ := strong.mem_iff.mp near
    obtain ⟨n,covers⟩ := testsCofinal base bounded
    obtain ⟨m,small⟩ := scalar.mem_iff.mp around
    exact ⟨_,mem_range_self (f := W) (n,m),fun g hg =>
      inside (fun f hf => small (hg f (covers hf)))⟩
  have first : FirstCountableTopology B :=
    ⟨fun x => by rw [← map_add_left_nhds_zero x]; infer_instance⟩
  haveI : PseudoMetrizableSpace B :=
    (Chapter12.example_12_2_5 (G := Multiplicative B)).mpr first
  exact inferInstanceAs (MetrizableSpace B)
abbrev MetrizableLocallyConvexStrongBidual := @p369_l14

end Wilansky.TopologyForAnalysis.Appendix

import Wilansky.TopologyForAnalysis.Chapter12.VectorConstructions
import Wilansky.TopologyForAnalysis.Chapter12.CompleteQuotients

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [m : PseudoMetricSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {p : E → ℝ}

def cosetGauge (S : Submodule ℝ E) (p : E → ℝ) (y : E ⧸ S) :=
  sInf (p '' (S.mkQ ⁻¹' {y}))

theorem problem_12_4_11_a (S : Submodule ℝ E) (gauge : Paranorm p)
    (distance : ∀ x y : E, dist x y = p (x-y)) :
    Paranorm (cosetGauge S p) ∧
    (𝓝 (0 : E ⧸ S)).HasBasis (fun r : ℝ => 0 < r) (fun r => {y | cosetGauge S p y < r}) := by
  let projection := S.mkQ.toAddMonoidHom.toMultiplicative
  let radius (x : Multiplicative E) := p x.toAdd
  have length : AbsoluteValueFunction radius :=
    p258_l43 ⟨gauge.nonnegative,gauge.zero,gauge.symmetric,gauge.triangle⟩
  have zeroBasis : (𝓝 (0 : E)).HasBasis (fun r : ℝ => 0 < r) (fun r => {x | p x < r}) := by
    refine (Metric.nhds_basis_ball (x := (0 : E))).congr (fun _ => Iff.rfl) ?_
    intro r _
    ext x
    rw [Metric.mem_ball,distance,sub_zero,mem_setOf_eq]
  obtain ⟨valid,balls⟩ := lemma_12_3_1 (f := projection) length S.isQuotientMap_mkQ zeroBasis
  let h := cosetGauge S p
  have nonnegative (x : E ⧸ S) : 0 ≤ h x := valid.nonneg (.ofAdd x)
  have basis : (𝓝 (0 : E ⧸ S)).HasBasis (fun r : ℝ => 0 < r) (fun r => {y | h y < r}) :=
    balls
  have limit (u : ℕ → E ⧸ S) : Tendsto u atTop (𝓝 0) ↔
      Tendsto (fun n => h (u n)) atTop (𝓝 0) := by
    rw [basis.tendsto_right_iff,Metric.nhds_basis_ball.tendsto_right_iff]
    simp only [mem_setOf_eq,Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (nonnegative _)]
  refine ⟨⟨nonnegative, valid.unit, fun x => valid.inverse (.ofAdd x),
    fun x y => valid.triangle (.ofAdd x) (.ofAdd y), ?_⟩,basis⟩
  intro a b u x scalar small
  have shifted := (limit (fun n => u n-x)).mpr small
  have points : Tendsto u atTop (𝓝 x) := by simpa using shifted.add_const x
  exact (limit _).mp (by simpa using (scalar.smul points).sub_const (b • x))
abbrev InfimalParanormInducesVectorQuotient := @problem_12_4_11_a -- 294:22-25

theorem problem_12_4_11_b (S : Submodule ℝ E) (distance : ∀ x y : E, dist x y = p (x-y))
    [CompleteSpace E] :
    @CompleteSpace (Multiplicative (E ⧸ S)) (LeftStructure (Multiplicative (E ⧸ S))) := by
  have left : LeftInvariant (dist : Multiplicative E → Multiplicative E → ℝ) := by
    intro a x y
    change dist (a.toAdd+x.toAdd) (a.toAdd+y.toAdd) = dist x.toAdd y.toAdd
    rw [distance,distance,add_sub_add_left_eq_sub]
  apply lemma_12_3_2 (f := S.mkQ.toAddMonoidHom.toMultiplicative) S.isQuotientMap_mkQ
  rw [← example_12_1_7 left]
  exact (inferInstance : CompleteSpace E)
abbrev CompleteParanormedSpaceHasCompleteVectorQuotients := @problem_12_4_11_b -- 294:24-25

end Wilansky.TopologyForAnalysis.Chapter12

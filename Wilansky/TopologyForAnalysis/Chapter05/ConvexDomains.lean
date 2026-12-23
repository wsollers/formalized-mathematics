import Wilansky.TopologyForAnalysis.Chapter05.Invariants
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def radialMap {S : Set E} (convex : Convex ℝ S) (opened : IsOpen S)
    (center : 0 ∈ S) : E ≃ₜ S := by
  have positive (x : E) : 0 < 1 + gauge S x := by linarith [gauge_nonneg (s := S) x]
  have inside (y : S) : 0 < 1 - gauge S y.val :=
    sub_pos.2 (gauge_lt_one_of_mem_of_isOpen opened y.property)
  have regular := continuous_gauge convex (opened.mem_nhds center)
  have landsInside (x : E) : (1 + gauge S x)⁻¹ • x ∈ S := by
    apply setOf_gauge_lt_one_subset_self convex center (absorbent_nhds_zero (opened.mem_nhds center))
    rw [mem_setOf_eq, gauge_smul_of_nonneg (inv_nonneg.2 (positive x).le), smul_eq_mul,
      inv_mul_lt_iff₀ (positive x)]
    linarith
  refine
    { toFun := fun x => ⟨(1 + gauge S x)⁻¹ • x, landsInside x⟩
      invFun := fun y => (1 - gauge S y.val)⁻¹ • y.val
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := Continuous.subtype_mk
        (((continuous_const.add regular).inv₀ fun x => (positive x).ne').smul continuous_id) landsInside
      continuous_invFun := ((continuous_const.sub (regular.comp continuous_subtype_val)).inv₀
        fun y => (inside y).ne').smul continuous_subtype_val }
  · intro x
    dsimp
    rw [gauge_smul_of_nonneg (inv_nonneg.2 (positive x).le), smul_eq_mul, smul_smul]
    have identity : 1 - (1 + gauge S x)⁻¹ * gauge S x = (1 + gauge S x)⁻¹ := by
      field_simp [(positive x).ne']; ring
    rw [identity, inv_inv, mul_inv_cancel₀ (positive x).ne', one_smul]
  · intro y
    apply Subtype.ext
    dsimp
    rw [gauge_smul_of_nonneg (inv_nonneg.2 (inside y).le), smul_eq_mul, smul_smul]
    have identity : 1 + (1 - gauge S y.val)⁻¹ * gauge S y.val = (1 - gauge S y.val)⁻¹ := by
      field_simp [(inside y).ne']; ring
    rw [identity, inv_inv, mul_inv_cancel₀ (inside y).ne', one_smul]

def convexChart {S : Set E} (convex : Convex ℝ S) (opened : IsOpen S)
    (inhabited : S.Nonempty) : E ≃ₜ S :=
  let center := inhabited.choose
  let shift := Homeomorph.addLeft center
  let shifted := radialMap (convex.translate_preimage_right center)
    (opened.preimage shift.continuous) (by simpa [center] using inhabited.choose_spec)
  shifted.trans (shift.subtype (p := fun x => center + x ∈ S) (q := fun x => x ∈ S)
    fun _ => Iff.rfl)

def problem_5_1_202 {S T : Set E} (convexS : Convex ℝ S) (openS : IsOpen S)
    (nonemptyS : S.Nonempty) (convexT : Convex ℝ T) (openT : IsOpen T)
    (nonemptyT : T.Nonempty) : S ≃ₜ T :=
  (convexChart convexS openS nonemptyS).symm.trans (convexChart convexT openT nonemptyT)
abbrev OpenConvexDomainsHomeomorphic := @problem_5_1_202

theorem problem_5_1_1 {S T : Set ℝ} (intervalS : Convex ℝ S) (openS : IsOpen S)
    (nonemptyS : S.Nonempty) (intervalT : Convex ℝ T) (openT : IsOpen T)
    (nonemptyT : T.Nonempty) : Homeomorphic S T ∧ Homeomorphic S ℝ :=
  ⟨⟨problem_5_1_202 intervalS openS nonemptyS intervalT openT nonemptyT⟩,
    ⟨(convexChart intervalS openS nonemptyS).symm⟩⟩
abbrev OpenIntervalsIncludingRays := @problem_5_1_1

def unitChart : ℝ ≃ₜ Ioo (0 : ℝ) 1 :=
  convexChart (convex_Ioo _ _) isOpen_Ioo (nonempty_Ioo.2 zero_lt_one)

theorem p086_l11 : Homeomorphic ℝ (Ioo (0 : ℝ) 1) ∧
    Metric.ediam (univ : Set ℝ) = ⊤ ∧ Metric.ediam (Ioo (0 : ℝ) 1) < ⊤ :=
  ⟨⟨unitChart⟩, Metric.ediam_univ_of_noncompact, lt_top_iff_ne_top.2
    (Metric.isBounded_Ioo _ _).ediam_ne_top⟩
abbrev FiniteDiameterNotInvariant := p086_l11

theorem p086_l31 : Homeomorphic (Icc (0 : ℝ) 1 \ {0,1} : Set ℝ) ℝ := by
  have ends : Icc (0 : ℝ) 1 \ {0,1} = Ioo 0 1 := by
    ext x
    simp only [mem_sdiff,mem_Icc,mem_insert_iff,mem_singleton_iff,mem_Ioo]
    constructor
    · rintro ⟨⟨left,right⟩,missing⟩
      exact ⟨left.lt_of_ne (fun equal => missing (.inl equal.symm)),
        right.lt_of_ne (fun equal => missing (.inr equal))⟩
    · rintro ⟨left,right⟩
      exact ⟨⟨left.le,right.le⟩,not_or.mpr ⟨left.ne',right.ne⟩⟩
  rw [ends]
  exact ⟨unitChart.symm⟩
abbrev IntervalMinusEndpoints := p086_l31

theorem p086_l33 (a : ℝ) : ({a}ᶜ : Set ℝ) = Iio a ∪ Ioi a ∧
    Disjoint (Iio a) (Ioi a) ∧ Homeomorphic ℝ (Iio a) ∧ Homeomorphic ℝ (Ioi a) := by
  refine ⟨?_,disjoint_left.2 fun x below above =>
    lt_asymm (show x < a from below) (show a < x from above),
    ⟨convexChart (convex_Iio a) isOpen_Iio nonempty_Iio⟩,
    ⟨convexChart (convex_Ioi a) isOpen_Ioi nonempty_Ioi⟩⟩
  ext x
  change x ≠ a ↔ x < a ∨ a < x
  exact ne_iff_lt_or_gt
abbrev PunctureGivesTwoLines := p086_l33

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def problem_5_1_104 : Plane ≃ₜ {z : Plane | z 0 ^ 2 + z 1 ^ 2 < 1} := by
  refine Homeomorph.unitBall.trans (.setCongr ?_)
  ext z
  rw [mem_ball, dist_zero_right, mem_setOf_eq, ← sq_lt_sq₀ (norm_nonneg z) zero_le_one,
    EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]
abbrev PlaneToOpenDisk := problem_5_1_104

def p088_l22 (A : Type*) [TopologicalSpace A] :=
  ∀ x y : A, ∃ symmetry : A ≃ₜ A, symmetry x = y
abbrev Homogeneous := p088_l22

theorem problem_5_1_205_a : Homogeneous (Ioo (0 : ℝ) 1) := by
  intro x y
  refine ⟨unitChart.symm.trans
    ((Homeomorph.addLeft (unitChart.symm y - unitChart.symm x)).trans unitChart), ?_⟩
  change unitChart (unitChart.symm y - unitChart.symm x + unitChart.symm x) = y
  simp
abbrev OpenIntervalHomogeneous := problem_5_1_205_a

theorem problem_5_1_205_b : ¬ Homogeneous (Ioc (0 : ℝ) 1) := by
  let last : Ioc (0 : ℝ) 1 := ⟨1,zero_lt_one,le_rfl⟩
  letI : Inhabited (Ioc (0 : ℝ) 1) := ⟨last⟩
  let middle : Ioc (0 : ℝ) 1 := ⟨1/2,by norm_num,by norm_num⟩
  let lower : Ioc (0 : ℝ) 1 := ⟨1/4,by norm_num,by norm_num⟩
  intro transitive
  obtain ⟨change,equal⟩ := transitive last middle
  rcases change.continuous.strictMono_of_inj change.injective with increasing | decreasing
  · have bound := increasing.monotone (show change.symm last ≤ last from
      (change.symm last).property.2)
    rw [change.apply_symm_apply,equal] at bound
    exact (show middle < last from show (1:ℝ)/2 < 1 by norm_num).not_ge bound
  · have bound := decreasing.antitone (show change.symm lower ≤ last from
      (change.symm lower).property.2)
    rw [change.apply_symm_apply,equal] at bound
    exact (show lower < middle from show (1:ℝ)/4 < 1/2 by norm_num).not_ge bound
abbrev HalfOpenIntervalNotHomogeneous := problem_5_1_205_b

end Wilansky.TopologyForAnalysis.Chapter05

import Trench.IntroductionToRealAnalysis.Chapter08.Functions
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc
import Lebl.BasicAnalysis1.Chapter05.Averages

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Filter Set Metric Topology
open scoped NNReal
variable {X : Type*} [MetricSpace X] {f : X → X} {r : ℝ≥0}

def definition_8_3_9 (f : X → X) := ∃ r : ℝ≥0, 0 < r ∧ ContractingWith r f
abbrev StrictContraction := @definition_8_3_9
theorem p557_l23 (h : StrictContraction f) : UniformContinuous f := by
  obtain ⟨_,_,c⟩ := h
  exact c.toLipschitzWith.uniformContinuous
abbrev ContractionsUniformlyContinuous := @p557_l23
theorem theorem_8_3_10 [CompleteSpace X] [Nonempty X] (h : StrictContraction f) :
    ∃! x, f x = x := by
  obtain ⟨_,_,c⟩ := h
  exact ⟨_,c.fixedPoint_isFixedPt,fun _ e => c.fixedPoint_unique e⟩
abbrev UniqueContractionFixedPoint := @theorem_8_3_10
abbrev p557_l40 := @ContractingWith.tendsto_iterate_fixedPoint
abbrev ConvergenceFromArbitraryStart := @p557_l40
abbrev p558_l03 := @LipschitzWith.dist_iterate_succ_le_geometric
abbrev GeometricSteps := @p558_l03

theorem p558_l11_corrected (c : ContractingWith r f) (x : X) {m n : ℕ} (h : m ≤ n) :
    dist (f^[m] x) (f^[n] x) ≤ dist x (f x) * ((r:ℝ)^m - (r:ℝ)^n) / (1-(r:ℝ)) ∧
    dist (f^[m] x) (f^[n] x) ≤ dist x (f x) * (r:ℝ)^m / (1-(r:ℝ)) := by
  suffices d : dist (f^[m] x) (f^[n] x) * (1-(r:ℝ)) ≤
      dist x (f x) * ((r:ℝ)^m - (r:ℝ)^n) from
    ⟨(le_div_iff₀ c.one_sub_K_pos).mpr d,(le_div_iff₀ c.one_sub_K_pos).mpr
      (d.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) dist_nonneg))⟩
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have t := dist_triangle (f^[m] x) (f^[n] x) (f^[n+1] x)
    have p := c.toLipschitzWith.dist_iterate_succ_le_geometric x n
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right t c.one_sub_K_pos.le,
      mul_le_mul_of_nonneg_right p c.one_sub_K_pos.le]
abbrev ScaledGeometricTail := @p558_l11_corrected

theorem p558_l11_counterexample :
    ContractingWith (1/2:ℝ≥0) (fun _ : ℝ => (0:ℝ)) ∧
    ¬ dist (3:ℝ) 0 < (1/2:ℝ)^0 / (1-1/2) ∧ ¬ dist (0:ℝ) 0 < dist (0:ℝ) 0 / (1-1/2) := by
  refine ⟨⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩,by norm_num [Real.dist_eq]⟩
  rw [dist_self]; positivity
abbrev MissingScaleAndStationaryOrbit := p558_l11_counterexample

variable {a b : ℝ}
abbrev SegmentMap (a b : ℝ) := C(Icc a b,ℝ)
def extendAlong (e : a ≤ b) (u : SegmentMap a b) (t : ℝ) := u (projIcc a b e t)
lemma extCont (e : a ≤ b) (u : SegmentMap a b) : Continuous (extendAlong e u) :=
  u.continuous.comp continuous_projIcc

variable (e : a ≤ b) (K : C(Icc a b × Icc a b,ℝ)) (h : SegmentMap a b) (l : ℝ)
def integrand (u : SegmentMap a b) (x : Icc a b) (y : ℝ) :=
  K (x,projIcc a b e y) * extendAlong e u y

lemma kernelCont (u : SegmentMap a b) : Continuous (integrand e K u).uncurry :=
  (K.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))).mul
    ((extCont e u).comp continuous_snd)

def fredholm (u : SegmentMap a b) : SegmentMap a b :=
  ⟨fun x => h x + l * ∫ y in a..b, integrand e K u x y,
    h.continuous.add (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := MeasureTheory.volume) (kernelCont e K u) a b))⟩

theorem p558_l43_corrected {M : ℝ} (hM : 0 ≤ M) (k : ∀ z, |K z| ≤ M)
    (u v : SegmentMap a b) :
    dist (fredholm e K h l u) (fredholm e K h l v) ≤ |l| * M * (b-a) * dist u v := by
  have w := sub_nonneg.mpr e
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro x
  have c (g : SegmentMap a b) : Continuous (integrand e K g x) :=
    (kernelCont e K g).comp (continuous_const.prodMk continuous_id)
  have m : ‖∫ y in a..b, integrand e K u x y - integrand e K v x y‖ ≤ M*dist u v*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y _
    unfold integrand extendAlong
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,← Real.dist_eq]
    exact mul_le_mul (k _) (ContinuousMap.dist_apply_le_dist _) dist_nonneg hM
  rw [abs_of_nonneg w,intervalIntegral.integral_sub ((c u).intervalIntegrable _ _)
    ((c v).intervalIntegrable _ _),Real.norm_eq_abs] at m
  rw [Real.dist_eq]
  simp only [fredholm,ContinuousMap.coe_mk,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left m (abs_nonneg l)).trans_eq (by ring)
abbrev KernelInputDifferenceEstimate := @p558_l43_corrected

theorem p558_l43_counterexample :
    let F := fredholm (a := 0) (b := 1) zero_le_one 1 0 (1/2)
    let x : Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
    ¬ |F 0 x - F 1 x| ≤ |(1/2:ℝ)| *
      ∫ t in (0:ℝ)..1, |(0:ℝ) - extendAlong zero_le_one (F 0) t| := by
  norm_num [fredholm,integrand,extendAlong,intervalIntegral.integral_const]
abbrev UnitKernelConstantDataObstruction := p558_l43_counterexample

theorem example_8_3_2 {M : ℝ} (hM : 0 < M) (k : ∀ z, |K z| ≤ M)
    (ab : a < b) (small : |l| < 1/(M*(b-a))) :
    ∃! u : SegmentMap a b, ∀ x,
      u x = h x + l * Lebl.BasicAnalysis1.Chapter05.area (integrand ab.le K u x) a b := by
  have w := sub_pos.mpr ab
  let q : ℝ≥0 := ⟨|l| * M * (b-a),by positivity⟩
  have p : q < 1 := by
    change |l| * M * (b-a) < (1:ℝ)
    rw [mul_assoc]
    exact (lt_div_iff₀ (by positivity)).mp small
  have c : ContractingWith q (fredholm ab.le K h l) :=
    ⟨p,lipschitzWith_iff_dist_le_mul.mpr (p558_l43_corrected ab.le K h l hM.le k)⟩
  have eq (u : SegmentMap a b) : fredholm ab.le K h l u = u ↔ ∀ x,
      u x = h x + l * Lebl.BasicAnalysis1.Chapter05.area (integrand ab.le K u x) a b := by
    have t (x : Icc a b) : Continuous (integrand ab.le K u x) :=
      (kernelCont ab.le K u).comp (continuous_const.prodMk continuous_id)
    constructor
    · intro r x
      rw [Lebl.BasicAnalysis1.Chapter05.continuousBridge ab.le (t x).continuousOn]
      exact (DFunLike.congr_fun r x).symm
    intro r
    ext x
    have j := r x
    rw [Lebl.BasicAnalysis1.Chapter05.continuousBridge ab.le (t x).continuousOn] at j
    exact j.symm
  exact ⟨_,(eq _).mp c.fixedPoint_isFixedPt,fun u hu => c.fixedPoint_unique ((eq u).mpr hu)⟩
abbrev SmallFredholmUniqueSolution := @example_8_3_2
end Trench.IntroductionToRealAnalysis.Chapter08

import Vasudeva.MetricSpaces.Chapter03.Affine
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Filter Topology Chapter01
variable {a b : ℝ}

def kernelProduct (order : a ≤ b) (K : C(Icc a b × Icc a b, ℝ))
    (u : C(Icc a b, ℝ)) (x : Icc a b) (t : ℝ) :=
  K (x, projIcc a b order t) * extension order u t

lemma kernelContinuous (order : a ≤ b) (K : C(Icc a b × Icc a b, ℝ)) (u : C(Icc a b, ℝ)) :
    Continuous (Function.uncurry (kernelProduct order K u)) :=
  (K.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))).mul
    (u.continuous.comp (continuous_projIcc.comp continuous_snd))

def fredholm (order : a ≤ b) (K : C(Icc a b × Icc a b, ℝ)) (g : C(Icc a b, ℝ))
    (c : ℝ) (u : C(Icc a b, ℝ)) : C(Icc a b, ℝ) :=
  ⟨fun x => c * (∫ t in a..b, kernelProduct order K u x t) + g x,
    (continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (kernelContinuous order K u) a b)).add g.continuous⟩

-- 158:37-50 The integral operator has Lipschitz constant bounded by the kernel norm times length.
theorem p158_l37 (order : a ≤ b) (K : C(Icc a b × Icc a b, ℝ)) (g : C(Icc a b, ℝ))
    (c : ℝ) (u v : C(Icc a b, ℝ)) :
    dist (fredholm order K g c u) (fredholm order K g c v) ≤ |c| * ‖K‖ * (b-a) * dist u v := by
  have length := sub_nonneg.mpr order
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro x
  have integrable (h : C(Icc a b, ℝ)) : IntervalIntegrable (kernelProduct order K h x)
      MeasureTheory.volume a b := ((kernelContinuous order K h).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  simp only [fredholm, ContinuousMap.coe_mk, Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub,
    ← intervalIntegral.integral_sub (integrable u) (integrable v), abs_mul]
  have estimate : ∀ t : ℝ, ‖kernelProduct order K u x t - kernelProduct order K v x t‖ ≤
      ‖K‖ * dist u v := by
    intro t
    unfold kernelProduct
    rw [← mul_sub, norm_mul, ← dist_eq_norm]
    exact mul_le_mul (K.norm_coe_le_norm _) (ContinuousMap.dist_apply_le_dist _)
      dist_nonneg (norm_nonneg _)
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (fun t _ => estimate t)
  rw [Real.norm_eq_abs, abs_of_nonneg length] at bound
  exact (mul_le_mul_of_nonneg_left bound (abs_nonneg c)).trans_eq (by ring)
abbrev FredholmEstimate := @p158_l37

-- 158:29-50 All sufficiently small real parameters yield exactly one continuous solution.
theorem exercise_3_8_25 (order : a ≤ b) (K : C(Icc a b × Icc a b, ℝ)) (g : C(Icc a b, ℝ)) :
    ∀ᶠ c : ℝ in 𝓝 0, ∃! u : C(Icc a b, ℝ),
      ∀ x, u x = c * (∫ t in a..b, kernelProduct order K u x t) + g x := by
  have regular : Continuous (fun c : ℝ => |c| * ‖K‖ * (b-a)) := by fun_prop
  filter_upwards [regular.continuousAt.eventually (gt_mem_nhds
    (by simp : |(0:ℝ)| * ‖K‖ * (b-a) < 1))] with c small
  obtain ⟨u, fixed, unique⟩ := uniqueFixed (contractionOfBound small (p158_l37 order K g c))
  exact ⟨u, fun x => DFunLike.congr_fun fixed.symm x,
    fun v solution => unique v (ContinuousMap.ext fun x => (solution x).symm)⟩
abbrev FredholmSmallParameter := @exercise_3_8_25

def relax (f : C(Icc a b × ℝ, ℝ)) (m M : ℝ) (u : C(Icc a b, ℝ)) : C(Icc a b, ℝ) :=
  ⟨fun x => u x - 2/(M+m) * f (x, u x),
    u.continuous.sub (continuous_const.mul (f.continuous.comp
      (continuous_id.prodMk u.continuous)))⟩

-- 158:51-159:36 Positive two-sided secant control gives a contracting residual iteration.
theorem equation_3_24 (f : C(Icc a b × ℝ, ℝ)) {m M : ℝ} (positive : 0 < m) (ordered : m ≤ M)
    (slopes : ∀ x y z, y ≠ z → (f (x,y) - f (x,z))/(y-z) ∈ Icc m M) :
    ∀ u v, dist (relax f m M u) (relax f m M v) ≤ (M-m)/(M+m) * dist u v := by
  have denominator : 0 < M+m := by linarith
  have factor : 0 ≤ (M-m)/(M+m) := div_nonneg (sub_nonneg.mpr ordered) denominator.le
  intro u v
  apply (ContinuousMap.dist_le (mul_nonneg factor dist_nonneg)).mpr
  intro x
  by_cases same : u x = v x
  · simpa [relax, same] using (mul_nonneg factor (dist_nonneg (x := u) (y := v)))
  let ratio := (f (x,u x)-f (x,v x))/(u x-v x)
  have bounded : ratio ∈ Icc m M := slopes x _ _ same
  have control : |1 - 2/(M+m)*ratio| ≤ (M-m)/(M+m) := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith [bounded.1, bounded.2]
  have identity : relax f m M u x - relax f m M v x =
      (1 - 2/(M+m)*ratio)*(u x-v x) := by
    simp only [relax, ContinuousMap.coe_mk, ratio]
    field_simp [sub_ne_zero.mpr same]; ring
  rw [Real.dist_eq, identity, abs_mul, ← Real.dist_eq (u x) (v x)]
  exact mul_le_mul control (ContinuousMap.dist_apply_le_dist x) dist_nonneg factor
abbrev SecantContractionEstimate := @equation_3_24

-- 158:51-159:49 The zero level on a vertical strip is the graph of one continuous function.
theorem exercise_3_8_26 (order : a ≤ b) (f : C(Icc a b × ℝ, ℝ)) {m M : ℝ} (positive : 0 < m)
    (slopes : ∀ x y z, y ≠ z → (f (x,y) - f (x,z))/(y-z) ∈ Icc m M) :
    ∃! g : C(Icc a b, ℝ), ∀ x, f (x,g x) = 0 := by
  have sample := slopes ⟨a, left_mem_Icc.mpr order⟩ 0 1 zero_ne_one
  have ordered := sample.1.trans sample.2
  have denominator : 0 < M+m := by linarith
  have small : (M-m)/(M+m) < 1 := (div_lt_one denominator).mpr (by linarith)
  obtain ⟨g, fixed, unique⟩ := uniqueFixed
    (contractionOfBound small (equation_3_24 f positive ordered slopes))
  refine ⟨g, fun x => ?_, fun h solution => unique _ (ContinuousMap.ext fun x => ?_)⟩
  · have eq : g x - 2/(M+m) * f (x,g x) = g x := DFunLike.congr_fun fixed x
    exact (mul_eq_zero.mp (sub_eq_self.mp eq)).resolve_left (by positivity)
  · simp [relax, solution]
abbrev UniqueContinuousZeroGraph := @exercise_3_8_26

end Vasudeva.MetricSpaces.Chapter03

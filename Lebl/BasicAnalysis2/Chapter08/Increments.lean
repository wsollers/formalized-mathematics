import Lebl.BasicAnalysis2.Chapter08.Derivative
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Operator.Asymptotics

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Filter Set Asymptotics
open scoped Topology Matrix InnerProductSpace

theorem coordinateBound {n : ℕ} (h : E n) (i : Fin n) : |h i| ≤ ‖h‖ := by
  exact PiLp.norm_apply_le h i

private theorem secondOrder {F : E 2 → E 2} {A : Mat 2 2}
    (b : ∀ (h : E 2) (i : Fin 2), ‖h‖ < 1 →
      |F h i - F 0 i - op A h i| ≤ 4*‖h‖^2) : HasFDerivAt F (op A) 0 := by
  rw [vectorDerivative]
  intro i
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E 2) (show 0 < min 1 (ε/4) by positivity)] with h hh
  rw [Metric.mem_ball,dist_zero_right,lt_min_iff] at hh
  rw [zero_add,Real.norm_eq_abs]
  exact (b h i hh.1).trans (by nlinarith [mul_le_mul_of_nonneg_right hh.2.le (norm_nonneg h)])

theorem exercise_8_3_3_a :
    HasFDerivAt (fun z : E 2 => plane (1+z 0+z 0*z 1) (z 0)) (op !![1,0;1,0]) 0 := by
  apply secondOrder
  intro h i _
  fin_cases i <;> simp [plane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail] <;> ring_nf
  all_goals
    try rw [abs_mul]
    nlinarith [mul_le_mul (coordinateBound h 0) (coordinateBound h 1) (abs_nonneg _) (norm_nonneg _)]
abbrev CrossTermRemainder := exercise_8_3_3_a -- 43:33-35 The mixed product contributes only quadratic error.

theorem exercise_8_3_3_b :
    HasFDerivAt (fun z : E 2 => plane (z 1-z 1^10) (z 0)) (op !![0,1;1,0]) 0 := by
  apply secondOrder
  intro h i hh
  have b := pow_le_pow_of_le_one (abs_nonneg (h 1)) ((coordinateBound h 1).trans hh.le) (show 2 ≤ 10 by decide)
  have k := pow_le_pow_left₀ (abs_nonneg _) (coordinateBound h 1) 2
  fin_cases i <;> simp [plane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail] <;> ring_nf
  all_goals (try simp only [abs_neg,abs_pow,abs_zero]); nlinarith
abbrev ExchangeWithHighPower := exercise_8_3_3_b -- 43:36-37 On the unit ball the tenth power is bounded by the square.

theorem exercise_8_3_3_c :
    HasFDerivAt (fun z : E 2 => plane ((z 0+z 1+1)^2) ((z 0-z 1+2)^2)) (op !![2,2;4,-4]) 0 := by
  apply secondOrder
  intro h i _
  have h₀ := abs_le.mp (coordinateBound h 0)
  have h₁ := abs_le.mp (coordinateBound h 1)
  fin_cases i <;> simp [plane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]
  · rw [show (h 0+h 1+1)^2 - 1 - (2*h 0+2*h 1) = (h 0+h 1)^2 by ring,
      abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (show 0 ≤ 2*‖h‖-(h 0+h 1) by linarith)
      (show 0 ≤ 2*‖h‖+(h 0+h 1) by linarith)]
  · have e := mul_nonneg (show 0 ≤ 2*‖h‖-(h 0-h 1) by linarith)
      (show 0 ≤ 2*‖h‖+(h 0-h 1) by linarith)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (h 0-h 1)]
abbrev SquaredAffinePair := exercise_8_3_3_c -- 43:38-39 Expand both squares; the residuals are squares of the sum and difference.

theorem exercise_8_3_4 {f g : ℝ → ℝ} (df : Differentiable ℝ f) (dg : Differentiable ℝ g)
    (z : E 2) : HasFDerivAt (fun x : E 2 => plane (f (x 0)) (g (x 1)))
      (op !![deriv f (z 0),0;0,deriv g (z 1)]) z := by
  have aux (u : ℝ → ℝ) (d : Differentiable ℝ u) (i : Fin 2) :
      (fun h : E 2 => u (z i+h i)-u (z i)-h i*deriv u (z i)) =o[𝓝 0] fun h => h := by
    have he := hasDerivAt_iff_isLittleO_nhds_zero.mp (d (z i)).hasDerivAt
    have t : Tendsto (coord i) (𝓝 (0 : E 2)) (𝓝 0) := by simpa using (coord i).continuous.tendsto 0
    exact (he.comp_tendsto t).trans_isBigO ((coord i).isBigO_id _)
  apply vectorDerivative.mpr
  intro i
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  fin_cases i
  · simpa [coord,plane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,mul_comm] using aux f df 0
  · simpa [coord,plane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,mul_comm] using aux g dg 1
abbrev SeparatedIncrements := @exercise_8_3_4 -- 43:40-43 Pull the defining small remainders back by coordinate projections.

def ratio (z : E 2) := z 0*z 1/(z 0^2+z 1^2)
def weighted (z : E 2) := z 0^2*z 1/(z 0^2+z 1^2)
theorem radialNe {z : E 2} (h : z ≠ 0) : z 0^2+z 1^2 ≠ 0 := by
  rw [← Fin.sum_univ_two (fun i => z i ^ 2),← EuclideanSpace.real_norm_sq_eq]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)

theorem exercise_8_3_5_a (z : E 2) (i : Fin 2) :
    ∃ a, HasPartial ratio a z i := by
  by_cases h : z = 0
  · subst z
    refine ⟨0,?_⟩
    unfold HasPartial definition_8_3_8 HasLineDerivAt
    fin_cases i <;> simp [ratio,axis,hasDerivAt_const]
  · have hn := radialNe h
    have d : DifferentiableAt ℝ ratio z := by unfold ratio; fun_prop (disch := assumption)
    exact ⟨_,d.hasFDerivAt.hasLineDerivAt _⟩
abbrev RatioAxisLimits := exercise_8_3_5_a -- 43:44-55 Off zero use a quotient; on the two axes the restriction vanishes.

theorem exercise_8_3_5_b : ¬ ContinuousAt ratio 0 ∧ ¬ DifferentiableAt ℝ ratio 0 := by
  suffices h : ¬ ContinuousAt ratio 0 from ⟨h,fun d => h d.continuousAt⟩
  intro h
  have t : Tendsto (fun r : ℝ => r • plane 1 1) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun r : ℝ => r • plane 1 1) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have b : Tendsto (fun r : ℝ => ratio (r • plane 1 1)) (𝓝[≠] 0) (𝓝 (1/2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    change r ≠ 0 at hr
    simp [ratio,plane]
    field_simp
    <;> ring
  have e := tendsto_nhds_unique (h.tendsto.comp t) b
  norm_num [ratio] at e
abbrev RatioDiagonalJump := exercise_8_3_5_b -- 43:56-44:8 The punctured diagonal has constant value one half.

theorem weightedOrigin (v : E 2) : HasLineDerivAt ℝ weighted (weighted v) 0 v := by
  have e (t : ℝ) : weighted (0+t • v) = t * weighted v := by
    by_cases ht : t = 0
    · simp [ht,weighted]
    by_cases hv : v = 0
    · simp [hv,weighted]
    simp [weighted,show (t*v 0)^2+(t*v 1)^2 = t^2*(v 0^2+v 1^2) by ring]
    field_simp [radialNe hv]
    <;> ring
  unfold HasLineDerivAt
  simp_rw [e]
  simpa using (hasDerivAt_id' (0:ℝ)).mul_const (weighted v)

theorem exercise_8_3_6_b (z v : E 2) : ∃ a, HasLineDerivAt ℝ weighted a z v := by
  by_cases h : z = 0
  · subst z; exact ⟨_,weightedOrigin v⟩
  have hn := radialNe h
  have d : DifferentiableAt ℝ weighted z := by unfold weighted; fun_prop (disch := assumption)
  exact ⟨_,d.hasFDerivAt.hasLineDerivAt _⟩
abbrev WeightedAllLines := exercise_8_3_6_b -- 44:9-20 Homogeneity supplies every line derivative at zero, even without normalizing.
theorem exercise_8_3_6_a (z : E 2) (i : Fin 2) : ∃ a, HasPartial weighted a z i :=
  exercise_8_3_6_b z (axis i)
abbrev WeightedAxes := exercise_8_3_6_a -- 44:17-19 Specialize the line result to coordinate directions.

theorem exercise_8_3_6_c : ContinuousAt weighted 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε,hε,fun z hz => ?_⟩
  rw [dist_zero_right] at hz
  have b : |z 0 ^ 2 / (z 0 ^ 2+z 1 ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    by_cases h : z = 0
    · simp [h]
    exact (div_le_one (lt_of_le_of_ne (by positivity) (radialNe h).symm)).mpr (by nlinarith)
  rw [Real.dist_eq,show weighted 0 = 0 by simp [weighted],sub_zero,weighted,mul_div_right_comm,abs_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) b) ((coordinateBound z 1).trans_lt hz)
abbrev WeightedAtZero := exercise_8_3_6_c -- 44:21-21 The absolute value is bounded by the second coordinate magnitude.

theorem exercise_8_3_6_d : ¬ DifferentiableAt ℝ weighted 0 := by
  intro d
  have k (v : E 2) := (d.hasFDerivAt.hasLineDerivAt v).unique (weightedOrigin v)
  have e := p040_l11 d.hasFDerivAt (plane 1 1)
  rw [k,Fin.sum_univ_two] at e
  simp only [part,(weightedOrigin _).lineDeriv] at e
  norm_num [weighted,axis,plane] at e
abbrev WeightedNonlinearSlope := exercise_8_3_6_d -- 44:22-28 The coordinate slopes vanish but the diagonal slope does not.

theorem continuousPlane {X : Type*} [TopologicalSpace X] {x y : X → ℝ}
    (hx : Continuous x) (hy : Continuous y) : Continuous fun u => plane (x u) (y u) := by
  unfold plane
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun u => ![x u,y u]) (continuous_pi ?_)
  intro i
  fin_cases i
  · exact hx
  · exact hy

def singular (z : E 2) := z 1*(z 0^2+z 1^2)/z 0
theorem exercise_8_3_16 (v : E 2) : HasLineDerivAt ℝ singular 0 0 v ∧
    ∀ z : E 2, z 0 = 0 → ¬ ContinuousAt singular z := by
  constructor
  · have e (t : ℝ) : singular (0+t • v) = t^2 * singular v := by
      by_cases h : t = 0
      · simp [h,singular]
      by_cases hv : v 0 = 0
      · simp [singular,hv]
      simp [singular]; field_simp
    unfold HasLineDerivAt
    simp_rw [e]
    simpa using ((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (singular v)
  · intro z hz hc
    let p := fun t : ℝ => plane (t^3) (z 1+t)
    have hp : Tendsto p (𝓝[≠] 0) (𝓝 z) := by
      have h : Continuous p := continuousPlane (by fun_prop) (by fun_prop)
      have e : p 0 = z := by ext i; fin_cases i <;> simp [p,plane,hz]
      simpa only [e] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have e (t : ℝ) (ht : t ≠ 0) :
        singular (p t)*t^3 = (z 1+t)*((t^3)^2+(z 1+t)^2) := by
      simp [singular,p,plane,ht]
    have u : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := ((hc.tendsto.comp hp).mul (u.pow 3)).congr'
      (show (fun t => singular (p t)*t^3) =ᶠ[𝓝[≠] 0] _ from
        Eventually.mono (show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin) e)
    have lim := (tendsto_const_nhds (x := z 1)).add u
    have eq := tendsto_nhds_unique h (lim.mul (((u.pow 3).pow 2).add (lim.pow 2)))
    have hy : z 1 = 0 := by simpa using eq
    have k : Tendsto (fun t => singular (p t)) (𝓝[≠] 0) (𝓝 1) := by
      apply (show Tendsto (fun t => t^4+1) (𝓝[≠] (0:ℝ)) (𝓝 1) by simpa using (u.pow 4).add_const 1).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply mul_right_cancel₀ (pow_ne_zero 3 (show t ≠ 0 from ht))
      rw [e t ht,hy]; ring
    have a := tendsto_nhds_unique (hc.tendsto.comp hp) k
    simp [singular,hz] at a
abbrev VanishingSlopesWithSingularity := exercise_8_3_16 -- 45:48-52 Quadratic along each line; a cubic transverse approach detects discontinuity all along the vertical axis.

end Lebl.BasicAnalysis2.Chapter08

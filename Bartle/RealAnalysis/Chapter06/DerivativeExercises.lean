import Bartle.RealAnalysis.Chapter06.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Filter Topology Real Chapter04 Chapter05
open scoped Classical
variable {x c d : ℝ} {f : ℝ → ℝ}

theorem byQuotient {q : ℝ → ℝ} (h : ContinuousAt q x) (v : q x = d)
    (e : ∀ᶠ t in 𝓝[≠] x, q t = (f t - f x)/(t-x)) : HasDerivAt f d x := by
  rw [hasDerivAt_iff_tendsto_slope,← v]
  exact (h.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (e.mono fun t ht => ht.trans (slope_def_field f x t).symm)

theorem hint_6_1_1_a (x h : ℝ) (p : h ≠ 0) :
    ((x+h)^3-x^3)/h = 3*x^2+3*x*h+h^2 := by field_simp; ring

theorem exercise_6_1_1_a (x : ℝ) : HasDerivAt (fun t => t^3) (3*x^2) x := by
  apply byQuotient (q := fun t => t^2+t*x+x^2) (by fun_prop) (by ring)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : t-x ≠ 0 := sub_ne_zero.mpr ht
  field_simp; ring

theorem exercise_6_1_1_b (h : x ≠ 0) : HasDerivAt (fun t => 1/t) (-1/x^2) x := by
  apply byQuotient (q := fun t => -1/(x*t)) (by fun_prop (disch := exact mul_ne_zero h h)) (by rw [sq])
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds h)]
    with t ht (p : t ≠ 0)
  have : t-x ≠ 0 := sub_ne_zero.mpr ht
  field_simp; ring

theorem hint_6_1_1_c (hx : 0 < x) {t : ℝ} (ht : 0 < t) (u : t ≠ x) :
    (√t-√x)/(t-x) = 1/(√t+√x) := by
  rw [div_eq_div_iff (sub_ne_zero.mpr u) (by positivity)]
  nlinarith [sq_sqrt hx.le,sq_sqrt ht.le]

theorem exercise_6_1_1_c (h : 0 < x) : HasDerivAt (fun t => √t) (1/(2*√x)) x := by
  apply byQuotient (q := fun t => 1/(√t+√x)) (by fun_prop (disch := positivity)) (by ring)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with t ht p
  exact (hint_6_1_1_c h p ht).symm

theorem exercise_6_1_1_d (h : 0 < x) :
    HasDerivAt (fun t => 1/√t) (-1/(2*x*√x)) x := by
  apply byQuotient (q := fun t => -1/(√t*√x*(√t+√x))) (by fun_prop (disch := positivity))
    (by rw [← sq,sq_sqrt h.le]; ring)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with t ht p
  calc
    _ = -((√t-√x)/(t-x))/(√t*√x) := by rw [hint_6_1_1_c h p ht]; simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
    _ = _ := by have : t-x ≠ 0 := sub_ne_zero.mpr ht; field_simp; ring

theorem exercise_6_1_2 : ¬ DifferentiableAt ℝ (oddRoot 3) 0 :=
  (example_6_1_10_c (by decide : 1 < 3) ⟨1,rfl⟩).2

abbrev exercise_6_1_3_a := @theorem_6_1_3_a
abbrev exercise_6_1_3_b := @theorem_6_1_3_b

def rationalSquare (x : ℝ) := if ∃ q : ℚ, (q:ℝ) = x then x^2 else 0
theorem hint_6_1_4 (x : ℝ) : |rationalSquare x/x| ≤ |x| := by
  unfold rationalSquare
  split
  · by_cases h : x = 0
    · simp [h]
    rw [sq,mul_div_cancel_right₀ _ h]
  simp

theorem exercise_6_1_4 : HasDerivAt rationalSquare 0 0 :=
  flatBound (by simp [rationalSquare]) hint_6_1_4

theorem exercise_6_1_5_a (x : ℝ) :
    HasDerivAt (fun t => t/(1+t^2)) ((1-x^2)/(1+x^2)^2) x := by
  convert (hasDerivAt_id' x).div ((p170_l55 x).const_add 1) (by positivity) using 1 <;> first | rfl | ring

theorem exercise_6_1_5_b (x : ℝ) :
    HasDerivAt (fun t => √(5-2*t+t^2)) ((x-1)/√(5-2*x+x^2)) x := by
  have h : 0 < 5-2*x+x^2 := by nlinarith [sq_nonneg (x-1)]
  convert ((((hasDerivAt_id' x).const_mul 2).const_sub 5).add (p170_l55 x)).sqrt h.ne' using 1
  all_goals first | rfl | (simp only [Pi.add_apply, Pi.sub_apply]; field_simp; ring)

theorem exercise_6_1_5_c (m k : ℕ) (x : ℝ) : HasDerivAt (fun t => sin (t^k)^m)
    ((m:ℝ)*k*x^(k-1)*cos (x^k)*sin (x^k)^(m-1)) x := by
  convert ((hasDerivAt_pow k x).sin.pow m) using 1 <;> first | rfl | ring

theorem exercise_6_1_5_d (p : |x| < √(π/2)) :
    HasDerivAt (fun t => tan (t^2)) (2*x*(1/cos (x^2))^2) x := by
  have h : x^2 ∈ Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [pi_pos,sq_nonneg x],by nlinarith [sq_sqrt (half_pos pi_pos).le,sq_abs x,abs_nonneg x]⟩
  convert (Real.hasDerivAt_tan (cos_pos_of_mem_Ioo h).ne').comp (h := fun t : ℝ => t^2) x (p170_l55 x) using 1 <;> first | rfl | ring

def cutPower (n : ℕ) (x : ℝ) := if x < 0 then 0 else x^n

theorem cutSlope {n : ℕ} (p : 1 < n) (x : ℝ) :
    HasDerivAt (cutPower n) (n*cutPower (n-1) x) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · simp only [cutPower, if_pos h,mul_zero]
    exact (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun t ht => if_pos ht)
  · rw [show cutPower (n-1) 0 = 0 by simp [cutPower,zero_pow (show n-1 ≠ 0 by omega)],mul_zero]
    have l : HasDerivWithinAt (cutPower n) 0 (Iic 0) 0 := by
      refine (hasDerivAt_const _ (0:ℝ)).hasDerivWithinAt.congr_of_mem ?_ (mem_Iic.mpr le_rfl)
      intro t ht
      rcases (show t ≤ 0 from ht).eq_or_lt with rfl|ht
      · simp [cutPower,zero_pow (show n ≠ 0 by omega)]
      exact if_pos ht
    have r : HasDerivWithinAt (cutPower n) 0 (Ici 0) 0 :=
      (flatMonomial p).hasDerivWithinAt.congr_of_mem (fun _ ht => if_neg (not_lt.mpr ht)) (mem_Ici.mpr le_rfl)
    simpa [Iic_union_Ici] using l.union r
  rw [show cutPower (n-1) x = x^(n-1) from if_neg h.not_gt]
  exact (hasDerivAt_pow n x).congr_of_eventuallyEq
    ((lt_mem_nhds h).mono fun t ht => if_neg (not_lt.mpr (le_of_lt ht)))

theorem cutCriterion {n : ℕ} (p : 0 < n) : DifferentiableAt ℝ (cutPower n) 0 ↔ 1 < n := by
  refine ⟨fun H => ?_,fun h => (cutSlope h _).differentiableAt⟩
  by_contra h
  have E : (fun t : ℝ => |t|) = fun t => 2*cutPower n t-t := by
    funext t
    rw [show n = 1 by omega,cutPower,pow_one]
    split
    · next l => rw [abs_of_neg l]; ring
    next l => rw [abs_of_nonneg (le_of_not_gt l)]; ring
  apply not_differentiableAt_abs_zero
  change DifferentiableAt ℝ (fun t : ℝ => |t|) 0
  rw [E]
  exact (H.const_mul 2).sub differentiableAt_id

theorem exercise_6_1_6_i {n : ℕ} (p : 0 < n) :
    (DifferentiableAt ℝ (cutPower n) 0 ∧ ContinuousAt (deriv (cutPower n)) 0) ↔ 2 ≤ n := by
  refine ⟨fun h => (cutCriterion p).mp h.1,fun h => ⟨(cutCriterion p).mpr h,?_⟩⟩
  rw [show deriv (cutPower n) = fun x => n*cutPower (n-1) x from funext fun x => (cutSlope h x).deriv]
  have e : cutPower (n-1) = fun x => (max x 0)^(n-1) := by
    funext x; unfold cutPower
    split
    · rw [max_eq_right (by linarith),zero_pow (show n-1 ≠ 0 by omega)]
    rw [max_eq_left (by linarith)]
  rw [e]; fun_prop

theorem exercise_6_1_6_ii {n : ℕ} (p : 0 < n) :
    (DifferentiableAt ℝ (cutPower n) 0 ∧ DifferentiableAt ℝ (deriv (cutPower n)) 0) ↔ 3 ≤ n := by
  have E (h : 1 < n) : deriv (cutPower n) = fun x => n*cutPower (n-1) x :=
    funext fun x => (cutSlope h x).deriv
  constructor
  · rintro ⟨a,b⟩
    have h := (cutCriterion p).mp a
    rw [E h] at b
    have t : DifferentiableAt ℝ (cutPower (n-1)) 0 := by
      simpa [← mul_assoc,inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0)] using b.const_mul (n:ℝ)⁻¹
    have := (cutCriterion (by omega : 0 < n-1)).mp t
    omega
  intro q
  rw [E (by omega)]
  exact ⟨(cutCriterion p).mpr (by omega),((cutSlope (by omega : 1 < n-1) 0).differentiableAt.const_mul _)⟩

abbrev CubicIncrement := @hint_6_1_1_a
abbrev CubicDefinition := @exercise_6_1_1_a
abbrev ReciprocalDefinition := @exercise_6_1_1_b
abbrev RationalizeRoot := @hint_6_1_1_c
abbrev RootDefinition := @exercise_6_1_1_c
abbrev InverseRootDefinition := @exercise_6_1_1_d
abbrev VerticalCubeRoot := @exercise_6_1_2
abbrev ScalarRuleExercise := @exercise_6_1_3_a
abbrev AdditionRuleExercise := @exercise_6_1_3_b
abbrev RationalSquareBound := @hint_6_1_4
abbrev RationalSquareDerivative := @exercise_6_1_4
abbrev QuadraticDenominator := @exercise_6_1_5_a
abbrev ShiftedQuadraticRoot := @exercise_6_1_5_b
abbrev SineOfPowerDerivative := @exercise_6_1_5_c
abbrev TangentOfSquare := @exercise_6_1_5_d
abbrev CutPowerFirst := @exercise_6_1_6_i
abbrev CutPowerSecond := @exercise_6_1_6_ii

end
end Bartle.RealAnalysis.Chapter06

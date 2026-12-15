import Bridger.RealAnalysisConstructive.Chapter08.Moments
import Bridger.RealAnalysisConstructive.Chapter06.Waves
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Real Set Filter Topology MeasureTheory intervalIntegral Chapter04 Chapter05 Chapter06

lemma evenB {f : ℝ → ℝ} (h : ∀ x, f (-x) = f x) (n : ℕ) : B f n = 0 := by
  unfold B moment
  rw [oddZero _ (by intro x; simp [S,h,mul_neg]),zero_div]
lemma oddA {f : ℝ → ℝ} (h : ∀ x, f (-x) = -f x) (n : ℕ) : A f n = 0 := by
  unfold A moment
  rw [oddZero _ (by intro x; simp [C,h,mul_neg]),zero_div]
lemma twice {f : ℝ → ℝ} (h : ∀ x, f (-x) = f x) (u : Continuous f) :
    (∫ x in -π..π, f x) = 2*∫ x in 0..π, f x := by
  have t := integral_comp_neg (a := 0) (b := π) f
  simp only [h,neg_zero] at t
  rw [← integral_add_adjacent_intervals (u.intervalIntegrable (-π) 0)
    (u.intervalIntegrable 0 π),← t]; ring

theorem p292_l11 {f : ℝ → ℝ} (c : ContinuousOn f D) :
    RiemannValue f (-π) π (∫ x in -π..π, f x) := by
  let p := fun i : ℕ => if i = 0 then -π else π
  refine ⟨1,p,fun _ => area f (-π) π,⟨rfl,rfl,?_⟩,?_,by simp [areaEq orderPi c]⟩
  · intro i j; obtain rfl : i = 0 := by omega
    exact orderPi
  intro i j; obtain rfl : i = 0 := by omega
  exact .inl ⟨contUC c,rfl⟩

lemma combine {f g v : ℝ → ℝ} (x y : ℝ) (a : Continuous f) (b : Continuous g)
    (c : Continuous v) :
    moment (fun t => x*f t + y*g t) v = x*moment f v + y*moment g v := by
  unfold moment
  simp_rw [add_mul,mul_assoc]
  rw [integral_add (intC (by fun_prop)) (intC (by fun_prop)),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem exercise_8_0_3_a (n : ℕ) :
    let f := fun t => 3+2*sin (5*t)-5*cos t
    A f n = (if n = 0 then 6 else if n = 1 then -5 else 0) ∧
    B f n = if n = 5 then 2 else 0 := by
  have h : (fun t => 3+2*sin (5*t)-5*cos t) =
      fun t => 1*(3*C 0 t + 2*S 5 t) + (-5)*C 1 t := by
    funext t; norm_num [C,S]; ring
  dsimp only; rw [h]
  unfold A B
  have outer (v : ℝ → ℝ) (cv : Continuous v) := combine 1 (-5) (f := fun t => 3*C 0 t+2*S 5 t) (g := C 1) (by unfold C S; fun_prop) (by unfold C; fun_prop) cv
  have inner (v : ℝ → ℝ) (cv : Continuous v) := combine 3 2 (f := C 0) (g := S 5) (by unfold C; fun_prop) (by unfold S; fun_prop) cv
  rw [outer _ (by unfold C; fun_prop),outer _ (by unfold S; fun_prop),inner _ (by unfold C; fun_prop),inner _ (by unfold S; fun_prop)]
  simp only [lemma_8_0_1_cos_corrected,lemma_8_0_1_sin_corrected,lemma_8_0_1_mixed,mixed]
  split_ifs <;> first | omega | (constructor <;> field_simp <;> ring)

theorem exercise_8_0_3_b_hint {x : ℝ} (h : x ∈ D) : cos (x/2) = √((1+cos x)/2) := by
  rw [show (1+cos x)/2 = cos (x/2)^2 by
    linarith [show cos x = 2*cos (x/2)^2-1 by simpa only [show 2*(x/2)=x by ring] using cos_two_mul (x/2)]]
  exact (sqrt_sq (cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [h.1]) (by linarith [h.2]))).symm

theorem exercise_8_0_3_b (n : ℕ) :
    A (fun x => cos (x/2)) n = 4*(-1:ℝ)^n/(π*(1-4*(n:ℝ)^2)) ∧
    B (fun x => cos (x/2)) n = 0 := by
  refine ⟨?_,evenB (by intro x; simp [neg_div]) n⟩
  have p : (1/2:ℝ)+n ≠ 0 := by positivity
  have q : (1/2:ℝ)-n ≠ 0 := by
    rcases n with _|k
    · norm_num
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have r : 1-4*(n:ℝ)^2 ≠ 0 := by
    rw [show 1-4*(n:ℝ)^2 = 4*(1/2+n)*(1/2-n) by ring]; exact mul_ne_zero (mul_ne_zero (by norm_num) p) q
  unfold A moment C
  rw [show (fun x => cos (x/2)*cos (n*x)) = fun x => cos ((1/2)*x)*cos (n*x) by funext x; rw [one_div,mul_comm (2:ℝ)⁻¹,← div_eq_mul_inv]]
  simp_rw [p291_l09,← add_mul,← sub_mul]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (intC (by fun_prop)) (intC (by fun_prop)),
    cosMoment p,cosMoment q,add_mul,sub_mul,sin_add,sin_sub]
  rw [show (1/2:ℝ)*π = π/2 by ring]
  simp only [sin_pi_div_two,cos_pi_div_two,sin_nat_mul_pi,cos_nat_mul_pi,zero_mul,add_zero,sub_zero,one_mul]
  have q' : (1:ℝ)-n*2 ≠ 0 := by intro t; apply q; linarith
  have r' : (1:ℝ)-(n:ℝ)^2*4 ≠ 0 := by rwa [mul_comm]
  field_simp [p,q,r]; ring_nf <;> field_simp [q',r'] <;> ring
  linear_combination (2+8*(n:ℝ)+8*(n:ℝ)^2)*mul_inv_cancel₀ q'

theorem exercise_8_0_3_c (n : ℕ) :
    A (fun x => sin x ^ 2) n = (if n = 0 then 1 else if n = 2 then -1/2 else 0) ∧
    B (fun x => sin x ^ 2) n = 0 := by
  refine ⟨?_,evenB (by intro x; simp) _⟩
  have e : (fun x => sin x ^ 2) = fun t => (1/2)*C 0 t + (-1/2)*C 2 t := by
    funext x; norm_num [C,cos_two_mul']; nlinarith [sin_sq_add_cos_sq x]
  unfold A; rw [e,combine _ _ (by unfold C; fun_prop) (by unfold C; fun_prop)
    (by unfold C; fun_prop),lemma_8_0_1_cos_corrected,lemma_8_0_1_cos_corrected]
  split_ifs <;> first | omega | field_simp; ring

lemma ds (w x : ℝ) : HasDerivAt (fun y => sin (w*y)) (cos (w*x)*w) x := by
  simpa using ((hasDerivAt_id' x).const_mul w).sin
lemma dc (w x : ℝ) : HasDerivAt (fun y => cos (w*y)) (-sin (w*x)*w) x := by
  simpa using ((hasDerivAt_id' x).const_mul w).cos

lemma linearSin (a b m d : ℝ) {n : ℕ} (h : n ≠ 0) :
    (∫ t in a..b, (m*t+d)*S n t) =
      (m*S n b/n^2-(m*b+d)*C n b/n) - (m*S n a/n^2-(m*a+d)*C n a/n) := by
  refine integral_eq_sub_of_hasDerivAt (f := fun x => m*S n x/n^2-(m*x+d)*C n x/n)
    (fun x _ => ?_) ((show Continuous (fun t => (m*t+d)*S n t) by unfold S; fun_prop).intervalIntegrable _ _)
  unfold S C
  apply ((((ds n x).const_mul m).div_const ((n:ℝ)^2)).sub
    (((((hasDerivAt_id' x).const_mul m).add_const d).mul (dc n x)).div_const (n:ℝ))).congr_deriv
  have : (n:ℝ) ≠ 0 := by exact_mod_cast h
  field_simp; ring

theorem exercise_8_0_3_d (n : ℕ) :
    A id n = 0 ∧ B id n = -2*(-1:ℝ)^n/n := by
  refine ⟨oddA (f := id) (fun _ => rfl) n,?_⟩
  by_cases e : n = 0
  · simp [e,B,moment,S]
  have t := linearSin (-π) π 1 0 e
  simp [C,S,mul_neg,cos_nat_mul_pi,sin_nat_mul_pi] at t
  unfold B moment; simp only [id_eq,S,t]
  field_simp; ring

theorem exercise_8_0_3_e (n : ℕ) :
    A abs n = (if n = 0 then π else 2*((-1:ℝ)^n-1)/(π*n^2)) ∧ B abs n = 0 := by
  refine ⟨?_,evenB abs_neg n⟩
  unfold A moment
  rw [twice (by intro x; simp [C,mul_neg]) (by unfold C; fun_prop),
    integral_congr (g := fun x => x*C n x) (by
      rw [uIcc_of_le pi_pos.le]; intro x i; simp [abs_of_nonneg i.1])]
  split_ifs with h
  · subst n; simp [C,integral_id]; field_simp <;> ring
  have t : (∫ x in 0..π, x*C n x) =
      (π*S n π/n+C n π/n^2)-(0*S n 0/n+C n 0/n^2) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun x => x*S n x/n+C n x/n^2)
      (fun x _ => ?_) ((show Continuous (fun x => x*C n x) by unfold C; fun_prop).intervalIntegrable ..)
    unfold S C
    apply ((((hasDerivAt_id' x).mul (ds n x)).div_const (n:ℝ)).add
      ((dc n x).div_const ((n:ℝ)^2))).congr_deriv
    field_simp; ring
  rw [t]; simp [C,S,cos_nat_mul_pi,sin_nat_mul_pi]; field_simp <;> ring

theorem exercise_8_0_3_f (n : ℕ) :
    A (fun x => π-|x|) n = (if n = 0 then π else 2*(1-(-1:ℝ)^n)/(π*n^2)) ∧
    B (fun x => π-|x|) n = 0 := by
  refine ⟨?_,evenB (by intro x; simp) n⟩
  have t : A (fun x => π-|x|) n = moment (C 0) (C n)-A abs n := by
    unfold A moment
    simp_rw [sub_mul]
    rw [integral_sub (intC (by unfold C; fun_prop)) (intC (by unfold C; fun_prop)),
      intervalIntegral.integral_const_mul]
    simp [C]; field_simp <;> ring
  rw [t,(exercise_8_0_3_e n).1,lemma_8_0_1_cos_corrected]
  split_ifs <;> first | omega | ring

def p292_l23 (f : ℝ → ℝ) (t : D) := (t.val,f t.val,definition_8_0_2 f 5 t.val)

theorem exercise_8_0_4_hint (n : ℕ) :
    A (fun x => x^2) n = (if n = 0 then 2*π^2/3 else 4*(-1:ℝ)^n/n^2) ∧
    B (fun x => x^2) n = 0 := by
  refine ⟨?_,evenB (by intro x; simp) n⟩
  unfold A moment
  split_ifs with h
  · subst n; simp [C,integral_pow]; field_simp; ring
  let F := fun x : ℝ => x^2*S n x/n+2*x*C n x/n^2-2*S n x/n^3
  have t : (∫ x in -π..π, x^2*C n x) = F π-F (-π) := by
    refine integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => ?_) (intC (by unfold C; fun_prop))
    unfold F S C
    apply ((((((hasDerivAt_id' x).pow 2).mul (ds n x)).div_const (n:ℝ)).add
      ((((hasDerivAt_id' x).const_mul 2).mul (dc n x)).div_const ((n:ℝ)^2))).sub
        (((ds n x).const_mul 2).div_const ((n:ℝ)^3))).congr_deriv
    simp only [Pi.pow_apply]; field_simp; ring
  rw [t]; simp [F,C,S,mul_neg,sin_nat_mul_pi,cos_nat_mul_pi]; field_simp; ring

theorem exercise_8_0_4 {x : ℝ} (h : x ∈ D) :
    HasSum (fun n : ℕ => 4*(-1:ℝ)^n/n^2*cos (n*x)) (x^2-π^2/3) := by
  let y := (x+π)/(2*π)
  have i : y ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith [h.1]) (by positivity),
    (div_le_iff₀ (by positivity : 0 < 2*π)).mpr (by linarith [h.2])⟩
  have H := (hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero i).mul_left 4
  have K := H.congr_fun (g := fun n : ℕ => 4*(-1:ℝ)^n/n^2*cos (n*x)) (by
    intro n; try dsimp only
    rw [show 2*π*n*y = n*x+n*π by unfold y; field_simp <;> ring,cos_add,cos_nat_mul_pi,sin_nat_mul_pi]
    norm_num; ring)
  change HasSum _ (4*((-1:ℝ)^(1+1)*(2*π)^(2*1)/2/((2*1).factorial:ℝ)*bernoulliFun (2*1) y)) at K
  convert K using 1
  norm_num [bernoulliFun_two,y,Nat.factorial]; field_simp; ring

theorem p292_l25 (x : ℝ) : Summable (fun n : ℕ => |4*(-1:ℝ)^n/n^2*cos (n*x)|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _ ) _
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 4)
  intro n
  simp only [abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),abs_of_pos (by norm_num : (0:ℝ) < 4)]
  calc
    _ ≤ (4:ℝ)*1/n^2*1 := by exact mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)
    _ = _ := by ring

abbrev p292_l33 := @exercise_6_3_8

open scoped FourierTransform
lemma castIntegral {f : ℝ → ℝ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => (f x:ℂ)) volume a b := ⟨h.1.ofReal,h.2.ofReal⟩

theorem exercise_8_0_5_corrected {a b : ℝ} (o : a ≤ b) (f : ℝ → ℂ)
    (_h : IntervalIntegrable f volume a b) :
    Tendsto (fun w : ℝ => ∫ t in a..b, Complex.exp (↑(-(w*t))*Complex.I)*f t) atTop (𝓝 0) := by
  have r : Tendsto (fun w : ℝ => w/(2*π)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const (by positivity : 0 < 2*π)).mono_right atTop_le_cocompact
  apply ((Real.zero_at_infty_fourier ((Ioc a b).indicator f)).comp r).congr'
  filter_upwards with w
  rw [Function.comp_apply,Real.fourier_real_eq_integral_exp_smul,integral_of_le o,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  apply MeasureTheory.integral_congr_ae; filter_upwards with t
  rw [show -2*π*t*(w/(2*π)) = -(w*t) by field_simp <;> ring]
  by_cases h : t ∈ Ioc a b <;> simp [h]

theorem exercise_8_0_5 {f : ℝ → ℝ} (h : IntervalIntegrable f volume (-π) π) :
    Tendsto (A f) atTop (𝓝 0) ∧ Tendsto (B f) atTop (𝓝 0) := by
  have t := (exercise_8_0_5_corrected orderPi (fun x => (f x : ℂ)) (castIntegral h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have I (n : ℕ) : IntegrableOn
      (fun x => Complex.exp (↑(-((n:ℝ)*x))*Complex.I)*(f x : ℂ)) (Ioc (-π) π) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le orderPi]
    exact (castIntegral h).continuousOn_mul (by fun_prop)
  constructor
  · have v := ((Complex.continuous_re.tendsto _).comp t).div_const π
    simp only [Complex.zero_re,zero_div] at v
    apply v.congr'
    filter_upwards with n
    simp only [Function.comp_apply,A,moment,integral_of_le orderPi,← integral_re (I n)]
    rw [show Complex.re = (RCLike.re : ℂ → ℝ) by rfl,← integral_re (I n)]
    simp [C,Complex.exp_re,mul_comm]
  · have v := (((Complex.continuous_im.tendsto _).comp t).neg.div_const π)
    simp only [Complex.zero_im,neg_zero,zero_div] at v
    apply v.congr'
    filter_upwards with n
    simp only [Function.comp_apply,B,moment,integral_of_le orderPi,← integral_im (I n)]
    rw [show Complex.im = (RCLike.im : ℂ → ℝ) by rfl,← integral_im (I n)]
    simp [S,Complex.exp_im,mul_comm,MeasureTheory.integral_neg]

abbrev RegularSamples := @p292_l11
abbrev ThreeHarmonics := @exercise_8_0_3_a
abbrev HalfAngleHint := @exercise_8_0_3_b_hint
abbrev HalfAngleCosines := @exercise_8_0_3_b
abbrev SineSquareModes := @exercise_8_0_3_c
abbrev IdentitySines := @exercise_8_0_3_d
abbrev AbsoluteCosines := @exercise_8_0_3_e
abbrev TentCosines := @exercise_8_0_3_f
abbrev FiveModeOverlay := @p292_l23
abbrev SquareGuess := @exercise_8_0_4_hint
abbrev SquareSeries := @exercise_8_0_4
abbrev AbsoluteSquareEverywhere := @p292_l25
abbrev SineDecayMesh := @p292_l33
abbrev IntegrableOscillations := @exercise_8_0_5_corrected
abbrev FourierCoefficientsVanish := @exercise_8_0_5

end
end Bridger.RealAnalysisConstructive.Chapter08

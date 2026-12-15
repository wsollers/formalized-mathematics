import Mathlib.Analysis.Real.Pi.Bounds
import Zorich.MathematicalAnalysis1.Chapter03.Expansions
import Zorich.MathematicalAnalysis1.Chapter03.Tests
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set Real Asymptotics

lemma additiveLine {u : ℝ → ℝ} (s : ∀ x y, u (x+y) = u x+u y) (c : Continuous u) (x : ℝ) :
    u x = x*u 1 := by
  let g : ℝ →+ ℝ := {
    toFun := u
    map_zero' := by linarith [show u 0 = u 0+u 0 by simpa using s 0 0]
    map_add' := s }
  simpa [g,smul_eq_mul] using map_real_smul g c x 1

-- 167:5-11 exercise UniqueExponential | The equation forces strict positivity; logarithms then give a continuous additive map.
theorem exercise_3_2_1_a {a : ℝ} (p : 0 < a) (_k : a ≠ 1) :
    ∃! u : ℝ → ℝ, u 1 = a ∧ (∀ x y, u x*u y = u (x+y)) ∧
      ∀ x, Tendsto u (𝓝[≠] x) (𝓝 (u x)) := by
  refine ⟨fun x => a^x,⟨rpow_one _,example_3_2_10_a11 p,example_3_2_10_a12 p⟩,?_⟩
  rintro u ⟨e,s,c⟩
  have q (x : ℝ) : u x ≠ 0 := by
    intro z
    have t := s x (1-x)
    rw [show x+(1-x)=1 by ring,e,z,zero_mul] at t
    exact p.ne t
  have h (x : ℝ) : 0 < u x := by
    rw [show x = x/2+x/2 by ring,← s,← sq]
    exact sq_pos_of_ne_zero (q _)
  have t : Continuous u := continuous_iff_continuousAt.mpr fun x =>
    continuousAt_iff_punctured_nhds.mpr (c x)
  funext x
  have w := additiveLine (u := fun y => log (u y))
    (fun r v => by rw [← s,Real.log_mul (q r) (q v)]) (t.log q) x
  rw [e,mul_comm] at w
  rw [Real.rpow_def_of_pos p,← w,exp_log (h x)]

abbrev Positive := {x : ℝ // 0 < x}
def positiveProduct (x y : Positive) : Positive := ⟨(x:ℝ)*(y:ℝ),mul_pos x.2 y.2⟩
def positiveExp (x : ℝ) : Positive := ⟨exp x,exp_pos _⟩

-- 167:12-20 exercise UniqueLogarithm | Work on the actual positive subtype so arbitrary off-domain values do not spoil uniqueness.
theorem exercise_3_2_1_b {a : ℝ} (p : 0 < a) (k : a ≠ 1) :
    ∃! u : Positive → ℝ, u ⟨a,p⟩ = 1 ∧ (∀ x y, u x+u y = u (positiveProduct x y)) ∧
      ∀ x, Tendsto u (𝓝[≠] x) (𝓝 (u x)) := by
  refine ⟨fun x => logb a x,⟨(example_3_2_10_b12 p k p p).1,
    fun x y => (logb_mul x.2.ne' y.2.ne').symm,?_⟩,?_⟩
  · intro x
    exact ((continuousAt_logb x.2.ne').tendsto.comp continuous_subtype_val.continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  rintro u ⟨e,s,c⟩
  have t : Continuous u := continuous_iff_continuousAt.mpr fun x =>
    continuousAt_iff_punctured_nhds.mpr (c x)
  have h (x : Positive) : u x = log (x:ℝ)*u (positiveExp 1) := by
    have r := additiveLine (u := u ∘ positiveExp)
      (fun x y => by simp only [Function.comp_apply,s]; congr 1; exact Subtype.ext (exp_add _ _))
      (t.comp (continuous_exp.subtype_mk exp_pos)) (log x)
    rw [Function.comp_apply,show positiveExp (log x) = x from Subtype.ext (exp_log x.2)] at r
    exact r
  have r : log a*u (positiveExp 1) = 1 := (h ⟨a,p⟩).symm.trans e
  funext x
  rw [h,logb,eq_div_iff (log_ne_zero_of_pos_of_ne_one p k),mul_assoc,mul_comm _ (log a),r,mul_one]

-- 167:21-25 exercise AdditivePositiveIsomorphism | Explicit inverse pairs and compatibility with the group laws.
theorem exercise_3_2_2_a : Function.Bijective positiveExp ∧
    ∀ x y, positiveExp (x+y) = positiveProduct (positiveExp x) (positiveExp y) :=
  ⟨⟨fun _ _ h => Real.exp_injective (congrArg Subtype.val h),
    fun y => ⟨log y,Subtype.ext (exp_log y.2)⟩⟩,fun _ _ => Subtype.ext (exp_add _ _)⟩

-- 167:26-26 exercise NonzeroGroupObstruction | Every image is a square, so minus one has no preimage.
theorem exercise_3_2_2_b : ¬∃ u : ℝ → {x : ℝ // x ≠ 0}, Function.Bijective u ∧
    ∀ x y, (u (x+y) : ℝ) = (u x : ℝ) * (u y : ℝ) := by
  rintro ⟨u,b,s⟩
  obtain ⟨x,k⟩ := b.surjective ⟨-1,by norm_num⟩
  have h := s (x/2) (x/2)
  rw [show x/2+x/2 = x by ring,k] at h
  change -1 = (u (x/2) : ℝ)*(u (x/2) : ℝ) at h
  nlinarith [sq_nonneg (u (x/2) : ℝ)]

-- 167:28-28 exercise SelfPower | The logarithm is x times log x.
theorem exercise_3_2_3_a : Tendsto (fun x : ℝ => x^x) (𝓝[>] 0) (𝓝 1) := by
  have t := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos).rexp
  rw [exp_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with x h
  rw [Real.rpow_one,Real.rpow_def_of_pos h]

-- 167:29-29 exercise ReciprocalSelfPower | The real-variable root limit.
theorem exercise_3_2_3_b : Tendsto (fun x : ℝ => x^(1/x)) atTop (𝓝 1) := tendsto_rpow_div

-- 167:30-33 exercise LogBaseSlope | Change base after the natural logarithm slope.
theorem exercise_3_2_3_c {a : ℝ} (_p : 0 < a) (_k : a ≠ 1) :
    Tendsto (fun x => logb a (1+x)/x) puncture (𝓝 (1/log a)) :=
  (example_3_2_38.2.div_const (log a)).congr fun x => by unfold logb; ring

-- 167:34-36 exercise ExponentialSlope | The logarithm of the base is the derivative at zero.
theorem exercise_3_2_3_d {a : ℝ} (p : 0 < a) :
    Tendsto (fun x : ℝ => (a^x-1)/x) puncture (𝓝 (log a)) := by
  have h := ((hasDerivAt_id' (0:ℝ)).const_mul (log a)).exp
  simpa [Real.rpow_def_of_pos p] using derivativeRatio h

-- 167:37-42 exercise EulerConstant | The constant is Euler–Mascheroni; the remaining error tends to zero.
theorem exercise_3_2_4 :
    (fun n : ℕ => (harmonic n : ℝ)-log n-eulerMascheroniConstant) =o[atTop] (1 : ℕ → ℝ) := by
  apply p158_l44.mpr
  simpa using Real.tendsto_harmonic_sub_log.sub_const eulerMascheroniConstant

-- 167:43-59 claim LogHarmonicHint | The one-step logarithmic increment differs from the reciprocal by a summable order.
theorem p167_l43 :
    (fun n : ℕ => log ((rank n+1)/rank n)-1/rank n) =O[atTop] (fun n => 1/(rank n)^2) := by
  have h := (p165_l84 1).comp_tendsto example_3_1_1.1
  have e (n) : (rank n+1)/rank n = 1+1/rank n := by
    rw [add_div,div_self (rank_pos n).ne']
  simpa [Function.comp_def,e,div_pow] using h

-- 167:61-66 exercise LimitComparison | For positive terms the ordered and unconditional tests agree.
theorem exercise_3_2_5_a {a b : ℕ → ℝ} (p : ∀ n, 0 < a n) (q : ∀ n, 0 < b n)
    (e : a ~[atTop] b) : conv a ↔ conv b := by
  rw [positiveBridge fun n => (p n).le,positiveBridge fun n => (q n).le]
  exact e.summable_iff_nat

-- 167:67-70 claim SinePowerSeries | For positive exponents compare with the corresponding reciprocal power.
theorem exercise_3_2_5_b_positive {p : ℝ} (k : 0 < p) :
    conv (fun n => sin (1/(rank n)^p)) ↔ 1 < p := by
  have t : Tendsto (fun n => 1/(rank n)^p) atTop puncture :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [one_div, Pi.inv_def, Function.comp_def] using ((tendsto_rpow_atTop k).comp rankTop).inv_tendsto_atTop,
        .of_forall fun n => (one_div_pos.mpr (rpow_pos_of_pos (rank_pos n) p)).ne'⟩
  have q (n) := one_div_pos.mpr (rpow_pos_of_pos (rank_pos n) p)
  have u (n) : 0 < sin (1/rank n^p) := by
    apply sin_pos_of_pos_of_lt_pi (q n)
    have h : 1 ≤ rank n := by simp [rank]
    exact (one_div_le_one_div_of_le one_pos (one_le_rpow h k.le)).trans_lt (by linarith [pi_gt_three])
  exact (exercise_3_2_5_a u q (isEquivalent_of_tendsto_one
    (example_3_2_9_d.comp t))).trans (corollary_3_1_p p)

-- 167:67-70 claim SinePowerBoundary | At zero exponent the constant term is nonzero.
theorem exercise_3_2_5_b_zero : ¬conv (fun _ => sin 1) := by
  intro h
  exact (sin_pos_of_pos_of_lt_pi one_pos (by linarith [pi_gt_three])).ne'
    (tendsto_nhds_unique tendsto_const_nhds (corollary_3_1_7 h))

abbrev UniqueExponential := @exercise_3_2_1_a
abbrev UniqueLogarithm := @exercise_3_2_1_b
abbrev AdditivePositiveIsomorphism := @exercise_3_2_2_a
abbrev NonzeroGroupObstruction := @exercise_3_2_2_b
abbrev SelfPower := @exercise_3_2_3_a
abbrev ReciprocalSelfPower := @exercise_3_2_3_b
abbrev LogBaseSlope := @exercise_3_2_3_c
abbrev ExponentialSlope := @exercise_3_2_3_d
abbrev EulerConstant := @exercise_3_2_4
abbrev LogHarmonicHint := @p167_l43
abbrev LimitComparison := @exercise_3_2_5_a
abbrev SinePowerSeries := @exercise_3_2_5_b_positive
abbrev SinePowerBoundary := @exercise_3_2_5_b_zero

end
end Zorich.MathematicalAnalysis1.Chapter03

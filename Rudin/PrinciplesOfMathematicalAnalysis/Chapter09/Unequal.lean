import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Cubic
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

local notation "B" => ℝ × ℝ

def exercise_9_27_map (p : B) := p.1*p.2*(p.1^2-p.2^2)/(p.1^2+p.2^2)
noncomputable abbrev AsymmetricQuartic := @exercise_9_27_map
local notation "F" => exercise_9_27_map

def exercise_9_27_first (p : B) :=
  p.2 + 2*p.2^3*(p.1^2-p.2^2)/(p.1^2+p.2^2)^2
noncomputable abbrev QuarticFirstPartial := @exercise_9_27_first
local notation "A" => exercise_9_27_first

theorem exercise_9_27_dx (x y : ℝ) : HasDerivAt (fun t => F (t,y)) (A (x,y)) x := by
  by_cases h : y = 0
  · simp [h, exercise_9_27_map,exercise_9_27_first]
    exact hasDerivAt_const x 0
  have k : x^2+y^2 ≠ 0 := by positivity
  have d := hasDerivAt_id' x
  have D := ((d.mul_const y).mul ((d.pow 2).sub_const (y^2))).div
    ((d.pow 2).add_const (y^2)) k
  convert! D using 1
  simp [exercise_9_27_first]
  field_simp
  <;> ring
noncomputable abbrev QuarticFirstDerivative := @exercise_9_27_dx

theorem exercise_9_27_dy (x y : ℝ) : HasDerivAt (fun t => F (x,t)) (-A (y,x)) y := by
  rw [show (fun t => F (x,t)) = fun t => -F (t,x) by
    funext t
    simp only [exercise_9_27_map]
    rw [add_comm (x^2),← neg_div,show x*t*(x^2-t^2) = -(t*x*(t^2-x^2)) by ring]]
  exact (exercise_9_27_dx y x).neg
noncomputable abbrev QuarticSecondDerivative := @exercise_9_27_dy

theorem exercise_9_27_continuous : Continuous F ∧ Continuous A ∧
    Continuous (fun p : B => -A p.swap) := by
  have U : Continuous F ∧ Continuous A := by
    suffices G : ∀ p, ContinuousAt F p ∧ ContinuousAt A p from
      ⟨continuous_iff_continuousAt.mpr fun p => (G p).1,
        continuous_iff_continuousAt.mpr fun p => (G p).2⟩
    intro p
    by_cases hp : p = 0
    · subst p
      have H (x y : ℝ) : |x^2-y^2| ≤ x^2+y^2 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
      constructor
      · rw [ContinuousAt, show F 0 = 0 by simp [exercise_9_27_map]]
        apply squeeze_zero_norm _ (show Tendsto (fun p : B => |p.1*p.2|) (𝓝 0) (𝓝 0) by
          simpa using! ((continuous_fst.mul continuous_snd).abs.tendsto (0:B)))
        intro p
        by_cases h : p = 0
        · simp [h,exercise_9_27_map]
        have k := helper_radius_positive h
        rw [Real.norm_eq_abs,exercise_9_27_map,abs_div,abs_mul,abs_of_pos k,div_le_iff₀ k]
        exact mul_le_mul_of_nonneg_left (H _ _) (abs_nonneg _)
      rw [ContinuousAt,show A 0 = 0 by simp [exercise_9_27_first]]
      apply squeeze_zero_norm _ (show Tendsto (fun p : B => 3*|p.2|) (𝓝 0) (𝓝 0) by
        simpa using! ((continuous_snd.abs.const_mul (3:ℝ)).tendsto (0:B)))
      intro p
      by_cases h : p = 0
      · simp [h,exercise_9_27_first]
      have k := helper_radius_positive h
      rw [Real.norm_eq_abs,exercise_9_27_first]
      apply (abs_add_le _ _).trans
      rw [show 3*|p.2| = |p.2| + 2*|p.2| by ring,add_le_add_iff_left,
        abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos (pow_pos k 2),abs_of_pos (by norm_num : (0:ℝ)<2),
        div_le_iff₀ (pow_pos k 2),pow_succ,sq_abs]
      have b := mul_le_mul (show p.2^2 ≤ p.1^2+p.2^2 by nlinarith) (H p.1 p.2)
        (abs_nonneg _) k.le
      nlinarith [mul_le_mul_of_nonneg_left b (abs_nonneg p.2)]
    have k := (helper_radius_positive hp).ne'
    constructor
    · unfold exercise_9_27_map; fun_prop
    unfold exercise_9_27_first
    fun_prop (disch := exact pow_ne_zero _ k)
  exact ⟨U.1,U.2,(U.2.comp continuous_swap).neg⟩
noncomputable abbrev QuarticContinuity := @exercise_9_27_continuous

def exercise_9_27_mixed (p : B) : ℝ :=
  if p = 0 then -1 else
    1+(6*p.2^2*(p.1^2-p.2^2)-4*p.2^4)/(p.1^2+p.2^2)^2 -
      8*p.2^4*(p.1^2-p.2^2)/(p.1^2+p.2^2)^3
noncomputable abbrev QuarticMixedPartial := @exercise_9_27_mixed
local notation "M" => exercise_9_27_mixed

theorem exercise_9_27_mixed_deriv (x y : ℝ) :
    HasDerivAt (fun t => A (x,t)) (M (x,y)) y := by
  by_cases h : (x,y) = (0:B)
  · obtain ⟨rfl,rfl⟩ : x = 0 ∧ y = 0 := Prod.mk.inj h
    have E : (fun t => A (0,t)) = fun t : ℝ => -t := by
      funext t
      by_cases ht : t = 0
      · simp [ht,exercise_9_27_first]
      simp [exercise_9_27_first]
      field_simp
      <;> ring
    rw [E,exercise_9_27_mixed, if_pos (show ((0,0):B) = 0 from rfl)]
    exact (hasDerivAt_id' _).neg
  have k : x^2+y^2 ≠ 0 := (helper_radius_positive h).ne'
  have d := hasDerivAt_id' y
  have D := d.add ((((d.pow 3).const_mul 2).mul ((d.pow 2).const_sub (x^2))).div
    (((d.pow 2).const_add (x^2)).pow 2) (pow_ne_zero _ k))
  rw [exercise_9_27_mixed,if_neg h]
  convert! D using 1
  norm_num
  field_simp
  <;> ring
noncomputable abbrev MixedDerivativeExists := @exercise_9_27_mixed_deriv

theorem exercise_9_27 (x y : ℝ) :
    HasDerivAt (fun u => deriv (fun v => F (u,v)) y) (-M (y,x)) x ∧
    HasDerivAt (fun v => deriv (fun u => F (u,v)) x) (M (x,y)) y ∧
    -M (0,0) = 1 ∧ M (0,0) = -1 := by
  simp only [fun u => (exercise_9_27_dy u y).deriv, fun v => (exercise_9_27_dx x v).deriv]
  exact ⟨(exercise_9_27_mixed_deriv y x).neg, exercise_9_27_mixed_deriv x y,
    by rw [exercise_9_27_mixed, if_pos (show ((0,0):B) = 0 from rfl),neg_neg],by rw [exercise_9_27_mixed,if_pos (show ((0,0):B) = 0 from rfl)]⟩
noncomputable abbrev UnequalMixedPartials := @exercise_9_27

theorem exercise_9_27_regular (p : B) :
    (ContinuousAt M p ↔ p ≠ 0) ∧ (ContinuousAt (fun z : B => -M z.swap) p ↔ p ≠ 0) := by
  have C (q : B) (h : q ≠ 0) : ContinuousAt M q := by
    have k := (helper_radius_positive h).ne'
    let R := fun z : B => 1+(6*z.2^2*(z.1^2-z.2^2)-4*z.2^4)/(z.1^2+z.2^2)^2 -
      8*z.2^4*(z.1^2-z.2^2)/(z.1^2+z.2^2)^3
    have L : ContinuousAt R q := by unfold R; fun_prop (disch := exact pow_ne_zero _ k)
    apply L.congr
    filter_upwards [eventually_ne_nhds h] with z hz
    exact (if_neg hz).symm
  have N : ¬ContinuousAt M 0 := by
    intro H
    have L : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝[≠] 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).continuousAt.mono_left nhdsWithin_le_nhds
    have T : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[≠] 0) (𝓝 (M 0)) := by
      apply (H.tendsto.comp L).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      change t ≠ 0 at ht
      change M (t,0) = 1
      simp [exercise_9_27_mixed,ht,Prod.ext_iff]
    have e := tendsto_nhds_unique T tendsto_const_nhds
    norm_num [exercise_9_27_mixed] at e
  by_cases hp : p = 0
  · subst p
    refine ⟨iff_of_false N (by simp),iff_of_false ?_ (by simp)⟩
    intro H
    apply N
    simpa [Function.comp_def] using! (H.neg.comp (f := @Prod.swap ℝ ℝ)
      (continuous_swap.continuousAt (x := (0:B))))
  have h : p.swap ≠ 0 := fun e => hp (by simpa using! congrArg Prod.swap e)
  exact ⟨iff_of_true (C _ hp) hp, iff_of_true ((C _ h).comp continuous_swap.continuousAt).neg hp⟩
noncomputable abbrev MixedDiscontinuity := @exercise_9_27_regular

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09

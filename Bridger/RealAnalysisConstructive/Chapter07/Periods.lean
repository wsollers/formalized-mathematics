import Bridger.RealAnalysisConstructive.Chapter07.Quarter
import Bridger.RealAnalysisConstructive.Chapter06.IntegralTools
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Filter Set Topology Real Chapter04 Chapter05 Chapter06
variable {x y P a b : ℝ} {f : ℝ → ℝ} {S : Set ℝ}

abbrev proposition_7_5_11_1 := @Real.sin_eq_zero_iff
theorem proposition_7_5_11_2 (x : ℝ) : cos x = 0 ↔ ∃ n : ℤ, x = π/2+n*π :=
  (remark_6_2_12 x).2

def definition_7_5_12 (f : ℝ → ℝ) (S : Set ℝ) (P : ℝ) :=
  ∀ x ∈ S, x+P ∈ S → f (x+P) = f x
abbrev PeriodOn := definition_7_5_12
def p282_l46 (f : ℝ → ℝ) (S : Set ℝ) (P : ℝ) :=
  IsLeast {p | 0 < p ∧ PeriodOn f S p} P
abbrev LeastPeriod := p282_l46

theorem p282_l44 (f : ℝ → ℝ) (S : Set ℝ) (c : ℝ) :
    PeriodOn f S 0 ∧ (∀ P, PeriodOn (fun _ => c) S P) ∧ ¬∃ P, LeastPeriod (fun _ => c) S P := by
  refine ⟨fun x _ _ => by simp,fun _ _ _ _ => rfl,?_⟩
  rintro ⟨P,k⟩
  exact (half_lt_self k.1.1).not_ge (k.2 ⟨half_pos k.1.1,fun _ _ _ => rfl⟩)

theorem p280_l30 : IsLeast {x : ℝ | 0 < x ∧ sin x = 0} π ∧
    IsLeast {x : ℝ | 0 < x ∧ cos x = 0} (π/2) ∧ 1 < π/2 ∧ 1 < π := by
  refine ⟨⟨⟨pi_pos,sin_pi⟩,fun x i => le_of_not_gt fun p =>
    (sin_pos_of_pos_of_lt_pi i.1 p).ne' i.2⟩,lemma_7_5_10_2,?_,?_⟩ <;> linarith [exercise_7_5_4.1]

lemma leastTurn (p : 0 < P) (h : cos P = 1) : 2*π ≤ P := by
  by_contra! l
  exact p.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos] : -(2*π) < P) l).mp h)

theorem proposition_7_5_11_3 : LeastPeriod cos univ (2*π) :=
  ⟨⟨by positivity,fun x _ _ => cos_periodic x⟩,fun _ i =>
    leastTurn i.1 (by simpa using i.2 0 trivial trivial)⟩
theorem proposition_7_5_11_4 : LeastPeriod sin univ (2*π) :=
  ⟨⟨by positivity,fun x _ _ => sin_periodic x⟩,fun _ i =>
    leastTurn i.1 (by simpa [sin_add] using i.2 (π/2) trivial trivial)⟩

theorem p282_l48_counterexample :
    let F := fun x : ℝ => x*(1-x)
    PeriodOn F (Icc 0 1) 1 ∧ UD F (fun x => 1-2*x) (Icc 0 1) ∧
      ¬PeriodOn (fun x => 1-2*x) (Icc 0 1) 1 := by
  intro F
  refine ⟨fun x i j => ?_,smoothD ordConnected_Icc ?_ (compactUC (by fun_prop)),fun h => ?_⟩
  · have : x = 0 := by linarith [i.1,j.2]
    simp [F,this]
  · intro x _
    apply ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)).congr_deriv; ring
  have t := h 0 (by norm_num) (by norm_num)
  norm_num at t

theorem p282_l48_corrected (w : IsOpen S) (h : PeriodOn f S P) : PeriodOn (deriv f) S P := by
  intro x i j
  have E : (fun t => f (t+P)) =ᶠ[𝓝 x] f := by
    filter_upwards [w.mem_nhds i,(continuousAt_id.add_const P).eventually (w.mem_nhds j)] with t l r
    exact h t l r
  rw [← deriv_comp_add_const]; exact E.deriv_eq

theorem p282_l49 (h : Function.Periodic f P) :
    Function.Periodic (deriv f) P ∧ Function.Periodic (fun _ : ℝ => (1:ℝ)) P ∧
    (∀ t : ℝ, HasDerivAt id 1 t) ∧ (P ≠ 0 → ¬Function.Periodic (id : ℝ → ℝ) P) := by
  refine ⟨fun t => ?_,fun _ => rfl,hasDerivAt_id,fun p k => p (by simpa using k 0)⟩
  rw [← deriv_comp_add_const,show (fun t => f (t+P)) = f by exact funext h]

theorem exercise_7_5_7_hint (w : OrdConnected S) (u : UC f S) (h : PeriodOn f S P)
    (i : a ∈ S) (j : b ∈ S) (l : a+P ∈ S) (r : b+P ∈ S) :
    area f (a+P) (b+P) = area f a b := by
  have C := (p156_l04.mp u).continuousOn
  rw [areaEqUnordered (C.mono (w.uIcc_subset l r)),areaEqUnordered (C.mono (w.uIcc_subset i j)),
    ← intervalIntegral.integral_comp_add_right]
  apply intervalIntegral.integral_congr
  intro t z
  apply h _ (w.uIcc_subset i j z)
  apply w.uIcc_subset l r
  rw [mem_uIcc] at z ⊢
  rcases z with z|z
  · left; constructor <;> linarith [z.1,z.2]
  right; constructor <;> linarith [z.1,z.2]

theorem proposition_7_5_13 (w : OrdConnected S) (u : UC f S) (h : PeriodOn f S P)
    (i : a ∈ S) (j : b ∈ S) (l : a+P ∈ S) (r : b+P ∈ S) :
    area f a (a+P) = area f b (b+P) := by
  linarith [proposition_5_2_1 w ((p156_l04.mp u).continuousOn) i r l,proposition_5_2_1 w ((p156_l04.mp u).continuousOn) i r j,
    exercise_7_5_7_hint w u h i j l r]

theorem exercise_7_5_7 (w : OrdConnected S) (u : UC f S) (h : PeriodOn f S P) :
    ∃ z, ∀ x ∈ S, x+P ∈ S → area f x (x+P) = z := by
  by_cases k : ∃ a ∈ S, a+P ∈ S
  · obtain ⟨a,i,l⟩ := k; exact ⟨_,fun _ j r => proposition_7_5_13 w u h j i r l⟩
  exact ⟨0,fun x i l => (k ⟨x,i,l⟩).elim⟩

def definition_7_5_14 (x : {t : ℝ // cos t ≠ 0}) := sin x.val/cos x.val
theorem p282_l60 (h : cos x ≠ 0) : definition_7_5_14 ⟨x,h⟩ = tan x := (tan_eq_sin_div_cos _).symm

lemma scaledPeriod (h : LeastPeriod f S P) (p : 0 < b) :
    LeastPeriod (fun t => f (b*t)) {t | b*t ∈ S} (P/b) := by
  refine ⟨⟨div_pos h.1.1 p,fun t i j => ?_⟩,fun q k => ?_⟩
  · have E : b*(t+P/b) = b*t+P := by field_simp <;> ring
    change b*(t+P/b) ∈ S at j
    rw [E] at j; change f (b*(t+P/b)) = _; rw [E]; exact h.1.2 _ i j
  rw [div_le_iff₀ p,mul_comm]; apply h.2; refine ⟨mul_pos p k.1,fun t i j => ?_⟩
  have E : b*(t/b+q) = t+b*q := by field_simp <;> ring
  simpa [E,mul_div_cancel₀ _ p.ne'] using k.2 (t/b)
    (by change b*(t/b) ∈ S; rwa [mul_div_cancel₀ _ p.ne'])
    (by change b*(t/b+q) ∈ S; rwa [E])

lemma leastTan : LeastPeriod tan {t : ℝ | cos t ≠ 0} π := by
  refine ⟨⟨pi_pos,fun t _ _ => tan_periodic t⟩,fun p k => ?_⟩
  by_contra! l
  have z : sin p ≠ 0 := (sin_pos_of_pos_of_lt_pi k.1 l).ne'
  by_cases c : cos p = 0
  · have C : cos (π/4) ≠ 0 := by rw [cos_pi_div_four]; positivity
    have W : cos (π/4+p) ≠ 0 := by
      rw [cos_add,c,sin_pi_div_four]; simp [z]
    have E := k.2 (π/4) C W
    rw [tan_pi_div_four,tan_eq_sin_div_cos,div_eq_iff W,sin_add,cos_add,c,
      sin_pi_div_four,cos_pi_div_four] at E
    exact (mul_ne_zero (by positivity : √2/2 ≠ 0) z) (by linarith)
  have E := k.2 0 (by change cos 0 ≠ 0; simp) (by change cos (0+p) ≠ 0; simpa)
  rw [zero_add,tan_zero,tan_eq_sin_div_cos] at E
  exact div_ne_zero z c E

theorem proposition_7_5_15_counterexample :
    ¬LeastPeriod (fun x => sin (-1*x)) univ (2*π/(-1)) ∧
    ¬∃ P, LeastPeriod (fun x => cos (0*x)) univ P := by
  refine ⟨fun h => by linarith [h.1.1,pi_pos],?_⟩
  rintro ⟨P,h⟩
  exact (half_lt_self h.1.1).not_ge (h.2 ⟨half_pos h.1.1,fun _ _ _ => by simp⟩)
theorem proposition_7_5_15_corrected (p : 0 < b) :
    LeastPeriod (fun t => sin (b*t)) univ (2*π/b) ∧
    LeastPeriod (fun t => cos (b*t)) univ (2*π/b) ∧
    LeastPeriod (fun t => tan (b*t)) {t | cos (b*t) ≠ 0} (π/b) :=
  ⟨scaledPeriod proposition_7_5_11_4 p,scaledPeriod proposition_7_5_11_3 p,scaledPeriod leastTan p⟩

theorem p283_l07 : Tendsto tan (𝓝[>] (-(π/2))) atBot ∧ Tendsto tan (𝓝[<] (π/2)) atTop :=
  ⟨tendsto_tan_neg_pi_div_two,tendsto_tan_pi_div_two⟩
theorem p283_l14 (l : -(π/2) < a) (r : b < π/2) :
    UD tan (fun t => (1/cos t)^2) (Icc a b) ∧ UC tan (Icc a b) := by
  have C (t) (i : t ∈ Icc a b) := (cos_pos_of_mem_Ioo ⟨l.trans_le i.1,i.2.trans_lt r⟩).ne'
  have d : UD tan (fun t => (1/cos t)^2) (Icc a b) := by
    apply smoothD ordConnected_Icc _ (compactUC (by fun_prop (disch := exact C _ ‹_›)))
    intro t i
    rw [show tan = sin / cos by funext x; exact tan_eq_sin_div_cos x]
    apply ((hasDerivAt_sin t).div (hasDerivAt_cos t) (C t i)).congr_deriv
    rw [div_pow,one_pow]; congr 1; nlinarith [sin_sq_add_cos_sq t]
  exact ⟨d,compactUC (continuousD d)⟩
theorem p283_l21 (x : ℝ) : ∃! t, t ∈ Ioo (-(π/2)) (π/2) ∧ tan t = x :=
  ⟨_,⟨arctan_mem_Ioo x,tan_arctan x⟩,fun _ i => strictMonoOn_tan.injOn i.1 (arctan_mem_Ioo x)
    (i.2.trans (tan_arctan x).symm)⟩
theorem p283_l26 (x : ℝ) :
    area (fun u => 1/(1+u^2)) 0 x = arctan x ∧
    area (fun t => 1/(1+tan t^2)*(1/cos t)^2) 0 (arctan x) = arctan x := by
  refine ⟨(example_6_5_7_atan x).symm,?_⟩
  let S := uIcc 0 (arctan x)
  have A : S ⊆ Ioo (-(π/2)) (π/2) := ordConnected_Ioo.uIcc_subset
    ⟨by linarith [pi_pos],pi_div_two_pos⟩ (arctan_mem_Ioo _)
  have E (t) (i : t ∈ S) : 1/(1+tan t^2)*(1/cos t)^2 = 1 := by
    have z := (cos_pos_of_mem_Ioo (A i)).ne'
    rw [tan_eq_sin_div_cos]; field_simp; nlinarith [sin_sq_add_cos_sq t]
  have D := replaceD (smoothD (S := S) ordConnected_Icc (fun t _ => hasDerivAt_id t) (constantUC 1 _))
    (F := id) (fun _ _ => rfl) (fun t i => (E t i).symm)
  rw [corollary_6_3_6 ordConnected_Icc D left_mem_uIcc right_mem_uIcc]; simp

theorem p283_l50_counterexample : (1:ℝ) ∈ Ioc (-1) 1 ∧
    ¬Chapter03.Conv (fun _ => (-1:ℝ)^0*1^(2*0+1)/(2*0+1)) := by
  refine ⟨by norm_num,Chapter03.corollary_3_3_14 (fun h => ?_)⟩
  have z := tendsto_nhds_unique h tendsto_const_nhds
  norm_num at z

abbrev p283_l50_corrected := @example_7_3_32_arctan
abbrev exercise_7_5_3_a := @proposition_7_5_11_1
abbrev exercise_7_5_3_b := proposition_7_5_11_2
abbrev exercise_7_5_3_c := proposition_7_5_11_3
abbrev exercise_7_5_3_d := proposition_7_5_11_4
theorem exercise_7_5_5 :
    StrictMonoOn sin (Icc 0 (π/2)) ∧ StrictAntiOn sin (Icc (π/2) π) ∧
    StrictConcaveOn ℝ (Icc 0 π) sin ∧ (∀ x, sin (x+π) = -sin x) ∧
    sin 0 = 0 ∧ sin π = 0 ∧ sin (2*π) = 0 ∧ sin (π/2) = 1 ∧ sin (π/2+π) = -1 := by
  refine ⟨strictMonoOn_sin.mono (Icc_subset_Icc_left (by linarith [pi_pos])),?_,
    strictConcaveOn_sin_Icc,sin_antiperiodic,sin_zero,sin_pi,sin_two_pi,sin_pi_div_two,by simp [sin_add]⟩
  intro x i y j l
  have A (z) (k : z ∈ Icc (π/2) π) : π-z ∈ Icc (-(π/2)) (π/2) :=
    ⟨by linarith [k.2,pi_pos],by linarith [k.1]⟩
  simpa using strictMonoOn_sin (A y j) (A x i) (by linarith)

abbrev SineZeros := @proposition_7_5_11_1
abbrev CosineZeros := @proposition_7_5_11_2
abbrev DomainPeriod := @definition_7_5_12
abbrev FundamentalPeriod := @p282_l46
abbrev PeriodExistence := @p282_l44
abbrev FirstSineZero := @p280_l30
abbrev LeastCosinePeriod := @proposition_7_5_11_3
abbrev LeastSinePeriod := @proposition_7_5_11_4
abbrev EndpointPeriod := @p282_l48_counterexample
abbrev InteriorPeriod := @p282_l48_corrected
abbrev PeriodicPrimitive := @p282_l49
abbrev SlidingAreaHint := @exercise_7_5_7_hint
abbrev PeriodArea := @proposition_7_5_13
abbrev SlidingAreaConstant := @exercise_7_5_7
abbrev TangentDomain := @definition_7_5_14
abbrev TangentAgreement := @p282_l60
abbrev NegativePeriodFailure := @proposition_7_5_15_counterexample
abbrev ScaledPeriods := @proposition_7_5_15_corrected
abbrev TangentEnds := @p283_l07
abbrev TangentCompact := @p283_l14
abbrev PrincipalInverse := @p283_l21
abbrev IntegralAngle := @p283_l26
abbrev FrozenGregoryIndex := @p283_l50_counterexample
abbrev InverseTaylor := @p283_l50_corrected
abbrev SineZeroExercise := @exercise_7_5_3_a
abbrev CosineZeroExercise := @exercise_7_5_3_b
abbrev CosinePeriodExercise := @exercise_7_5_3_c
abbrev SinePeriodExercise := @exercise_7_5_3_d
abbrev SineCycle := @exercise_7_5_5

end
end Bridger.RealAnalysisConstructive.Chapter07

import Trench.IntroductionToRealAnalysis.Chapter02.Escape
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Basic

/-! §2.1. Divide by a finite nonzero limit or by an escaping denominator.
The reflected polynomial gives the sign on the negative tail. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Filter Topology Real Polynomial

-- @61:9-18 ExtendedQuotient
theorem exercise_2_1_30_a {F : Filter ℝ} {f g : ℝ → ℝ} {s : EReal} {t : ℝ}
    (u : Tendsto (fun x => (f x : EReal)) F (𝓝 s))
    (v : (t ≠ 0 ∧ Tendsto g F (𝓝 t)) ∨
      (t = 0 ∧ (Tendsto g F atTop ∨ Tendsto g F atBot)))
    (a : s ≠ ⊥ ∨ t ≠ 0) (b : s ≠ ⊤ ∨ t ≠ 0) :
    Tendsto (fun x => ((f x/g x : ℝ) : EReal)) F (𝓝 (s * ↑(t⁻¹))) ∧
    ∀ᶠ x in F, g x ≠ 0 := by
  have q : Tendsto (fun x => (g x)⁻¹) F (𝓝 t⁻¹) ∧ ∀ᶠ x in F, g x ≠ 0 := by
    rcases v with ⟨h,k⟩|⟨rfl,k|k⟩
    · exact ⟨k.inv₀ h,k.eventually (isOpen_ne.mem_nhds h)⟩
    · rw [inv_zero]
      exact ⟨tendsto_inv_atTop_zero.comp k,(k.eventually (eventually_gt_atTop 0)).mono
        fun _ h => h.ne'⟩
    · rw [inv_zero]
      exact ⟨tendsto_inv_atBot_zero.comp k,(k.eventually (eventually_lt_atBot 0)).mono
        fun _ h => h.ne⟩
  refine ⟨?_,q.2⟩
  simpa only [div_eq_mul_inv,EReal.coe_mul] using
    EReal.Tendsto.mul u (EReal.tendsto_coe.mpr q.1) (.inr (by simp)) (.inr (by simp))
      (by simpa using a) (by simpa using b)

-- @61:19-21 OppositeTangentEscapes
theorem exercise_2_1_30_b :
    Tendsto sin (𝓝[≠] (π/2)) (𝓝 1) ∧ Tendsto cos (𝓝[≠] (π/2)) (𝓝 0) ∧
    ¬ p052_l03 (fun x => sin x/cos x) (𝓝[≠] (π/2)) := by
  have u : Tendsto (fun x : ℝ => π-x) (𝓝[>] (π/2)) (𝓝[<] (π/2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · convert ((theorem_2_1_6.mp (approach (π/2))).2.const_sub π) using 2; ring
    · filter_upwards [self_mem_nhdsWithin] with x (hx : π/2 < x)
      show π-x < π/2; linarith
  have v : Tendsto (fun x => cos x) (𝓝[>] (π/2)) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (continuous_cos.tendsto (π/2)).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [u (tendsto_cos_pi_div_two self_mem_nhdsWithin)] with x (hx : 0 < cos (π-x))
    simpa [cos_pi_sub] using hx
  have s : Tendsto sin (𝓝[≠] (π/2)) (𝓝 1) := by
    simpa using (continuous_sin.tendsto (π/2)).mono_left nhdsWithin_le_nhds
  have l : Tendsto (fun x => sin x/cos x) (𝓝[<] (π/2)) atTop := by
    exact tendsto_tan_pi_div_two.congr' (Eventually.of_forall tan_eq_sin_div_cos)
  have r : Tendsto (fun x => sin x/cos x) (𝓝[>] (π/2)) atBot := by
    simpa [Function.comp_def,inv_mul_eq_div] using
      (tendsto_inv_nhdsLT_zero.comp v).atBot_mul_pos zero_lt_one (theorem_2_1_6.mp s).2
  refine ⟨s,by simpa using (continuous_cos.tendsto (π/2)).mono_left nhdsWithin_le_nhds,?_⟩
  rintro (⟨b,h⟩|h|h)
  · exact noFinite l ⟨b,(theorem_2_1_6.mp h).1⟩
  · obtain ⟨x,m,n⟩ := ((r.eventually (eventually_le_atBot 0)).and
      ((theorem_2_1_6.mp h).2.eventually (eventually_gt_atTop 0))).exists
    exact n.not_ge m
  · obtain ⟨x,m,n⟩ := ((l.eventually (eventually_gt_atTop 0)).and
      ((theorem_2_1_6.mp h).1.eventually (eventually_le_atBot 0))).exists
    exact m.not_ge n

private theorem normQuartic {L : Filter ℝ} (z : Tendsto (fun x : ℝ => x⁻¹) L (𝓝 0)) :
    Tendsto (fun x : ℝ => (2+3*x⁻¹^2+2*x⁻¹^4)/(1+2*x⁻¹^2+3*x⁻¹^3)) L (𝓝 2) := by
  simpa [Pi.div_def,Pi.add_def,Pi.pow_def] using! ((((z.pow 2).const_mul 3).const_add 2).add ((z.pow 4).const_mul 2)).div
    ((((z.pow 2).const_mul 2).const_add 1).add ((z.pow 3).const_mul 3)) (by norm_num)

private theorem quarticCancel {x : ℝ} (h : x ≠ 0) :
    x*((2+3*x⁻¹^2+2*x⁻¹^4)/(1+2*x⁻¹^2+3*x⁻¹^3)) =
      (2*x^4+3*x^2+2)/(x^3+2*x+3) := by
  rw [← mul_div_assoc,← mul_div_mul_left _ _ (pow_ne_zero 3 h)]
  congr 1 <;> field_simp <;> ring

-- @61:31-34 QuarticOverCubicPositiveTail
theorem exercise_2_1_31_c :
    Tendsto (fun x : ℝ => (2*x^4+3*x^2+2)/(x^3+2*x+3)) atTop atTop :=
  (tendsto_id.atTop_mul_pos (by norm_num) (normQuartic tendsto_inv_atTop_zero)).congr'
    ((eventually_gt_atTop 0).mono fun _ hx => quarticCancel hx.ne')

-- @61:35-39 QuarticOverCubicNegativeTail
theorem exercise_2_1_31_d :
    Tendsto (fun x : ℝ => (2*x^4+3*x^2+2)/(x^3+2*x+3)) atBot atBot :=
  (tendsto_id.atBot_mul_pos (by norm_num) (normQuartic tendsto_inv_atBot_zero)).congr'
    ((eventually_lt_atBot 0).mono fun _ hx => quarticCancel hx.ne)

-- @61:41-44 RootOscillationOverLinearTail
theorem exercise_2_1_31_f :
    Tendsto (fun x : ℝ => (x+√x*sin x)/(2*x+exp (-x))) atTop (𝓝 (1/2)) := by
  have u := damp (g := sin) (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop) abs_sin_le_one
  have v := tendsto_exp_neg_atTop_nhds_zero.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have t := (u.const_add 1).div (v.const_add 2) (by norm_num)
  norm_num at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x p
  try simp only [Function.comp_def,Pi.div_apply,Pi.add_apply]
  rw [← mul_div_mul_left _ _ p.ne']
  congr 1
  · have q := sqrt_pos.mpr p
    field_simp; nlinarith [congrArg (fun z => z*sin x) (sq_sqrt p.le)]
  · field_simp <;> ring

def tailTable (P Q : ℝ[X]) (L : Filter ℝ) (r : ℝ → ℝ) :=
  (P.degree < Q.degree → Tendsto r L (𝓝 0)) ∧
  (P.degree = Q.degree → Tendsto r L (𝓝 (P.leadingCoeff/Q.leadingCoeff))) ∧
  (Q.degree < P.degree → 0 < P.leadingCoeff/Q.leadingCoeff → Tendsto r L atTop) ∧
  (Q.degree < P.degree → P.leadingCoeff/Q.leadingCoeff < 0 → Tendsto r L atBot)

-- @61:45-49 BothRationalTails
theorem exercise_2_1_32 (P Q : ℝ[X]) (hq : Q ≠ 0) :
    (∀ᶠ x in atTop, Q.eval x ≠ 0) ∧ (∀ᶠ x in atBot, Q.eval x ≠ 0) ∧
    tailTable P Q atTop (fun x => P.eval x / Q.eval x) ∧
    tailTable (P.comp (-X)) (Q.comp (-X)) atBot (fun x => P.eval x / Q.eval x) := by
  obtain ⟨b,hb⟩ := (finite_setOf_isRoot hq).bddAbove
  obtain ⟨a,ha⟩ := (finite_setOf_isRoot hq).bddBelow
  refine ⟨(eventually_gt_atTop b).mono fun _ h z => h.not_ge (hb z),
    (eventually_lt_atBot a).mono fun _ h z => h.not_ge (ha z),?_⟩
  have top (p q : ℝ[X]) : tailTable p q atTop (fun x => p.eval x / q.eval x) :=
    ⟨div_tendsto_atTop_zero_of_degree_lt p q,div_tendsto_atTop_leadingCoeff_div_of_degree_eq p q,
      div_tendsto_atTop_of_degree_gt' p q,div_tendsto_atBot_of_degree_gt' p q⟩
  have reflect {T : Filter ℝ} (h : Tendsto
      (fun x => (P.comp (-X)).eval x / (Q.comp (-X)).eval x) atTop T) :
      Tendsto (fun x => P.eval x / Q.eval x) atBot T := by
    simpa [Function.comp_def] using h.comp tendsto_neg_atBot_atTop
  obtain ⟨u,v,w,z⟩ := top (P.comp (-X)) (Q.comp (-X))
  exact ⟨top P Q,fun h => reflect (u h),fun h => reflect (v h),
    fun h k => reflect (w h k),fun h k => reflect (z h k)⟩

abbrev ExtendedQuotient := @exercise_2_1_30_a
abbrev OppositeTangentEscapes := @exercise_2_1_30_b
abbrev QuarticOverCubicPositiveTail := @exercise_2_1_31_c
abbrev QuarticOverCubicNegativeTail := @exercise_2_1_31_d
abbrev RootOscillationOverLinearTail := @exercise_2_1_31_f
abbrev BothRationalTails := @exercise_2_1_32

end
end Trench.IntroductionToRealAnalysis.Chapter02

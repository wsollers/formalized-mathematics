import Bridger.RealAnalysisConstructive.Chapter04.Conditions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

namespace Bridger.RealAnalysisConstructive.Chapter04
noncomputable section
open Set Filter
open scoped Topology

theorem exercise_4_2_7_a : UC Real.sin univ := p160_l52.1
theorem exercise_4_2_7_b : Chapter03.At (fun x => Real.sin x / x) 0 1 := by
  have t : Chapter03.At Real.sinc 0 1 := by
    simpa [Chapter03.At] using (Real.continuous_sinc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  exact Chapter03.remark_3_2_6 t one_pos fun _ i _ => Real.sinc_of_ne_zero i

theorem exercise_4_2_7_hint : Tendsto Real.sinc atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e p
  filter_upwards [eventually_gt_atTop (1/e)] with x h
  have q := (one_div_pos.mpr p).trans h
  rw [Real.dist_eq,sub_zero,Real.sinc_of_ne_zero q.ne',abs_div,abs_of_pos q,div_lt_iff₀ q,mul_comm]
  exact (Real.abs_sin_le_one x).trans_lt ((div_lt_iff₀ p).mp h)

theorem exercise_4_2_7 (I : Set ℝ) :
    UC (fun x => Real.sin x/x) (I \ {0}) ∧ UC Real.sinc univ ∧ Real.sinc 0 = 1 ∧
    EqOn Real.sinc (fun x => Real.sin x/x) (I \ {0}) := by
  have h : UC Real.sinc (Ici 0) := exercise_4_2_4
    (fun u v _ _ => compactUC Real.continuous_sinc u v) exercise_4_2_7_hint
  have k : UC Real.sinc (Iic 0) := by
    simpa only [Real.sinc_neg] using reflectUC (T := Iic 0) h
      (fun x i => (show 0 ≤ -x from neg_nonneg.mpr i))
  obtain ⟨F,⟨u,v,w⟩,_⟩ := exercise_4_2_9 k h rfl
  have z : UC Real.sinc univ := replaceUC u (fun x _ =>
    (le_total x 0).elim (fun i => v i) (fun i => w i))
  have a : EqOn Real.sinc (fun x => Real.sin x/x) (I \ {0}) :=
    fun _ i => Real.sinc_of_ne_zero i.2
  exact ⟨replaceUC (restrictUC z (subset_univ _)) a,z,Real.sinc_zero,a⟩

def wave (a x : ℝ) := x^a * Real.sin (1/x)
theorem exercise_4_2_8_hint (a x : ℝ) : |wave a x| ≤ |x|^a := by
  rw [wave,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    (Real.abs_rpow_le_abs_rpow x a)

theorem p173_l41 {a : ℝ} (p : 0 < a) :
    wave a 0 = 0 ∧ Continuous (wave a) := by
  have z : wave a 0 = 0 := by simp [wave]
  refine ⟨z,continuous_iff_continuousAt.mpr ?_⟩
  intro x
  by_cases k : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro e q
    obtain ⟨N,n⟩ := exists_nat_gt (-Real.log e/a)
    refine ⟨_,Real.exp_pos (-(N:ℝ)),fun y t => ?_⟩
    rw [Real.dist_eq,z,sub_zero]; rw [Real.dist_eq,sub_zero] at t
    by_cases h : y = 0
    · simpa [h,z] using q
    · exact (exercise_4_2_8_hint a y).trans_lt (p172_l10 p q n (abs_pos.mpr h) t)
  · exact (Real.continuous_rpow_const p.le).continuousAt.mul
      (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id k))

theorem exercise_4_2_8_corrected {a : ℝ} (p : 0 < a) (b c : ℝ) :
    UC (wave a) (Icc b c \ {0}) ∧ UC (wave a) (Icc b c) ∧ wave a 0 = 0 := by
  have h := compactUC (p173_l41 p).2 b c
  exact ⟨restrictUC h diff_subset,h,(p173_l41 p).1⟩

theorem p171_l43 (b : ℝ) :
    UC (fun x => Real.sin x/x) (Ioc 0 b) ∧ UC (fun x => x*Real.sin (1/x)) (Ioc 0 b) := by
  have s : Ioc (0:ℝ) b ⊆ Icc 0 b \ {0} := fun _ i => ⟨⟨i.1.le,i.2⟩,i.1.ne'⟩
  exact ⟨restrictUC (exercise_4_2_7 _).1 s,
    by simpa [show wave 1 = (fun x : ℝ => x*Real.sin (1/x)) by funext x; simp [wave]] using restrictUC (exercise_4_2_8_corrected one_pos 0 b).1 s⟩

theorem p173_l39 {x : ℝ} (p : 0 < x) : x^2-1/6 ≤ wave 3 x ∧ wave 3 x ≤ x^2 := by
  have t := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube (one_div_pos.mpr p).le)
    (pow_nonneg p.le 3)
  have u := mul_le_mul_of_nonneg_left (Real.sin_le (one_div_pos.mpr p).le) (pow_nonneg p.le 3)
  rw [show x^3*(1/x-(1/x)^3/6) = x^2-1/6 by field_simp <;> ring] at t
  rw [show x^3*(1/x) = x^2 by field_simp] at u
  have e : x^(3:ℝ) = x^(3:ℕ) := by simpa using Real.rpow_natCast x 3
  simpa only [wave,e] using And.intro t u

theorem exercise_4_2_8_counterexample : ¬ UC (wave 3) (Ioi 0 \ {0}) := by
  apply p157_l26 one_pos
  intro d p
  let x := 2/d
  have q : 0 < x := by unfold x; positivity
  have r : 0 < x+d/2 := by positivity
  have t : x*d = 2 := div_mul_cancel₀ _ p.ne'
  refine ⟨x+d/2,⟨r,r.ne'⟩,x,⟨q,q.ne'⟩,?_,?_⟩
  · rw [add_sub_cancel_left,abs_of_pos (half_pos p)]; exact half_lt_self p
  · apply le_trans _ (le_abs_self _)
    nlinarith [(p173_l39 r).1,(p173_l39 q).2,sq_nonneg d]

theorem p173_l40_counterexample : ¬ ∃ y : ℝ, y^2 = -1 := by
  rintro ⟨y,h⟩; nlinarith [sq_nonneg y]
theorem p173_l40_corrected {a : ℝ} (p : 0 < a) (b c : ℝ) :
    UC (fun x => |x|^a * Real.sin (1/x)) (Icc b c) := by
  have e : (fun x : ℝ => |x|^a * Real.sin (1/x)) =
      fun x => wave a (max x 0)-wave a (max (-x) 0) := by
    funext x
    rcases le_total 0 x with t|t
    · rw [abs_of_nonneg t,max_eq_left t,max_eq_right (neg_nonpos.mpr t),(p173_l41 p).1,sub_zero]
      rfl
    · rw [abs_of_nonpos t,max_eq_right t,max_eq_left (neg_nonneg.mpr t),(p173_l41 p).1]
      simp [wave]
  rw [e]
  exact compactUC (((p173_l41 p).2.comp (continuous_id.max continuous_const)).sub
    ((p173_l41 p).2.comp (continuous_neg.max continuous_const))) b c

abbrev UniformSine := @exercise_4_2_7_a
abbrev SineQuotientLimit := @exercise_4_2_7_b
abbrev SincTail := @exercise_4_2_7_hint
abbrev GlobalSinc := @exercise_4_2_7
abbrev VanishingEnvelope := @exercise_4_2_8_hint
abbrev ContinuousFilledWave := @p173_l41
abbrev BoundedWave := @exercise_4_2_8_corrected
abbrev TwoOscillatoryExtensions := @p171_l43
abbrev CubicWaveComparison := @p173_l39
abbrev UnboundedWaveFailure := @exercise_4_2_8_counterexample
abbrev NegativeSquareRootFailure := @p173_l40_counterexample
abbrev AbsolutePowerVariant := @p173_l40_corrected
end
end Bridger.RealAnalysisConstructive.Chapter04

import Zorich.MathematicalAnalysis1.Chapter06.ComparisonExamples
import Zorich.MathematicalAnalysis1.Chapter06.Energy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
variable {a b k φ d : ℝ} {u : ℝ → ℝ}

lemma rootTail (h : a < b) : HasTail (fun x => 1/√(b-x)) a (.finite b) (2*√(b-a)) := by
  have D (t) (ht : t < b) : HasDerivAt (fun x => -2*√(b-x)) (1/√(b-t)) t := by
    convert! ((((hasDerivAt_id' t).const_sub b).sqrt (sub_pos.mpr ht).ne').const_mul (-2))
      using 1 <;> (try simp only [Pi.pow_apply,Pi.div_apply,Pi.neg_apply,Pi.mul_apply]) <;> ring
  have L : Local (fun x => 1/√(b-x)) a (.finite b) := localContinuous h
    (continuousOn_const.div (by fun_prop) fun t ht => (sqrt_pos.mpr (sub_pos.mpr ht.2)).ne')
  have C : Continuous (fun t => -2*√(b-t)-(-2*√(b-a))) := by fun_prop
  have H : Tendsto (fun t => -2*√(b-t)-(-2*√(b-a))) (𝓝[<] b) (𝓝 (2*√(b-a))) := by
    simpa using C.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := b) (s := Iio b))
  refine ⟨L,H.congr' ?_⟩
  filter_upwards [later L.1] with x hx
  exact (integral_eq_sub_of_hasDerivAt_of_le hx.1.le (by fun_prop)
    (fun t ht => D t (ht.2.trans hx.2)) (bridge (L.2 x hx.2 hx.1)).1).symm

lemma simpleRoot (h : a < b) (hd : 0 < d) (C : ContinuousOn u (Ico a b))
    (p : ∀ x ∈ Ico a b, 0 < u x) (z : u b = 0) (D : HasDerivAt u (-d) b) :
    Tendsto (fun x => √(u x)/√(b-x)) (𝓝[<] b) (𝓝 (√d)) ∧
    Converges (fun x => 1/√(u x)) a (.finite b) := by
  have T : Tendsto (fun x => √(u x)/√(b-x)) (𝓝[<] b) (𝓝 (√d)) := by
    have S := (hasDerivAt_iff_tendsto_slope.mp D).mono_left
      (nhdsWithin_mono b (show Iio b ⊆ {b}ᶜ from fun t ht => ne_of_lt ht))
    rw [← neg_neg d]
    apply S.neg.sqrt.congr'
    filter_upwards [later (ω := .finite b) h] with t ht
    rw [slope_def_field,z,sub_zero,← div_neg,neg_sub,sqrt_div (p t ⟨ht.1.le,ht.2⟩).le]
  refine ⟨T,?_⟩
  have L : Local (fun x => 1/√(u x)) a (.finite b) := localContinuous h
    (continuousOn_const.div C.sqrt fun t ht => (sqrt_pos.mpr (p t ht)).ne')
  obtain ⟨x,hx,E⟩ := threshold L.1 (T.eventually (lt_mem_nhds (half_lt_self (sqrt_pos.mpr hd))))
  obtain ⟨c,l,r⟩ := (later hx.2).exists
  have m : c ∈ part a (.finite b) := ⟨hx.1.trans l.le,r⟩
  apply (p417_l56 L m).mpr
  apply compare_const (L.cut m) ⟨_,rootTail r⟩ (2/√d)
  intro t ht
  have H := sqrt_pos.mpr (p t ⟨m.1.trans ht.1,ht.2⟩)
  have W := sqrt_pos.mpr (sub_pos.mpr (show t < b from ht.2))
  have Q := (lt_div_iff₀ W).mp (E t ht.2 (l.trans_le ht.1))
  refine ⟨by positivity,?_⟩
  field_simp; linarith

def ellipticDensity (k t : ℝ) := 1/√((1-t^2)*(1-k^2*t^2))
lemma ellipse_positive (h : k^2 < 1) (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
    0 < (1-x^2)*(1-k^2*x^2) :=
  mul_pos (by nlinarith [hx.1,hx.2]) (by
    nlinarith [mul_le_mul_of_nonneg_left (show x^2 ≤ 1 by nlinarith [hx.1,hx.2]) (sq_nonneg k)])

-- 421:56-422:14 example EllipticRoot | The factor at the vanishing endpoint has slope −2(1−k²).
theorem example_6_5_9 (h : k^2 < 1) :
    Tendsto (fun x => √((1-x^2)*(1-k^2*x^2))/√(1-x)) (𝓝[<] (1:ℝ)) (𝓝 (√(2*(1-k^2)))) ∧
    Converges (ellipticDensity k) 0 (.finite 1) := by
  apply simpleRoot one_pos (by linarith) (by fun_prop) (ellipse_positive h) (by simp)
  have p := (hasDerivAt_id' (1:ℝ)).pow 2
  convert! (p.const_sub 1).mul ((p.const_mul (k^2)).const_sub 1) using 1 <;> (try simp only [Pi.pow_apply,Pi.div_apply,Pi.neg_apply,Pi.mul_apply]) <;> ring

-- 422:15-31 example PendulumRoot | A simple root for the physical branch 0<φ<π.
theorem example_6_5_10 (l : 0 < φ) (h : φ < π) :
    Tendsto (fun x => √(cos x-cos φ)/√(φ-x)) (𝓝[<] φ) (𝓝 (√(sin φ))) ∧
    Converges (fun x => 1/√(cos x-cos φ)) 0 (.finite φ) := by
  apply simpleRoot l (sin_pos_of_pos_of_lt_pi l h) (by fun_prop) _ (by simp)
    ((hasDerivAt_cos _).sub_const _)
  intro t ht
  exact sub_pos.mpr (strictAntiOn_cos ⟨ht.1,ht.2.le.trans h.le⟩ ⟨l.le,h.le⟩ ht.2)

def swing (φ x : ℝ) := sin (φ/2)^2-sin (x/2)^2

-- 422:32-44 open example_6_5_11 | Equation (6.75) prints a product, not a difference. It would introduce a reciprocal-sine singularity at zero and fails the height identity (6.65).
-- 422:32-44 counterexample SwingAtBottom | The printed radicand vanishes at the bottom, whereas the physical one is positive.
theorem example_6_5_11_obstruction (l : 0 < φ) (h : φ < π) :
    sin (φ/2)^2*sin (0/2)^2 = 0 ∧ 0 < swing φ 0 := by
  have := sin_pos_of_pos_of_lt_pi (show 0 < φ/2 by linarith) (by linarith)
  simp [swing]; positivity

-- 422:32-44 counterexample ProductDiverges | The literal product dominates a harmonic pole at the lower end, even for physical amplitudes.
theorem p422_l32_divergence (l : 0 < φ) (h : φ < π) (I : ℝ) :
    ¬ p414_l58 (fun t => 1/√(sin (φ/2)^2*sin (t/2)^2)) 0 φ I := by
  intro H
  have A := H.2.2.eventually (gt_mem_nhds (show I < I+1 by linarith))
  have B := tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (log φ-(I+1)))
  have C : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 φ :=
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds l))
  obtain ⟨x,⟨hx,u⟩,v⟩ := ((C.and A).and B).exists
  have L := integral_mono_on hx.2.le (bridge (powerLocal 1 hx.1 hx.2)).1 (bridge (H.2.1 x hx)).1
    (by
      intro t ht
      have p := hx.1.trans_le ht.1
      have q := sin_pos_of_pos_of_lt_pi (half_pos p) (by linarith [ht.2])
      have w := sin_pos_of_pos_of_lt_pi (half_pos l) (by linarith)
      rw [reciprocalPower,rpow_one,sqrt_mul (sq_nonneg _),sqrt_sq w.le,sqrt_sq q.le]
      apply one_div_le_one_div_of_le (mul_pos w q)
      nlinarith [mul_le_of_le_one_left q.le (sin_le_one (φ/2)),sin_le (half_pos p).le])
  have E := p414_l12 1 hx.1 l
  simp only [p380_l77,if_true,log_div l.ne' hx.1.ne'] at E
  linarith
abbrev ProductDiverges := @p422_l32_divergence

-- 422:45-52 open p422_l45 | Equation (6.76) misses a factor of 1/√2; the square of the actual coefficient is (sin φ)/2.
-- 422:45-56 correction CorrectSwingLimit | Corrected (6.75–76): a difference of squares, with half the slope of the cosine difference.
theorem p422_l45_corrected (l : 0 < φ) (h : φ < π) :
    Tendsto (fun x => √(swing φ x)/√(φ-x)) (𝓝[<] φ) (𝓝 (√(sin φ/2))) ∧
    Converges (fun x => 1/√(swing φ x)) 0 (.finite φ) := by
  have E : swing φ = fun x => (cos x-cos φ)/2 := by
    ext x
    have D (t : ℝ) : cos t = 1-2*sin (t/2)^2 := by have eq := cos_two_mul (t/2); rw [show 2*(t/2)=t by ring] at eq; nlinarith [sin_sq_add_cos_sq (t/2)]
    unfold swing; rw [D x,D φ]; ring
  rw [E]
  apply simpleRoot l (half_pos (sin_pos_of_pos_of_lt_pi l h)) (by fun_prop) ?_ (by simp) ?_
  · intro t ht
    exact half_pos (sub_pos.mpr (strictAntiOn_cos ⟨ht.1,ht.2.le.trans h.le⟩ ⟨l.le,h.le⟩ ht.2))
  simpa [neg_div] using ((hasDerivAt_cos φ).sub_const (cos φ)).div_const 2

-- 422:45-52 counterexample SwingCoefficientMismatch | The printed coefficient differs from the unique left limit throughout the physical amplitude range.
theorem p422_l45_obstruction (l : 0 < φ) (h : φ < π) :
    ¬ Tendsto (fun x => √(swing φ x)/√(φ-x)) (𝓝[<] φ) (𝓝 (√(sin φ))) := by
  intro H
  have P := sin_pos_of_pos_of_lt_pi l h
  exact (sqrt_lt_sqrt (half_pos P).le (half_lt_self P)).ne
    (tendsto_nhds_unique (p422_l45_corrected l h).1 H)

abbrev SwingCoefficientMismatch := @p422_l45_obstruction

-- 422:57-62 claim PendulumEquilibria | The stationary solutions have opposite potential extrema; 1−cos t is normalized height.
theorem p422_l57 : sin 0 = 0 ∧ sin π = 0 ∧
    ∀ t ∈ Ioo (0:ℝ) π, 1-cos 0 < 1-cos t ∧ 1-cos t < 1-cos π := by
  refine ⟨sin_zero,sin_pi,fun t ht => ?_⟩
  have T := Ioo_subset_Icc_self ht
  exact ⟨sub_lt_sub_left (strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) T ht.1) _,
    sub_lt_sub_left (strictAntiOn_cos T (right_mem_Icc.mpr pi_pos.le) ht.2) _⟩


lemma elliptic_truncation (h : k^2 < 1) (l : 0 ≤ φ) (r : φ < π/2) :
    (∫ t in (0:ℝ)..sin φ, ellipticDensity k t) = p409_l51 k φ := by
  have S (x : ℝ) (hx : x ∈ Icc 0 φ) : sin x ∈ Ico (0:ℝ) 1 := by
    refine ⟨sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,pi_pos]),?_⟩
    rw [← sin_pi_div_two]
    exact strictMonoOn_sin ⟨by linarith [hx.1,pi_pos],hx.2.trans r.le⟩
      ⟨by linarith [pi_pos],le_rfl⟩ (hx.2.trans_lt r)
  have M : MapsTo sin (uIcc 0 φ) (Icc 0 (sin φ)) := by
    rw [uIcc_of_le l]; intro x hx
    exact ⟨(S _ hx).1,strictMonoOn_sin.monotoneOn ⟨by linarith [hx.1,pi_pos],hx.2.trans r.le⟩
      ⟨by linarith [pi_pos],r.le⟩ hx.2⟩
  have C : ContinuousOn (ellipticDensity k) (Icc 0 (sin φ)) :=
    continuousOn_const.div (by fun_prop) fun t ht => (sqrt_pos.mpr
      (ellipse_positive h t ⟨ht.1,ht.2.trans_lt (S _ (right_mem_Icc.mpr l)).2⟩)).ne'
  rw [(proposition_6_3_3 (fun t _ => (hasDerivAt_sin t).hasDerivWithinAt)
    continuous_cos.continuousOn M sin_zero rfl C).2]
  apply integral_congr; rw [uIcc_of_le l]; intro t ht
  have c := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1,pi_pos],ht.2.trans_lt r⟩)
  unfold ellipticDensity
  dsimp only
  rw [← cos_sq',sqrt_mul (sq_nonneg _),sqrt_sq c.le]
  simp only [div_eq_mul_inv,mul_inv_rev]; field_simp

-- 427:40-55 exercise LegendreChange | The endpoint φ=π/2 uses a limit, not a proper integral of the algebraic kernel.
theorem exercise_6_5_3_a (h : 0 ≤ k) (u : k < 1) (l : 0 ≤ φ) (r : φ ≤ π/2) :
    (φ < π/2 → (∫ t in (0:ℝ)..sin φ, ellipticDensity k t) = p409_l51 k φ) ∧
    (φ = π/2 → HasTail (ellipticDensity k) 0 (.finite 1) (p409_l51 k φ)) := by
  have K : k^2 < 1 := by nlinarith
  refine ⟨elliptic_truncation K l,?_⟩
  rintro rfl
  obtain ⟨I,H⟩ := (example_6_5_9 K).2
  have D : Continuous (fun t => 1/√(1-k^2*sin t^2)) := by
    refine continuous_const.div (by fun_prop) fun t => (sqrt_pos.mpr ?_).ne'
    nlinarith [mul_le_mul_of_nonneg_left (show sin t^2 ≤ 1 by nlinarith [sin_sq_add_cos_sq t])
      (sq_nonneg k)]
  have A := (continuous_primitive (D.intervalIntegrable (μ := volume)) 0).continuousAt (x := π/2)
  have B : Tendsto (p380_l77 (ellipticDensity k) 0) (𝓝[<] 1) (𝓝 (ellipticK k)) := by
    have L : Tendsto arcsin (𝓝[<] 1) (𝓝 (π/2)) := by
      simpa using continuous_arcsin.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := 1) (s := Iio 1))
    apply (A.tendsto.comp L).congr'
    filter_upwards [later (ω := .finite 1) (a := 0) (show (0:ℝ)<1 from one_pos)] with t ht
    have E := elliptic_truncation K (arcsin_nonneg.mpr ht.1.le) (arcsin_lt_pi_div_two.mpr ht.2)
    rw [sin_arcsin (by linarith [ht.1]) (le_of_lt ht.2)] at E
    exact E.symm
  exact ⟨H.1,B⟩

-- 427:56-63 exercise CompleteBlowup | The uniform minorant 1/(π/2−t+δ) gives a logarithm, for every k with 1−k²<δ².
theorem exercise_6_5_3_b : Tendsto ellipticK (𝓝[<] 1) atTop := by
  apply tendsto_atTop.2
  intro M
  let δ := (π/2)/exp M
  have d : 0 < δ := by unfold δ; positivity
  have D (t : ℝ) (ht : t ∈ Icc 0 (π/2)) : 0 < π/2+δ-t := by linarith [ht.2]
  have L : M ≤ ∫ t in (0:ℝ)..(π/2), 1/(π/2+δ-t) := by
    have U (t : ℝ) (ht : t ∈ Ioo 0 (π/2)) :
        HasDerivAt (fun s => -log (π/2+δ-s)) (1/(π/2+δ-t)) t := by
      convert! (((hasDerivAt_id' t).const_sub (π/2+δ)).log (D t (Ioo_subset_Icc_self ht)).ne').neg
        using 1 <;> (try simp only [Pi.pow_apply,Pi.div_apply,Pi.neg_apply,Pi.mul_apply]) <;> ring
    rw [integral_eq_sub_of_hasDerivAt_of_le pi_div_two_pos.le
      ((show ContinuousOn (fun s => π/2+δ-s) (Icc 0 (π/2)) by fun_prop).log
        (fun t ht => (D t ht).ne') |>.neg) U
      ((continuousOn_const.div (by fun_prop) (fun t ht => (D t ht).ne')).intervalIntegrable_of_Icc
        pi_div_two_pos.le)]
    simp only [Pi.neg_apply,sub_zero,add_sub_cancel_left]
    have V := log_le_log pi_div_two_pos (show π/2 ≤ π/2+δ by linarith)
    have W : log δ = log (π/2)-M := by unfold δ; rw [log_div pi_div_two_pos.ne' (exp_pos M).ne',log_exp]
    linarith
  have C : Continuous (fun k : ℝ => 1-k^2) := by fun_prop
  filter_upwards [later (ω := .finite 1) (a := 0) (show (0:ℝ)<1 from one_pos),
    (C.continuousWithinAt (x := 1) (s := Iio 1)).eventually
      (gt_mem_nhds (show 1-(1:ℝ)^2 < δ^2 by nlinarith))] with k hk h
  have K : k^2 < 1 := by nlinarith [hk.1,show k < 1 from hk.2]
  have P (t : ℝ) : 0 < 1-k^2*sin t^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show sin t^2 ≤ 1 by nlinarith [sin_sq_add_cos_sq t]) (sq_nonneg k)]
  apply L.trans
  apply integral_mono_on pi_div_two_pos.le
    ((continuousOn_const.div (by fun_prop) (fun t ht => (D t ht).ne')).intervalIntegrable_of_Icc
      pi_div_two_pos.le)
    ((continuous_const.div (by fun_prop) (fun t => (sqrt_pos.mpr (P t)).ne')).intervalIntegrable _ _)
  intro t ht
  apply one_div_le_one_div_of_le (sqrt_pos.mpr (P t))
  have Q : cos t ^ 2 ≤ (π/2-t)^2 := by
    simpa [sin_pi_div_two_sub] using (Real.sin_sq_le_sq (x := π/2-t))
  exact (sqrt_le_iff.mpr ⟨(D t ht).le,by
    nlinarith [sin_sq_add_cos_sq t,mul_le_mul_of_nonneg_right K.le (sq_nonneg (cos t)),
      mul_nonneg (sub_nonneg.mpr ht.2) d.le]⟩)

-- 422:63-65 claim InvertedLimit | For fixed length and gravity the complete-integral period tends to infinity at the unstable equilibrium.
theorem p422_l63 {R g : ℝ} (r : 0 < R) (u : 0 < g) :
    Tendsto (fun φ => 4*√(R/g)*ellipticK (sin (φ/2))) (𝓝[<] π) atTop := by
  have D : Tendsto (fun φ => sin (φ/2)) (𝓝[<] π) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (show Continuous (fun φ : ℝ => sin (φ/2)) by
      fun_prop).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio π) (a := π)),?_⟩
    filter_upwards [later (ω := .finite π) (a := 0) (show (0:ℝ)<π from pi_pos)] with t ht
    change sin (t/2) < 1
    rw [← sin_pi_div_two]
    have := show t < π from ht.2
    exact strictMonoOn_sin ⟨by linarith [ht.1],by linarith⟩ ⟨by linarith [pi_pos],le_rfl⟩
      (by linarith)
  exact (exercise_6_5_3_b.comp D).const_mul_atTop (by positivity)
abbrev EllipticRoot := @example_6_5_9
abbrev PendulumRoot := @example_6_5_10
abbrev SwingAtBottom := @example_6_5_11_obstruction
abbrev CorrectSwingLimit := @p422_l45_corrected
abbrev PendulumEquilibria := @p422_l57
abbrev LegendreChange := @exercise_6_5_3_a
abbrev CompleteBlowup := @exercise_6_5_3_b
abbrev InvertedLimit := @p422_l63
end
end Zorich.MathematicalAnalysis1.Chapter06

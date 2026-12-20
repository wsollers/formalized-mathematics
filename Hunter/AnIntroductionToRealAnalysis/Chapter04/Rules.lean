import Hunter.AnIntroductionToRealAnalysis.Chapter04.Oscillation
import Hunter.AnIntroductionToRealAnalysis.Chapter04.Approximation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter04

open Filter Set Topology Chapter03

variable {a b c d e : ℝ} {f g : ℝ → ℝ} {A B : Set ℝ}

theorem theorem_4_16 (_hc : c ∈ Ioo a b) (h : DifferentiableAt ℝ f c) :
    ContinuousAt f c := h.continuousAt

abbrev DifferentiabilityImpliesContinuity := @theorem_4_16

theorem p049_l52 :
    (¬ ContinuousAt Real.sign 0 ∧ ¬ DifferentiableAt ℝ Real.sign 0) ∧
    (Continuous (abs : ℝ → ℝ) ∧ ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0) ∧
    (Continuous cubeRoot ∧ ¬ DifferentiableAt ℝ cubeRoot 0) ∧
    (Continuous dampedWave ∧ ¬ DifferentiableAt ℝ dampedWave 0) :=
  ⟨⟨example_3_9.1, example_4_5.2.1⟩, ⟨continuous_abs, example_4_6.2.1⟩,
   ⟨root_continuous, example_4_7.2.1⟩, ⟨example_3_12.2.2, example_4_8.2⟩⟩

abbrev ContinuousButNotDifferentiable := p049_l52

theorem definition_4_17 (f : ℝ → ℝ) (a b : ℝ) :
    ContDiffOn ℝ 1 f (Ioo a b) ↔
      DifferentiableOn ℝ f (Ioo a b) ∧ ContinuousOn (deriv f) (Ioo a b) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  have he : EqOn (derivWithin f (Ioo a b)) (deriv f) (Ioo a b) :=
    fun _ hx => derivWithin_of_isOpen isOpen_Ioo hx
  exact and_congr_right fun _ => ⟨fun h => h.congr he.symm, fun h => h.congr he⟩

abbrev ContinuousFirstDerivative := definition_4_17

theorem p050_l05 (a b : ℝ) : ContDiffOn ℝ 1 (fun x : ℝ => x ^ 2) (Ioo a b) :=
  (contDiff_id.pow 2).contDiffOn

abbrev SquareIsCOne := p050_l05

theorem p050_l07 (h0 : (0 : ℝ) ∈ Ioo a b) :
    DifferentiableOn ℝ ripple (Ioo a b) ∧ ¬ ContDiffOn ℝ 1 ripple (Ioo a b) :=
  ⟨example_4_9.2.2.differentiableOn, fun h => p047_l23.2
    (((definition_4_17 _ _ _).mp h).2.continuousAt (isOpen_Ioo.mem_nhds h0))⟩

abbrev RippleFailsCOne := @p050_l07

theorem p050_l09 (h : ContDiffOn ℝ 1 f (Ioo a b)) (x : ℝ) :
    ContinuousOn (fun t => f t + deriv f t * (x - t)) (Ioo a b) := by
  have hd := ((definition_4_17 _ _ _).mp h).2
  exact h.continuousOn.add (hd.mul (continuousOn_const.sub continuousOn_id))

abbrev TangentValueContinuousInCenter := @p050_l09

theorem theorem_4_18 (_hc : c ∈ Ioo a b)
    (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g c) (k : ℝ) :
    HasDerivAt (fun x => k * f x) (k * deriv f c) c ∧
    HasDerivAt (f + g) (deriv f c + deriv g c) c ∧
    HasDerivAt (f * g) (deriv f c * g c + f c * deriv g c) c ∧
    (g c ≠ 0 → HasDerivAt (f / g) ((deriv f c * g c - f c * deriv g c) / g c ^ 2) c) :=
  ⟨hf.hasDerivAt.const_mul k, hf.hasDerivAt.add hg.hasDerivAt,
    hf.hasDerivAt.mul hg.hasDerivAt, hf.hasDerivAt.div hg.hasDerivAt⟩

abbrev ArithmeticOfDerivatives := @theorem_4_18

theorem p050_l26 (f g : ℝ → ℝ) (c h : ℝ) :
    quotient (f * g) c h = quotient f c h * g (c + h) + f c * quotient g c h := by
  simp only [quotient, Pi.mul_apply, div_eq_mul_inv]
  ring

abbrev ProductIncrementIdentity := p050_l26

theorem example_4_19 (x : ℝ) (n : ℕ) :
    HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x ∧ HasDerivAt id 1 x ∧
    HasDerivAt (fun t : ℝ => t ^ n) (n * x ^ (n - 1)) x := by
  refine ⟨hasDerivAt_const _ _, hasDerivAt_id _, ?_⟩
  induction n with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have hp : HasDerivAt (fun t : ℝ => t ^ (n + 1))
        ((n : ℝ) * x ^ (n - 1) * x + x ^ n * 1) x := by
      simpa only [pow_succ, Pi.mul_def] using ih.mul (hasDerivAt_id' x)
    apply hp.congr_deriv
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      ring

abbrev PowersByProductInduction := example_4_19

theorem p050_l60 (p q : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t => p.eval t) (p.derivative.eval x) x ∧
    (q.eval x ≠ 0 → HasDerivAt (fun t => p.eval t / q.eval t)
      ((p.derivative.eval x * q.eval x - p.eval x * q.derivative.eval x) / q.eval x ^ 2) x) :=
  ⟨p.hasDerivAt x, (p.hasDerivAt x).fun_div (q.hasDerivAt x)⟩

abbrev PolynomialAndRationalDerivatives := p050_l60

theorem theorem_4_20 (_hm : MapsTo f A B) (_hc : c ∈ interior A) (_hy : f c ∈ interior B)
    (hf : DifferentiableAt ℝ f c) (hg : DifferentiableAt ℝ g (f c)) :
    HasDerivAt (g ∘ f) (deriv g (f c) * deriv f c) c :=
  hg.hasDerivAt.comp c hf.hasDerivAt

abbrev InteriorChainRule := @theorem_4_20

theorem p051_l34_counterexample :
    let u := fun t : ℝ => t ^ 2
    let v := fun t : ℝ => 2 * t
    HasDerivAt u 0 0 ∧ HasDerivAt v 2 (u 0) ∧
    ∀ h : ℝ, h ≠ 0 → residual (v ∘ u) 0 (2 * 0) h ≠
      residual u 0 0 h + residual v (u 0) 2 (u h - u 0) := by
  intro u v
  refine ⟨by simpa [u] using example_4_2 0,
    by simpa [v] using (hasDerivAt_id' (u 0)).const_mul (2 : ℝ), ?_⟩
  intro h hh
  simp [residual, u, v]
  <;> nlinarith [sq_pos_of_ne_zero hh]

abbrev UnscaledErrorFails := p051_l34_counterexample

theorem p051_l34_corrected (f g : ℝ → ℝ) (c d e h : ℝ) :
    residual (g ∘ f) c (e * d) h =
      e * residual f c d h + residual g (f c) e (f (c + h) - f c) := by
  simp only [residual, Function.comp_apply, show f c + (f (c + h) - f c) = f (c + h) by ring]
  ring

abbrev ChainErrorIdentity := p051_l34_corrected

theorem p051_l46 (hf : HasDerivAt f d c) (hg : HasDerivAt g e (f c)) :
    Tendsto (fun h => residual g (f c) e (f (c + h) - f c) / h) (𝓝[≠] 0) (𝓝 0) := by
  have h := (p047_l31 _ _ _).mp (hg.comp c hf)
  have h' := h.sub ((p047_l31 _ _ _).mp hf |>.const_mul e)
  simp only [mul_zero, sub_zero] at h'
  exact h'.congr' (Eventually.of_forall fun t => by
    rw [p051_l34_corrected]
    simp only [div_eq_mul_inv]
    ring)

abbrev OuterErrorAfterComposition := @p051_l46

theorem p051_l58 (hf : HasDerivAt f d c) (hg : HasDerivAt g e (f c)) :
    Tendsto (fun h => residual g (f c) e (d * h) / h) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun h => residual g (f c) e (f (c + h) - f c) / h -
      residual g (f c) e (d * h) / h) (𝓝[≠] 0) (𝓝 0) := by
  have hl : HasDerivAt (fun t => f c + d * t) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul d).const_add (f c)
  have he := p051_l46 hl (e := e) (g := g) (by simpa using hg)
  simp only [mul_zero, add_zero, zero_add, add_sub_cancel_left] at he
  exact ⟨he, by simpa only [sub_zero] using (p051_l46 hf hg).sub he⟩

abbrev LinearizedOuterError := @p051_l58

theorem p052_l37_counterexample (d h : ℝ) :
    ¬ (|d| * |h| + (|d| + 1) * |h| < (2 * |d| + 1) * |h|) := by
  exact not_lt.mpr (le_of_eq (by ring))

abbrev StrictRegroupingFails := p052_l37_counterexample

theorem p052_l37_corrected (hf : HasDerivAt f d c) :
    (∀ h : ℝ, |d| * |h| + (|d| + 1) * |h| = (2 * |d| + 1) * |h|) ∧
    ∀ᶠ h in 𝓝[≠] (0 : ℝ), |f (c + h) - f c| < (2 * |d| + 1) * |h| := by
  refine ⟨fun h => by ring, ?_⟩
  have h : |d| < 2 * |d| + 1 := by linarith [abs_nonneg d]
  filter_upwards [(p047_l49 hf).eventually (gt_mem_nhds h), self_mem_nhdsWithin] with x hx hn
  exact (div_lt_iff₀ (abs_pos.mpr (show x ≠ 0 from hn))).mp hx

abbrev StrictIncrementEstimate := @p052_l37_corrected

theorem p052_l45_counterexample :
    let f := fun _ : ℝ => (0 : ℝ)
    HasDerivAt f 0 0 ∧ HasDerivAt (id : ℝ → ℝ) 1 (f 0) ∧
      ∀ ε > (0 : ℝ), ∀ h : ℝ, h ≠ 0 →
        ¬ |residual id (f 0) 1 (f h - f 0)| < ε * |f h - f 0| / (2 * |deriv f 0| + 1) := by
  intro f
  exact ⟨hasDerivAt_const _ _, hasDerivAt_id _, fun _ _ _ _ => by simp [f, residual]⟩

abbrev ZeroInnerIncrementObstruction := p052_l45_counterexample

theorem p052_l45_corrected (hf : HasDerivAt f d c) (hg : HasDerivAt g e (f c))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      |residual g (f c) e (f (c + h) - f c)| ≤ ε * |f (c + h) - f c| / (2 * |d| + 1) ∧
      ε * |f (c + h) - f c| / (2 * |d| + 1) < ε * |h| := by
  have hC : 0 < 2 * |d| + 1 := by positivity
  have ht : Tendsto (fun h => c + h) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa [Pi.add_def] using (continuous_const.add continuous_id : Continuous (fun h : ℝ => c + h)).tendsto 0
  have hi : Tendsto (fun h => f (c + h) - f c) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (hf.continuousAt.tendsto.comp ht).sub (tendsto_const_nhds (x := f c))
  have hb := ((p047_l38 _ _ _).mp hg).bound (div_pos he hC)
  filter_upwards [hi.eventually hb, (p052_l37_corrected hf).2] with h h₁ h₂
  constructor
  · simpa only [Real.norm_eq_abs, div_mul_eq_mul_div] using h₁
  · apply (div_lt_iff₀ hC).mpr
    rw [mul_assoc, mul_comm (|h|)]
    exact mul_lt_mul_of_pos_left h₂ he

abbrev OuterErrorStrictFinalBound := @p052_l45_corrected

theorem example_4_21 (hf : DifferentiableAt ℝ f c) (hne : f c ≠ 0) :
    HasDerivAt (fun x => 1 / f x) (-deriv f c / f c ^ 2) c := by
  simpa using (hasDerivAt_const c (1 : ℝ)).fun_div hf.hasDerivAt hne

abbrev ChainReciprocal := @example_4_21

end Hunter.AnIntroductionToRealAnalysis.Chapter04

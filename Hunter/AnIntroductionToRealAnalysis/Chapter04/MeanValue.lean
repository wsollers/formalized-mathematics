import Hunter.AnIntroductionToRealAnalysis.Chapter04.Extrema
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Data.Rat.Sqrt

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter04

open Set Filter Topology

variable {f g : ℝ → ℝ} {a b c : ℝ}

theorem p055_l06 (a : ℝ) :
    ContinuousOn (id : ℝ → ℝ) (Icc a a) ∧ DifferentiableOn ℝ id (Ioo a a) ∧
    id a = id a ∧ (¬ ∃ c ∈ Ioo a a, deriv (id : ℝ → ℝ) c = 0) ∧
    ¬ ∃ c ∈ Ioo a a, deriv (id : ℝ → ℝ) c = (id a - id a) / (a - a) :=
  ⟨continuousOn_id, differentiable_id.differentiableOn, rfl, by simp, by simp⟩

abbrev SingletonHasNoRollePoint := p055_l06

theorem theorem_4_27 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (he : f a = f b) :
    ∃ c ∈ Ioo a b, HasDerivAt f 0 c := by
  obtain ⟨c, hc, hz⟩ := exists_deriv_eq_zero hab hf he
  exact ⟨c, hc, ((hd c hc).differentiableAt (isOpen_Ioo.mem_nhds hc)).hasDerivAt.congr_deriv hz⟩

abbrev RollesTheorem := @theorem_4_27

theorem p055_l09 (hab : a < b) (hf : ContinuousOn f (Icc a b)) (he : f a = f b) :
    ((∀ x ∈ Icc a b, f x = f a) ∧ ∀ x ∈ Ioo a b, HasDerivAt f 0 x) ∨
      ∃ x ∈ Ioo a b, IsExtrOn f (Icc a b) x := by
  by_cases h : ∀ x ∈ Icc a b, f x = f a
  · left
    refine ⟨h, fun x hx => (hasDerivAt_const x (f a)).congr_of_eventuallyEq ?_⟩
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht using h t ht
  right
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf
  obtain ⟨M, hM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hf
  have hi (x : ℝ) (hx : x ∈ Icc a b) (hn : f x ≠ f a) : x ∈ Ioo a b :=
    ⟨hx.1.lt_of_ne (fun e => hn (congrArg f e.symm)),
      hx.2.lt_of_ne (fun e => hn ((congrArg f e).trans he.symm))⟩
  by_cases hl : f m = f a
  · have hu : f M ≠ f a := fun hu => h fun x hx =>
      le_antisymm ((isMaxOn_iff.mp hmax x hx).trans_eq hu)
        (hl.symm.trans_le (isMinOn_iff.mp hmin x hx))
    exact ⟨M, hi _ hM hu, .inr hmax⟩
  · exact ⟨m, hi _ hm hl, .inl hmin⟩

abbrev RolleExtremumDichotomy := @p055_l09

theorem p055_l18 :
    ∃ u : ℚ → ℚ, ContinuousOn u (Icc 0 1) ∧ DifferentiableOn ℚ u (Ioo 0 1) ∧
      u 0 = u 1 ∧ ∀ x ∈ Ioo (0 : ℚ) 1, deriv u x ≠ 0 := by
  let u (x : ℚ) := x ^ 3 - x
  have hd (x : ℚ) : HasDerivAt u (3 * x ^ 2 - 1) x := by
    simpa [u, Pi.sub_def] using (hasDerivAt_pow 3 x).sub (hasDerivAt_id' x)
  refine ⟨u, fun x _ => (hd x).continuousAt.continuousWithinAt,
    fun x _ => (hd x).differentiableAt.differentiableWithinAt, by norm_num [u], ?_⟩
  intro x _ hz
  rw [(hd x).deriv] at hz
  have hn : ¬ IsSquare (3 : ℚ) := by
    rw [Rat.isSquare_ofNat_iff]
    exact (by decide : Nat.Prime 3).not_isSquare
  exact hn ⟨3 * x, by nlinarith⟩

abbrev RationalRolleFailure := p055_l18

def chordError (f : ℝ → ℝ) (a b x : ℝ) :=
  f x - f a - (f b - f a) / (b - a) * (x - a)

theorem p055_l29 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) :
    ContinuousOn (chordError f a b) (Icc a b) ∧
    chordError f a b a = 0 ∧ chordError f a b b = 0 ∧
    ∀ x ∈ Ioo a b, HasDerivAt (chordError f a b)
      (deriv f x - (f b - f a) / (b - a)) x := by
  refine ⟨(hf.sub continuousOn_const).sub
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)),
    by simp [chordError], by simp [chordError, sub_ne_zero.mpr hab.ne'], ?_⟩
  intro x hx
  have h := ((hd x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  exact ((h.sub_const (f a)).sub (((hasDerivAt_id' x).sub_const a).const_mul
    ((f b - f a) / (b - a)))).congr_deriv (by ring)

abbrev SubtractEndpointChord := @p055_l29

theorem theorem_4_28 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a) := by
  obtain ⟨h, h₁, h₂, h'⟩ := p055_l29 hab hf hd
  obtain ⟨c, hc, he⟩ := theorem_4_27 hab h
    (fun x hx => (h' x hx).differentiableAt.differentiableWithinAt) (h₁.trans h₂.symm)
  exact ⟨c, hc, sub_eq_zero.mp ((h' c hc).unique he)⟩

abbrev MeanValueTheorem := @theorem_4_28

theorem p055_l48 (k x : ℝ) : HasDerivAt (fun _ : ℝ => k) 0 x := hasDerivAt_const _ _

abbrev DerivativeOfConstant := p055_l48

theorem theorem_4_29 (hf : DifferentiableOn ℝ f (Ioo a b))
    (hz : ∀ x ∈ Ioo a b, deriv f x = 0) : ∃ k, ∀ x ∈ Ioo a b, f x = k :=
  isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hf (fun x hx => hz x hx)

abbrev VanishingDerivativeOnInterval := @theorem_4_29

theorem corollary_4_30 (hf : DifferentiableOn ℝ f (Ioo a b))
    (hg : DifferentiableOn ℝ g (Ioo a b)) (he : ∀ x ∈ Ioo a b, deriv f x = deriv g x) :
    ∃ k, ∀ x ∈ Ioo a b, f x = g x + k := by
  obtain ⟨k, hk⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo hf hg
    (fun x hx => he x hx)
  exact ⟨k, fun _ hx => hk hx⟩

abbrev EqualDerivativesDifferByConstant := @corollary_4_30

theorem theorem_4_31 (hd : DifferentiableOn ℝ f (Ioo a b)) :
    (MonotoneOn f (Ioo a b) ↔ ∀ x ∈ Ioo a b, 0 ≤ deriv f x) ∧
    (AntitoneOn f (Ioo a b) ↔ ∀ x ∈ Ioo a b, deriv f x ≤ 0) ∧
    ((∀ x ∈ Ioo a b, 0 < deriv f x) → StrictMonoOn f (Ioo a b)) ∧
    ((∀ x ∈ Ioo a b, deriv f x < 0) → StrictAntiOn f (Ioo a b)) := by
  have cv : Convex ℝ (Ioo a b) := convex_Ioo _ _
  have h := hd.mono (interior_subset (s := Ioo a b))
  refine ⟨⟨fun hm x hx => ?_, fun hp => monotoneOn_of_deriv_nonneg cv hd.continuousOn h
    (fun x hx => hp x (interior_subset hx))⟩,
    ⟨fun hm x hx => ?_, fun hp => antitoneOn_of_deriv_nonpos cv hd.continuousOn h
    (fun x hx => hp x (interior_subset hx))⟩,
    fun hp => strictMonoOn_of_deriv_pos cv hd.continuousOn (fun x hx => hp x (interior_subset hx)),
    fun hp => strictAntiOn_of_deriv_neg cv hd.continuousOn (fun x hx => hp x (interior_subset hx))⟩
  · rw [← derivWithin_of_isOpen isOpen_Ioo hx]
    exact hm.derivWithin_nonneg
  · rw [← derivWithin_of_isOpen isOpen_Ioo hx]
    exact hm.derivWithin_nonpos

abbrev MonotonicityCriteria := @theorem_4_31

theorem p056_l23 (hc : c ∈ Ioo a b) :
    (MonotoneOn f (Ioo a b) → ∀ᶠ h in 𝓝 (0 : ℝ), 0 ≤ quotient f c h) ∧
    (AntitoneOn f (Ioo a b) → ∀ᶠ h in 𝓝 (0 : ℝ), quotient f c h ≤ 0) := by
  have hi : ∀ᶠ h in 𝓝 (0 : ℝ), c + h ∈ Ioo a b := by
    have ht : Tendsto (fun h => c + h) (𝓝 (0 : ℝ)) (𝓝 c) := by
      simpa [Pi.add_def] using (continuous_const.add continuous_id : Continuous (fun h : ℝ => c + h)).tendsto 0
    exact ht.eventually (isOpen_Ioo.mem_nhds hc)
  constructor
  · intro hm
    filter_upwards [hi] with h hh
    rcases le_total 0 h with hp | hn
    · exact div_nonneg (sub_nonneg.mpr (hm hc hh (by linarith))) hp
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm hh hc (by linarith))) hn
  · intro hm
    filter_upwards [hi] with h hh
    rcases le_total 0 h with hp | hn
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm hc hh (by linarith))) hp
    · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm hh hc (by linarith))) hn

abbrev MonotoneIncrementSigns := @p056_l23

end Hunter.AnIntroductionToRealAnalysis.Chapter04

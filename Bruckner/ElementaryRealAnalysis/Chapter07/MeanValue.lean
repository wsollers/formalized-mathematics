import Bruckner.ElementaryRealAnalysis.Chapter07.LocalExtrema
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue

/-! §7.6. Chords, Rolle's theorem, the mean value theorem and Cauchy's
version. The intervals are nondegenerate. No endpoint derivative is used. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology

variable {a b x y : ℝ} {f g : ℝ → ℝ}

theorem p449_l10 (hd : DifferentiableOn ℝ f (Ioo a b)) (hx : x ∈ Ioo a b) :
    (∀ y ∈ Ioo a b, y ≠ x → slope f x y = (f y - f x) / (y - x)) ∧
      Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[≠] x) (𝓝 (deriv f x)) := by
  exact ⟨fun y _ h => (p418_l14 f x y h).1, (p419_l15 _ _ _).mp
    (hd.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt⟩

abbrev ChordsApproximateTheInteriorDerivative := @p449_l10

theorem p449_l15 (M : ℝ) :
    ∃ y : ℝ, 0 < y ∧ M < |slope (fun t : ℝ => t ^ 2) 0 y - deriv (fun t : ℝ => t ^ 2) 0| := by
  obtain ⟨y, hy⟩ := exists_gt (max 0 M)
  obtain ⟨hp, hM⟩ := max_lt_iff.mp hy
  refine ⟨y, hp, ?_⟩
  rw [slope_def_field, (example_7_2 0).1 y hp.ne', (example_7_2 0).2.deriv]
  simpa [abs_of_pos hp] using hM

abbrev DistantSquareSecantsCanMissByArbitrarilyMuch := p449_l15

theorem p450_l13 (h : ∀ t ∈ Icc a b, f t = f a) (hx : x ∈ Ioo a b) :
    HasDerivAt f 0 x := by
  apply (hasDerivAt_const x (f a)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
  exact h t ht

abbrev ConstantIntervalAnyInteriorPointWorks := @p450_l13

theorem theorem_7_19 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (he : f a = f b) :
    ∃ c ∈ Ioo a b, deriv f c = 0 := by
  by_cases h : ∀ t ∈ Icc a b, f t = f a
  · obtain ⟨c, hc⟩ := nonempty_Ioo.mpr hab
    exact ⟨c, hc, (p450_l13 h hc).deriv⟩
  obtain ⟨⟨_, ⟨u, hu, rfl⟩, hmax⟩, ⟨_, ⟨v, hv, rfl⟩, hmin⟩⟩ :=
    Chapter05.theorem_5_50 hab.le hf
  have inside {t : ℝ} (ht : t ∈ Icc a b) (hne : f t ≠ f a) : t ∈ Ioo a b := by
    exact ⟨ht.1.lt_of_ne (fun e => hne (congrArg f e.symm)),
      ht.2.lt_of_ne (fun e => hne ((congrArg f e).trans he.symm))⟩
  have stationary {t : ℝ} (ht : t ∈ Ioo a b) (hh : IsExtrOn f (Icc a b) t) :
      deriv f t = 0 := by
    have hI := Icc_mem_nhds ht.1 ht.2
    exact theorem_7_18 (mem_interior_iff_mem_nhds.mpr hI) (hh.isLocalExtr hI)
      (hd.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt.hasDerivWithinAt
  rcases eq_or_ne (f u) (f a) with hu' | hu'
  · have hv' : f v ≠ f a := by
      intro e
      apply h
      intro t ht
      have hi := mem_image_of_mem f ht
      exact le_antisymm ((hmax hi).trans_eq hu') (e.symm.trans_le (hmin hi))
    have hi := inside hv hv'
    have hm : IsMinOn f (Icc a b) v := fun t ht => hmin (mem_image_of_mem f ht)
    exact ⟨v, hi, stationary hi (Or.inl hm)⟩
  · have hi := inside hu hu'
    have hM : IsMaxOn f (Icc a b) u := fun t ht => hmax (mem_image_of_mem f ht)
    exact ⟨u, hi, stationary hi (Or.inr hM)⟩

abbrev RollesTheorem := @theorem_7_19

theorem p450_l19 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (he : f a = f b) :
    ∃ c ∈ Ioo a b, HasDerivAt f 0 c ∧ slope f a b = 0 := by
  obtain ⟨c, hc, hz⟩ := theorem_7_19 hab hf hd he
  refine ⟨c, hc, (hd.differentiableAt (isOpen_Ioo.mem_nhds hc)).hasDerivAt.congr_deriv hz, ?_⟩
  rw [slope_def_field, he, sub_self, zero_div]

abbrev HorizontalTangentAndEndpointChord := @p450_l19

theorem figure_7_7 (hf : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (he : f a = f b) (hax : a < x) (hxy : x < y) (hyb : y < b)
    (hx : f a < f x) (hy : f y < f a) :
    ∃ c₁ ∈ Ioo a b, ∃ c₂ ∈ Ioo a b, c₁ < c₂ ∧
      HasDerivAt f 0 c₁ ∧ HasDerivAt f 0 c₂ ∧ slope f a b = 0 := by
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Ioo' hxy.le
    (hf.mono (Icc_subset_Icc hax.le hyb.le)) (show f a ∈ Ioo (f y) (f x) from ⟨hy, hx⟩)
  have hat := hax.trans ht.1
  have htb := ht.2.trans hyb
  obtain ⟨c₁, h₁, hd₁, _⟩ := p450_l19 hat (hf.mono (Icc_subset_Icc le_rfl htb.le))
    (hd.mono (Ioo_subset_Ioo le_rfl htb.le)) ht'.symm
  obtain ⟨c₂, h₂, hd₂, _⟩ := p450_l19 htb (hf.mono (Icc_subset_Icc hat.le le_rfl))
    (hd.mono (Ioo_subset_Ioo hat.le le_rfl)) (ht'.trans he)
  exact ⟨c₁, ⟨h₁.1, h₁.2.trans htb⟩, c₂, ⟨hat.trans h₂.1, h₂.2⟩, h₁.2.trans h₂.1,
    hd₁, hd₂, by rw [slope_def_field, he, sub_self, zero_div]⟩

abbrev CrossingTheHorizontalChordGivesTwoRollePoints := @figure_7_7

theorem p452_l19 (f : ℝ → ℝ) (hab : a < b) :
    let m := (f b - f a) / (b - a)
    let L := fun x => f a + m * (x - a)
    L a = f a ∧ L b = f b ∧ ∀ x, HasDerivAt L m x := by
  dsimp only
  refine ⟨by simp, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne'), add_comm, sub_add_cancel]
  · intro x
    simpa only [mul_one] using
      (((hasDerivAt_id' x).sub_const a).const_mul ((f b - f a) / (b - a))).const_add (f a)

abbrev InterpolatingChordAndItsDerivative := @p452_l19

theorem theorem_7_20 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a) := by
  let m := (f b - f a) / (b - a)
  let L := fun x => f a + m * (x - a)
  obtain ⟨ha, hb, hL⟩ := p452_l19 f hab
  have hLd : Differentiable ℝ L := fun x => (hL x).differentiableAt
  have he : (f - L) a = (f - L) b := by
    change f a - L a = f b - L b
    exact (sub_eq_zero.mpr ha.symm).trans (sub_eq_zero.mpr hb.symm).symm
  obtain ⟨c, hc, hz⟩ := theorem_7_19 hab (hf.sub hLd.continuous.continuousOn)
    (hd.sub hLd.differentiableOn) he
  have h := (hd.differentiableAt (isOpen_Ioo.mem_nhds hc)).hasDerivAt.sub (hL c)
  exact ⟨c, hc, sub_eq_zero.mp (h.deriv.symm.trans hz)⟩

abbrev MeanValueTheorem := @theorem_7_20

theorem p452_l08 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, HasDerivAt f (slope f a b) c := by
  obtain ⟨c, hc, he⟩ := theorem_7_20 hab hf hd
  rw [slope_def_field, ← he]
  exact ⟨c, hc, (hd.differentiableAt (isOpen_Ioo.mem_nhds hc)).hasDerivAt⟩

abbrev InteriorTangentParallelToEndpointChord := @p452_l08

theorem figure_7_8 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hfall : f b < f a) :
    let m := slope f a b
    ∃ c ∈ Ioo a b, HasDerivAt f m c ∧ m < 0 ∧
      ∀ t : ℝ, (f c + m * (t - c)) - (f a + m * (t - a)) = f c - (f a + m * (c - a)) := by
  obtain ⟨c, hc, h⟩ := p452_l08 hab hf hd
  refine ⟨c, hc, h, ?_, fun t => ?_⟩
  · rw [slope_def_field]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hfall) (sub_pos.mpr hab)
  · ring

abbrev FallingChordAndTangentHaveConstantVerticalSeparation := @figure_7_8

theorem p449_l16 (hf : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hne : y ≠ x) :
    ∃ c ∈ uIoo x y, HasDerivAt f ((f y - f x) / (y - x)) c := by
  rw [← slope_def_field f x y]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [uIoo_of_gt h, slope_comm]
    exact p452_l08 h (hf.mono (Icc_subset_Icc hy.1.le hx.2.le))
      (hd.mono (Ioo_subset_Ioo hy.1.le hx.2.le))
  · rw [uIoo_of_lt h]
    exact p452_l08 h (hf.mono (Icc_subset_Icc hx.1.le hy.2.le))
      (hd.mono (Ioo_subset_Ioo hx.1.le hy.2.le))

abbrev InteriorSecantRealizedStrictlyBetweenItsEnds := @p449_l16

theorem theorem_7_21 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hg : ContinuousOn g (Icc a b))
    (hg' : DifferentiableOn ℝ g (Ioo a b)) :
    ∃ c ∈ Ioo a b, (f b - f a) * deriv g c = (g b - g a) * deriv f c := by
  let φ := fun x => (f b - f a) * g x - (g b - g a) * f x
  have hc : ContinuousOn φ (Icc a b) :=
    (continuousOn_const.mul hg).sub (continuousOn_const.mul hf)
  have hφ (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt φ ((f b - f a) * deriv g x - (g b - g a) * deriv f x) x :=
    ((hg'.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt.const_mul _).sub
      ((hd.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt.const_mul _)
  have he : φ a = φ b := by
    calc
      φ a = f b * g a - f a * g b := by unfold φ; ring
      _ = φ b := by unfold φ; ring
  obtain ⟨c, hci, hz⟩ := theorem_7_19 hab hc
    (fun x hx => (hφ x hx).differentiableAt.differentiableWithinAt) he
  exact ⟨c, hci, sub_eq_zero.mp ((hφ c hci).deriv.symm.trans hz)⟩

abbrev CauchyMeanValueTheorem := @theorem_7_21

end Bruckner.ElementaryRealAnalysis.Chapter07

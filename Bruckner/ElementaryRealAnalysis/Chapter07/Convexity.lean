import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.NormNum

/-! §7.10. The four chord conditions and the geometry of (13) and (14).
The interval is part of each Mathlib predicate. In the strict conditions the
endpoints must be distinct; otherwise even the midpoint gives equality. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set

variable {I : Set ℝ} {f : ℝ → ℝ} {x y z : ℝ}

abbrev definition_7_33 (I : Set ℝ) (f : ℝ → ℝ) := ConvexOn ℝ I f
abbrev ConvexOnInterval := definition_7_33

abbrev definition_7_33_concave (I : Set ℝ) (f : ℝ → ℝ) := ConcaveOn ℝ I f
abbrev ConcaveOnInterval := definition_7_33_concave

abbrev definition_7_33_strict_convex (I : Set ℝ) (f : ℝ → ℝ) := StrictConvexOn ℝ I f
abbrev StrictlyConvexOnInterval := definition_7_33_strict_convex

abbrev definition_7_33_strict_concave (I : Set ℝ) (f : ℝ → ℝ) := StrictConcaveOn ℝ I f
abbrev StrictlyConcaveOnInterval := definition_7_33_strict_concave

theorem equation_7_13 (hI : I.OrdConnected) (f : ℝ → ℝ) :
    ConvexOn ℝ I f ↔ ∀ x ∈ I, ∀ y ∈ I, ∀ α ∈ Icc (0 : ℝ) 1,
      f (α * x + (1 - α) * y) ≤ α * f x + (1 - α) * f y := by
  constructor
  · exact fun hf _ hx _ hy _ hα => hf.2 hx hy hα.1 (sub_nonneg.mpr hα.2) (by ring)
  · intro h
    refine ⟨hI.convex, ?_⟩
    intro x hx y hy a b ha hb hab
    rw [show b = 1 - a by linarith]
    exact h x hx y hy a ⟨ha, by linarith⟩

abbrev ConvexIffBelowEveryChord := @equation_7_13

theorem equation_7_13_concave (hI : I.OrdConnected) (f : ℝ → ℝ) :
    ConcaveOn ℝ I f ↔ ∀ x ∈ I, ∀ y ∈ I, ∀ α ∈ Icc (0 : ℝ) 1,
      α * f x + (1 - α) * f y ≤ f (α * x + (1 - α) * y) := by
  rw [← neg_convexOn_iff, equation_7_13 hI]
  simp only [Pi.neg_apply, mul_neg, ← neg_add, neg_le_neg_iff]

abbrev ConcaveIffAboveEveryChord := @equation_7_13_concave

theorem p471_l12_obstruction (f : ℝ → ℝ) (x α : ℝ) :
    f (α * x + (1 - α) * x) = α * f x + (1 - α) * f x := by
  rw [show α * x + (1 - α) * x = x by ring]
  ring

abbrev ARepeatedEndpointAlwaysGivesEquality := p471_l12_obstruction

theorem p471_l12_strict_convex (hI : I.OrdConnected) (f : ℝ → ℝ) :
    StrictConvexOn ℝ I f ↔ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∀ α ∈ Ioo (0 : ℝ) 1,
      f (α * x + (1 - α) * y) < α * f x + (1 - α) * f y := by
  constructor
  · exact fun hf _ hx _ hy hxy _ hα => hf.2 hx hy hxy hα.1 (sub_pos.mpr hα.2) (by ring)
  · intro h
    refine ⟨hI.convex, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    rw [show b = 1 - a by linarith]
    exact h x hx y hy hxy a ⟨ha, by linarith⟩

abbrev StrictConvexityByDistinctChordEndpoints := @p471_l12_strict_convex

theorem p471_l12_strict_concave (hI : I.OrdConnected) (f : ℝ → ℝ) :
    StrictConcaveOn ℝ I f ↔ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∀ α ∈ Ioo (0 : ℝ) 1,
      α * f x + (1 - α) * f y < f (α * x + (1 - α) * y) := by
  rw [← neg_strictConvexOn_iff, p471_l12_strict_convex hI]
  simp only [Pi.neg_apply, mul_neg, ← neg_add, neg_lt_neg_iff]

abbrev StrictConcavityByDistinctChordEndpoints := @p471_l12_strict_concave

theorem p471_l13 :
    ConvexOn ℝ univ (abs : ℝ → ℝ) ∧ ¬ StrictConvexOn ℝ univ (abs : ℝ → ℝ) ∧
      ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  refine ⟨?_, ?_, example_7_4.2.2⟩
  · exact (convexOn_univ_norm (E := ℝ)).congr (fun x _ => Real.norm_eq_abs x)
  · intro hs
    have h := (p471_l12_strict_convex hs.1.ordConnected _).mp hs 0 (mem_univ _) 2
      (mem_univ _) (by norm_num) (1 / 2) (by constructor <;> norm_num)
    norm_num at h

abbrev AbsoluteValueConvexButNeitherStrictNorSmoothAtZero := p471_l13

theorem p471_l14 (hf : StrictConvexOn ℝ I f) (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) :
    ¬ ∀ α ∈ Icc (0 : ℝ) 1, f (α * x + (1 - α) * y) = α * f x + (1 - α) * f y := by
  intro h
  exact ((p471_l12_strict_convex hf.1.ordConnected f).mp hf x hx y hy hxy (1 / 2)
    (by constructor <;> norm_num)).ne (h (1 / 2) (by constructor <;> norm_num))

abbrev StrictlyConvexGraphContainsNoNontrivialSegment := @p471_l14

noncomputable def p471_l21 (f : ℝ → ℝ) (x y t : ℝ) : ℝ := f x + slope f x y * (t - x)
noncomputable abbrev InterpolatingChord := p471_l21

theorem p471_l22 (f : ℝ → ℝ) (hxy : x < y) (α : ℝ) :
    InterpolatingChord f x y (α * x + (1 - α) * y) = α * f x + (1 - α) * f y := by
  have e := (p418_l14 f x y hxy.ne').2
  unfold InterpolatingChord p471_l21
  calc
    _ = α * f x + (1 - α) * (f x + slope f x y * (y - x)) := by ring
    _ = _ := by rw [e]

abbrev ChordInterpolatesAffineWeights := @p471_l22

theorem p471_l24 (hf : ConvexOn ℝ I f) (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) :
    (∀ z ∈ Icc x y, f z ≤ InterpolatingChord f x y z) ∧
      InterpolatingChord f x y x = f x ∧ InterpolatingChord f x y y = f y := by
  refine ⟨?_, by simp [InterpolatingChord, p471_l21], (p418_l14 f x y hxy.ne').2⟩
  intro z hz
  rw [← segment_eq_Icc hxy.le] at hz
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [smul_eq_mul, smul_eq_mul, show b = 1 - a by linarith, p471_l22 f hxy]
  exact (equation_7_13 hf.1.ordConnected f).mp hf x hx y hy a ⟨ha, by linarith⟩

abbrev GraphBelowChordWithEqualityAtEndpoints := @p471_l24

private theorem chord_slope (f : ℝ → ℝ) (x y : ℝ) {u v : ℝ} (huv : u < v) :
    slope (InterpolatingChord f x y) u v = slope f x y := by
  rw [slope_def_field, div_eq_iff (sub_ne_zero.mpr huv.ne')]
  unfold InterpolatingChord p471_l21
  ring

theorem equation_7_14 (hf : ConvexOn ℝ I f) (hx : x ∈ I) (hy : y ∈ I)
    (hxz : x < z) (hzy : z < y) :
    let M := InterpolatingChord f x y
    slope f x z ≤ slope M x z ∧ slope M x z = slope M z y ∧ slope M z y ≤ slope f z y := by
  intro M
  obtain ⟨h, hl, hr⟩ := p471_l24 hf hx hy (hxz.trans hzy)
  have hz : f z ≤ M z := h z ⟨hxz.le, hzy.le⟩
  refine ⟨?_, (chord_slope f x y hxz).trans (chord_slope f x y hzy).symm, ?_⟩
  · rw [slope_def_field, slope_def_field, show M x = f x from hl]
    exact div_le_div_of_nonneg_right (sub_le_sub hz le_rfl) (sub_nonneg.mpr hxz.le)
  · rw [slope_def_field, slope_def_field, show M y = f y from hr]
    exact div_le_div_of_nonneg_right (sub_le_sub le_rfl hz) (sub_nonneg.mpr hzy.le)

abbrev ComparisonWithBothPartsOfTheChord := @equation_7_14

theorem figure_7_11 (hf : ConvexOn ℝ I f) (hx : x ∈ I) (hy : y ∈ I)
    (hxz : x < z) (hzy : z < y) :
    f z ≤ InterpolatingChord f x y z ∧ slope f x z ≤ slope f x y ∧ slope f x y ≤ slope f z y := by
  obtain ⟨hl, _, hr⟩ := equation_7_14 hf hx hy hxz hzy
  exact ⟨(p471_l24 hf hx hy (hxz.trans hzy)).1 z ⟨hxz.le, hzy.le⟩,
    hl.trans_eq (chord_slope f x y hxz), (chord_slope f x y hzy).symm.trans_le hr⟩

abbrev WholeChordSlopeBetweenTheTwoSecants := @figure_7_11

end Bruckner.ElementaryRealAnalysis.Chapter07

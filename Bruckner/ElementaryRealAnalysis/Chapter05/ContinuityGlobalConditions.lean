import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityInterior
import Mathlib.Topology.MetricSpace.Bounded

/-! §5.4.4. Exercises 5.4.26–28. The center is arbitrary and fixed. In each
test the implication must hold for **all** arguments after the radii have
been chosen. The conditions are written in their original quantifier order. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

private noncomputable def gapAt (x y : ℝ) : ℝ := if y = x then 0 else 1

private theorem gapAt_small (x y : ℝ) : |gapAt x y - gapAt x x| < 2 := by
  by_cases h : y = x <;> norm_num [gapAt, h]

private theorem gapAt_near (x y : ℝ) (h : |gapAt x y - gapAt x x| < 1) : y = x := by
  by_contra hn
  simp [gapAt, hn] at h

private theorem discontinuous_gap {x : ℝ} {f : ℝ → ℝ}
    (h : ∀ y, y ≠ x → 1 ≤ |f y - f x|) : ¬ ContinuousAt f x := by
  intro hc
  obtain ⟨δ, hδ, hd⟩ := (p332_l05 f x).mp hc 1 one_pos
  have he : x + δ / 2 ≠ x := by linarith
  apply (h _ he).not_gt
  apply hd
  rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

private theorem gapAt_discontinuous (x : ℝ) : ¬ ContinuousAt (gapAt x) x := by
  apply discontinuous_gap
  intro y hy
  simp [gapAt, hy]

theorem exercise_5_4_26_a (f : ℝ → ℝ) (x : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |y - x| < δ → |f y - f x| < ε) ↔ ContinuousAt f x := by
  exact (p332_l05 f x).symm

abbrev OrdinaryErrorControlCharacterizesContinuity := exercise_5_4_26_a

theorem exercise_5_4_26_b (x : ℝ) :
    let P := fun f : ℝ → ℝ => ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |f y - f x| < δ → |y - x| < ε
    (∃ f, P f ∧ ¬ ContinuousAt f x) ∧ (∃ f, ContinuousAt f x ∧ ¬ P f) := by
  refine ⟨⟨gapAt x, ?_, gapAt_discontinuous x⟩, ⟨fun _ => 0, continuousAt_const, ?_⟩⟩
  · intro ε hε
    refine ⟨1, one_pos, fun y hy => ?_⟩
    simpa only [gapAt_near x y hy, sub_self, abs_zero] using hε
  · intro h
    obtain ⟨δ, hδ, hd⟩ := h 1 one_pos
    have he := hd (x + 1) (by simpa using hδ)
    simp at he

abbrev ReverseErrorControlIndependentOfContinuity := exercise_5_4_26_b

theorem exercise_5_4_26_c (x : ℝ) :
    let P := fun f : ℝ → ℝ => ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |y - x| < ε → |f y - f x| < δ
    (∃ f, P f ∧ ¬ ContinuousAt f x) ∧ (∃ f, ContinuousAt f x ∧ ¬ P f) := by
  let g := fun y : ℝ => 1 / (y - (x + 1))
  refine ⟨⟨gapAt x, fun _ _ => ⟨2, by norm_num, fun y _ => gapAt_small x y⟩,
    gapAt_discontinuous x⟩, ⟨g, ?_, ?_⟩⟩
  · have hu : ContinuousAt (fun _ : ℝ => (1 : ℝ)) x := continuousAt_const
    have hv : ContinuousAt (fun y : ℝ => y - (x + 1)) x :=
      continuousAt_id.sub continuousAt_const
    exact hu.div hv (show x - (x + 1) ≠ 0 by linarith)
  · intro h
    obtain ⟨δ, hδ, hd⟩ := h 2 (by norm_num)
    let r := 1 / (δ + 1)
    have hr : 0 < r := one_div_pos.mpr (by linarith)
    have hr' : r < 1 := (div_lt_iff₀ (by linarith : 0 < δ + 1)).mpr (by linarith)
    have hy : |x + 1 + r - x| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hx : g x = -1 := by
      dsimp [g]
      rw [show x - (x + 1) = -1 by ring]
      norm_num
    have hgy : g (x + 1 + r) = δ + 1 := by
      dsimp [g]
      rw [add_sub_cancel_left]
      exact one_div_one_div _
    have he := hd (x + 1 + r) hy
    rw [hgy, hx] at he
    linarith only [(abs_lt.mp he).2]

abbrev BoundedImagesIndependentOfPointContinuity := exercise_5_4_26_c

theorem exercise_5_4_26_d (x : ℝ) :
    let P := fun f : ℝ → ℝ => ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |f y - f x| < ε → |y - x| < δ
    (∃ f, P f ∧ ¬ ContinuousAt f x) ∧ (∃ f, ContinuousAt f x ∧ ¬ P f) := by
  let g := fun y : ℝ => if y = x then (0 : ℝ) else 1 + |y - x|
  have he : ∀ y, y ≠ x → |g y - g x| = 1 + |y - x| := by
    intro y hy
    simp only [g, if_neg hy, if_pos rfl, sub_zero]
    exact abs_of_pos (by positivity)
  refine ⟨⟨g, ?_, discontinuous_gap ?_⟩, ⟨fun _ => 0, continuousAt_const, ?_⟩⟩
  · intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro y hy
    by_cases h : y = x
    · simpa [h] using hε
    · rw [he y h] at hy
      linarith
  · intro y hy
    rw [he y hy]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · intro h
    obtain ⟨δ, hδ, hd⟩ := h 1 one_pos
    have hu := hd (x + δ) (by norm_num)
    rw [add_sub_cancel_left, abs_of_pos hδ] at hu
    exact (lt_irrefl _ hu)

abbrev BoundedPreimagesIndependentOfPointContinuity := exercise_5_4_26_d

theorem exercise_5_4_27_a (x : ℝ) :
    let P := fun f : ℝ → ℝ => ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∀ y : ℝ, |y - x| < δ → |f y - f x| < ε
    (∃ f, P f ∧ ¬ ContinuousAt f x) ∧ (∃ f, ContinuousAt f x ∧ ¬ P f) := by
  refine ⟨⟨gapAt x, ⟨2, by norm_num, fun _ _ y _ => gapAt_small x y⟩,
    gapAt_discontinuous x⟩, ⟨id, continuousAt_id, ?_⟩⟩
  rintro ⟨ε, hε, h⟩
  have he := h (ε + 1) (by linarith) (x + ε)
    (by rw [add_sub_cancel_left, abs_of_pos hε]; linarith)
  simpa only [id_eq, add_sub_cancel_left, abs_of_pos hε, lt_self_iff_false] using he

abbrev GlobalBoundIndependentOfPointContinuity := exercise_5_4_27_a

private theorem noUniformInputBound (f : ℝ → ℝ) (x : ℝ) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∀ y : ℝ, |f y - f x| < δ → |y - x| < ε := by
  rintro ⟨ε, hε, h⟩
  have he := h (|f (x + ε) - f x| + 1) (by positivity) (x + ε) (lt_add_one _)
  rw [add_sub_cancel_left, abs_of_pos hε] at he
  exact lt_irrefl _ he

theorem exercise_5_4_27_b (x : ℝ) :
    let P := fun f : ℝ → ℝ => ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∀ y : ℝ, |f y - f x| < δ → |y - x| < ε
    (∀ f, P f → ContinuousAt f x) ∧ (∃ f, ContinuousAt f x ∧ ¬ P f) := by
  exact ⟨fun f h => (noUniformInputBound f x h).elim,
    ⟨id, continuousAt_id, noUniformInputBound id x⟩⟩

abbrev ImpossibleInputBoundImpliesContinuityVacuously := exercise_5_4_27_b

theorem exercise_5_4_27_c (x : ℝ) :
    let P := fun f : ℝ → ℝ => ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∀ y : ℝ, |y - x| < ε → |f y - f x| < δ
    (∀ f, P f → ContinuousAt f x) ∧ (∃ f, ContinuousAt f x ∧ ¬ P f) := by
  refine ⟨?_, ⟨id, continuousAt_id, ?_⟩⟩
  · rintro f ⟨ε, hε, h⟩
    exact (p332_l05 f x).mpr fun δ hδ => ⟨ε, hε, h δ hδ⟩
  · rintro ⟨ε, hε, h⟩
    have he := h (ε / 2) (half_pos hε) (x + ε / 2)
      (by rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
    simpa only [id_eq, add_sub_cancel_left, abs_of_pos (half_pos hε), lt_self_iff_false] using he

abbrev FixedInputRadiusStrictlyStrongerThanContinuity := exercise_5_4_27_c

theorem exercise_5_4_27_d (x : ℝ) :
    let P := fun f : ℝ → ℝ => ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∀ y : ℝ, |f y - f x| < ε → |y - x| < δ
    (∃ f, P f ∧ ¬ ContinuousAt f x) ∧ (∃ f, ContinuousAt f x ∧ ¬ P f) := by
  refine ⟨⟨gapAt x, ⟨1, one_pos, ?_⟩, gapAt_discontinuous x⟩,
    ⟨fun _ => 0, continuousAt_const, ?_⟩⟩
  · intro δ hδ y hy
    simpa only [gapAt_near x y hy, sub_self, abs_zero] using hδ
  · rintro ⟨ε, hε, h⟩
    have he := h 1 one_pos (x + 1) (by simpa using hε)
    simp at he

abbrev IsolatedOutputIndependentOfContinuity := exercise_5_4_27_d

/-! The eight classes of Exercise 5.4.28, in order. -/

theorem exercise_5_4_28_a (f : ℝ → ℝ) (x : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |y - x| < δ → |f y - f x| < ε) ↔ ContinuousAt f x := by
  exact exercise_5_4_26_a f x

abbrev FirstRadiusClassContinuousAtCenter := exercise_5_4_28_a

private theorem gapOutside (f : ℝ → ℝ) (x : ℝ) (U : Set ℝ) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ y, |f y - f x| < δ → y ∈ U) ↔ f x ∉ closure (f '' Uᶜ) := by
  constructor
  · rintro ⟨δ, hδ, h⟩ hc
    obtain ⟨_, ⟨y, hy, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hc δ hδ
    rw [dist_comm, Real.dist_eq] at hd
    exact hy (h y hd)
  · intro hc
    have ho : IsOpen (closure (f '' Uᶜ))ᶜ := isClosed_closure.isOpen_compl
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp ho (f x) hc
    refine ⟨δ, hδ, ?_⟩
    intro y hy
    by_contra hn
    have hd : f y ∈ Metric.ball (f x) δ := by rwa [Metric.mem_ball, Real.dist_eq]
    exact hsub hd (subset_closure ⟨y, hn, rfl⟩)

/-- No values from outside any neighborhood of the center can approach its value. -/
theorem exercise_5_4_28_b (f : ℝ → ℝ) (x : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |f y - f x| < δ → |y - x| < ε) ↔
    ∀ U ∈ 𝓝 x, f x ∉ closure (f '' Uᶜ) := by
  constructor
  · intro h U hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    apply (gapOutside f x U).mp
    refine ⟨δ, hδ, fun y hy => hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact hd y hy
  · intro h ε hε
    obtain ⟨δ, hδ, hd⟩ := (gapOutside f x _).mpr (h _ (Metric.ball_mem_nhds x hε))
    exact ⟨δ, hδ, fun y hy => by simpa only [Metric.mem_ball, Real.dist_eq] using hd y hy⟩

abbrev SecondRadiusClassSeparatesEveryExterior := exercise_5_4_28_b

theorem exercise_5_4_28_c (f : ℝ → ℝ) (x : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |y - x| < ε → |f y - f x| < δ) ↔
    ∀ S : Set ℝ, Bornology.IsBounded S → Bornology.IsBounded (f '' S) := by
  constructor
  · intro h S hS
    obtain ⟨ε, hε, hsub⟩ := hS.subset_ball_lt 0 x
    obtain ⟨δ, _, hd⟩ := h ε hε
    apply (Metric.isBounded_ball (x := f x) (r := δ)).subset
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact hd y (by simpa only [Metric.mem_ball, Real.dist_eq] using hsub hy)
  · intro h ε _
    obtain ⟨δ, hδ, hsub⟩ := (h (Metric.ball x ε) Metric.isBounded_ball).subset_ball_lt 0 (f x)
    refine ⟨δ, hδ, ?_⟩
    intro y hy
    have hm : y ∈ Metric.ball x ε := by rwa [Metric.mem_ball, Real.dist_eq]
    simpa only [Metric.mem_ball, Real.dist_eq] using hsub (mem_image_of_mem f hm)

abbrev ThirdRadiusClassMapsBoundedSetsToBoundedSets := exercise_5_4_28_c

theorem exercise_5_4_28_d (f : ℝ → ℝ) (x : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |f y - f x| < ε → |y - x| < δ) ↔
    ∀ S : Set ℝ, Bornology.IsBounded S → Bornology.IsBounded (f ⁻¹' S) := by
  constructor
  · intro h S hS
    obtain ⟨ε, hε, hsub⟩ := hS.subset_ball_lt 0 (f x)
    obtain ⟨δ, _, hd⟩ := h ε hε
    apply (Metric.isBounded_ball (x := x) (r := δ)).subset
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq]
    exact hd y (by simpa only [Metric.mem_ball, Real.dist_eq] using hsub (show f y ∈ S from hy))
  · intro h ε _
    obtain ⟨δ, hδ, hsub⟩ := (h (Metric.ball (f x) ε) Metric.isBounded_ball).subset_ball_lt 0 x
    refine ⟨δ, hδ, ?_⟩
    intro y hy
    have hm : f y ∈ Metric.ball (f x) ε := by rwa [Metric.mem_ball, Real.dist_eq]
    simpa only [Metric.mem_ball, Real.dist_eq] using hsub (show y ∈ f ⁻¹' Metric.ball (f x) ε from hm)

abbrev FourthRadiusClassHasBoundedPreimagesOfBoundedSets := exercise_5_4_28_d

theorem exercise_5_4_28_e (f : ℝ → ℝ) (x : ℝ) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∀ y : ℝ, |y - x| < δ → |f y - f x| < ε) ↔ Bornology.IsBounded (range f) := by
  constructor
  · rintro ⟨ε, _, h⟩
    apply (Metric.isBounded_ball (x := f x) (r := ε)).subset
    rintro _ ⟨y, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact h (|y - x| + 1) (by positivity) y (lt_add_one _)
  · intro h
    obtain ⟨ε, hε, hsub⟩ := h.subset_ball_lt 0 (f x)
    refine ⟨ε, hε, fun _ _ y _ => ?_⟩
    simpa only [Metric.mem_ball, Real.dist_eq] using hsub (mem_range_self y)

abbrev FifthRadiusClassHasBoundedRange := exercise_5_4_28_e

theorem exercise_5_4_28_f (f : ℝ → ℝ) (x : ℝ) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∀ y : ℝ, |f y - f x| < δ → |y - x| < ε) ↔ False := by
  exact iff_false_intro (noUniformInputBound f x)

abbrev SixthRadiusClassIsEmpty := exercise_5_4_28_f

theorem exercise_5_4_28_g (f : ℝ → ℝ) (x : ℝ) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∀ y : ℝ, |y - x| < ε → |f y - f x| < δ) ↔
    ∀ᶠ y in 𝓝 x, f y = f x := by
  constructor
  · rintro ⟨ε, hε, h⟩
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    by_contra hn
    exact lt_irrefl _ (h _ (abs_pos.mpr (sub_ne_zero.mpr hn)) y hy)
  · intro h
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (show {y | f y = f x} ∈ 𝓝 x from h)
    refine ⟨ε, hε, ?_⟩
    intro δ hδ y hy
    have he : f y = f x := hsub (show y ∈ Metric.ball x ε by rwa [Metric.mem_ball, Real.dist_eq])
    simpa only [he, sub_self, abs_zero] using hδ

abbrev SeventhRadiusClassConstantNearCenter := exercise_5_4_28_g

theorem exercise_5_4_28_h (f : ℝ → ℝ) (x : ℝ) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∀ y : ℝ, |f y - f x| < ε → |y - x| < δ) ↔
    f x ∉ closure (f '' ({x} : Set ℝ)ᶜ) := by
  rw [← gapOutside]
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, ?_⟩
    intro y hy
    change y = x
    by_contra hn
    exact lt_irrefl _ (h _ (abs_pos.mpr (sub_ne_zero.mpr hn)) y hy)
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, ?_⟩
    intro δ hδ y hy
    have he : y = x := h y hy
    simpa only [he, sub_self, abs_zero] using hδ

abbrev EighthRadiusClassSeparatesCenterFromAllOtherArguments := exercise_5_4_28_h

end Bruckner.ElementaryRealAnalysis.Chapter05

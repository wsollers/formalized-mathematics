import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.SideLimits
import Mathlib.NumberTheory.Real.Irrational

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

open scoped Classical

noncomputable def example_4_27 (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if Irrational x then 0 else g x
noncomputable abbrev RationalRestrictionExtendedByZero := @example_4_27

theorem helper_no_side {x : ℝ} {g : ℝ → ℝ} (hg : ContinuousAt g x) (hn : g x ≠ 0)
    {l : Filter ℝ} (hl : l ≤ 𝓝 x) (hi : ∃ᶠ y in l, Irrational y)
    (hr : ∃ᶠ y in l, ¬Irrational y) : ¬∃ q, Tendsto (example_4_27 g) l (𝓝 q) := by
  rintro ⟨q, hq⟩
  have e : q = 0 := tendsto_nhds_unique_of_frequently_eq hq tendsto_const_nhds
    (hi.mono fun y hy => if_pos hy)
  have e' : q = g x := tendsto_nhds_unique_of_frequently_eq hq (hg.tendsto.mono_left hl)
    (hr.mono fun y hy => if_neg hy)
  exact hn (e'.symm.trans e)
abbrev DenseBranchesForceDistinctLimits := @helper_no_side

theorem helper_no_sides {x : ℝ} {g : ℝ → ℝ} (hg : ContinuousAt g x) (hn : g x ≠ 0) :
    (¬∃ q, Tendsto (example_4_27 g) (𝓝[<] x) (𝓝 q)) ∧
    (¬∃ q, Tendsto (example_4_27 g) (𝓝[>] x) (𝓝 q)) := by
  constructor
  · apply helper_no_side hg hn nhdsWithin_le_nhds
    · apply (nhdsLT_basis x).frequently_iff.mpr
      intro a ha
      obtain ⟨y, hy, h, k⟩ := exists_irrational_btwn ha
      exact ⟨y, ⟨h,k⟩, hy⟩
    apply (nhdsLT_basis x).frequently_iff.mpr
    intro a ha
    obtain ⟨y, h, k⟩ := exists_rat_btwn ha
    exact ⟨y, ⟨h,k⟩, y.not_irrational⟩
  apply helper_no_side hg hn nhdsWithin_le_nhds
  · apply (nhdsGT_basis x).frequently_iff.mpr
    intro a ha
    obtain ⟨y, hy, h, k⟩ := exists_irrational_btwn ha
    exact ⟨y, ⟨h,k⟩, hy⟩
  apply (nhdsGT_basis x).frequently_iff.mpr
  intro a ha
  obtain ⟨y, h, k⟩ := exists_rat_btwn ha
  exact ⟨y, ⟨h,k⟩, y.not_irrational⟩
abbrev NeitherSideLimitForDistinctDenseBranches := @helper_no_sides

theorem helper_second {x : ℝ} {f : ℝ → ℝ} (h : ¬∃ q, Tendsto f (𝓝[<] x) (𝓝 q)) :
    definition_4_26_second f x :=
  ⟨fun hc => h ⟨_, hc.continuousWithinAt⟩, fun hs => h hs.2.1⟩
abbrev MissingLeftLimitImpliesSecondKind := @helper_second

theorem example_4_27a (x : ℝ) :
    definition_4_26_second (example_4_27 (fun _ => 1)) x ∧
    (¬∃ q, Tendsto (example_4_27 (fun _ => 1)) (𝓝[<] x) (𝓝 q)) ∧
    (¬∃ q, Tendsto (example_4_27 (fun _ => 1)) (𝓝[>] x) (𝓝 q)) := by
  have h := helper_no_sides (x := x) (g := fun _ => 1) continuousAt_const one_ne_zero
  exact ⟨helper_second h.1, h⟩
abbrev RationalIndicatorEverywhereSecondKind := @example_4_27a

theorem example_4_27b : ContinuousAt (example_4_27 id) 0 ∧
    ∀ x ≠ 0, definition_4_26_second (example_4_27 id) x := by
  refine ⟨?_, fun x hx => helper_second (helper_no_sides (x := x) continuousAt_id hx).1⟩
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨ε, hε, fun x hx => ?_⟩
  by_cases hi : Irrational x
  · simpa [example_4_27, hi] using hε
  simpa [example_4_27, hi] using hx
abbrev RationalIdentityContinuousOnlyAtZero := @example_4_27b

noncomputable def example_4_27c (x : ℝ) : ℝ := if x < 0 then -|x + 2| else x + 2
noncomputable abbrev PiecewiseAffineJump := @example_4_27c

theorem example_4_27c_formula (x : ℝ) : example_4_27c x =
    if x < -2 then x + 2 else if x < 0 then -x - 2 else x + 2 := by
  unfold example_4_27c
  split_ifs <;> first | rfl | linarith | (rw [abs_of_neg (by linarith)]; ring) |
    (rw [abs_of_nonneg (by linarith)]; ring)
abbrev ThreeAffineBranches := @example_4_27c_formula

theorem example_4_27c_jump : definition_4_26 example_4_27c 0 ∧
    ∀ x ≠ 0, ContinuousAt example_4_27c x := by
  have hl : Continuous (fun x : ℝ => -|x + 2|) := (continuous_id.add continuous_const).abs.neg
  have hr : Continuous (fun x : ℝ => x + 2) := continuous_id.add continuous_const
  have h : Tendsto example_4_27c (𝓝[<] 0) (𝓝 (-|(0 : ℝ) + 2|)) :=
    (hl.continuousWithinAt (s := Iio 0) (x := 0)).tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun y hy => (if_pos hy).symm)
  have k : Tendsto example_4_27c (𝓝[>] 0) (𝓝 ((0 : ℝ) + 2)) :=
    (hr.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun y hy => (if_neg (not_lt.mpr (le_of_lt hy))).symm)
  refine ⟨⟨fun hc => ?_, ⟨_, h⟩, ⟨_, k⟩⟩, fun x hx => ?_⟩
  · have he := tendsto_nhds_unique h (hc.tendsto.mono_left nhdsWithin_le_nhds)
    norm_num [example_4_27c] at he
  rcases lt_or_gt_of_ne hx with hn | hp
  · exact hl.continuousAt.congr (eventually_lt_nhds hn |>.mono fun y hy => (if_pos hy).symm)
  exact hr.continuousAt.congr (eventually_gt_nhds hp |>.mono fun y hy => (if_neg hy.not_gt).symm)
abbrev SimpleAffineJumpOnlyAtOrigin := @example_4_27c_jump

theorem example_4_27d_kind : example_4_27d 0 = 0 ∧ definition_4_26_second example_4_27d 0 :=
  ⟨by simp [example_4_27d], helper_second example_4_27d_sides.2⟩
abbrev SineReciprocalSecondKindAtOrigin := @example_4_27d_kind

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04

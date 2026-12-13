import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Exercise 13.12.21 and Note 360. Strict decrease for each pair is
different from a single Lipschitz constant below one, even on `[0,1]`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set
open scoped NNReal

variable {X : Type*} [MetricSpace X] {f : X → X}

def p910_l21 (g : X → X) : Prop :=
  ∀ x y : X, x ≠ y → dist (g x) (g y) < dist x y

abbrev WeakContraction := @p910_l21

theorem exercise_13_12_21_a (hf : p910_l21 f) : UniformContinuous f := by
  have h : LipschitzWith 1 f := by
    apply LipschitzWith.mk_one
    intro x y
    by_cases hxy : x = y
    · simp [hxy]
    · exact (hf x y hxy).le
  exact h.uniformContinuous

abbrev WeakContractionsAreUniformlyContinuous := @exercise_13_12_21_a

theorem exercise_13_12_21_b :
    ∃ g : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
      p910_l21 g ∧ ¬ ∃ K : ℝ≥0, ContractingWith K g := by
  let g : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun x =>
    ⟨(x : ℝ) - (x : ℝ) ^ 2 / 2, by
      constructor
      · nlinarith [x.property.1, mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2)]
      · nlinarith [x.property.2, sq_nonneg (x : ℝ)]⟩
  have hlt (x y : Icc (0 : ℝ) 1) (h : (x : ℝ) < y) :
      dist (g x) (g y) < dist x y := by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_neg (sub_neg.mpr h)]
    dsimp only [g]
    have hs := (sq_lt_sq₀ x.property.1 y.property.1).mpr h
    have hp := mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ 2 - ((x : ℝ) + (y : ℝ)) by linarith [x.property.2, y.property.2])
    exact abs_lt.mpr ⟨by linarith only [hs], by nlinarith only [hp, h]⟩
  refine ⟨g, ?_, ?_⟩
  · intro x y hxy
    rcases lt_or_gt_of_ne (show (x : ℝ) ≠ y from fun he => hxy (Subtype.ext he)) with h | h
    · exact hlt x y h
    · rw [dist_comm (g x), dist_comm x]
      exact hlt y x h
  · rintro ⟨K, hK⟩
    -- At t = 1 - K the ratio to the distance from zero is (1 + K)/2.
    let p : Icc (0 : ℝ) 1 := ⟨1 - (K : ℝ), hK.one_sub_K_pos.le, sub_le_self _ K.2⟩
    let q : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    have h := hK.dist_le_mul p q
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at h
    dsimp only [g, p, q] at h
    rw [sub_zero (1 - (K : ℝ)), abs_of_pos hK.one_sub_K_pos] at h
    nlinarith only [(le_abs_self _).trans h, sq_pos_of_pos hK.one_sub_K_pos]

abbrev WeakButNotBanachContractionOnUnitInterval := exercise_13_12_21_b

theorem note_360_hypotheses :
    (∀ g : X → X, (∃ K : ℝ≥0, ContractingWith K g) → p910_l21 g) ∧
      ∃ g : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
        p910_l21 g ∧ ¬ ∃ K : ℝ≥0, ContractingWith K g := by
  refine ⟨?_, exercise_13_12_21_b⟩
  rintro g ⟨K, hK⟩ x y hxy
  exact (hK.dist_le_mul x y).trans_lt
    (mul_lt_of_lt_one_left (dist_pos.mpr hxy) (sub_pos.mp hK.one_sub_K_pos))

abbrev BanachContractionIsStrictlyStrongerThanWeakContraction := @note_360_hypotheses

theorem note_360 [CompactSpace X] [Nonempty X] (hf : p910_l21 f) :
    Continuous (fun x => dist x (f x)) ∧
      ∃ z, IsMinOn (fun x => dist x (f x)) univ z ∧ dist z (f z) = 0 ∧ f z = z := by
  have hc : Continuous (fun x => dist x (f x)) :=
    continuous_id.dist (exercise_13_12_21_a hf).continuous
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  have he : z = f z := by
    by_contra h
    exact (hf z (f z) h).not_ge (isMinOn_iff.mp hz (f z) (mem_univ _))
  exact ⟨hc, z, hz, dist_eq_zero.mpr he, he.symm⟩

abbrev MinimumDisplacementOfACompactWeakContractionIsZero := @note_360

theorem exercise_13_12_21_d_unique (hf : p910_l21 f) {x y : X}
    (hx : f x = x) (hy : f y = y) : x = y := by
  by_contra h
  have hlt := hf x y h
  rw [hx, hy] at hlt
  exact lt_irrefl _ hlt

abbrev WeakContractionHasAtMostOneFixedPoint := @exercise_13_12_21_d_unique

theorem exercise_13_12_21_c [CompactSpace X] [Nonempty X] (hf : p910_l21 f) :
    ∃! z, f z = z := by
  obtain ⟨z, _, _, hz⟩ := (note_360 hf).2
  exact ⟨z, hz, fun y hy => exercise_13_12_21_d_unique hf hy hz⟩

abbrev UniqueFixedPointOfCompactWeakContraction := @exercise_13_12_21_c

theorem exercise_13_12_21_d :
    CompleteSpace ℝ ∧ ¬ CompactSpace ℝ ∧
      ∃ g : ℝ → ℝ, p910_l21 g ∧ ¬ ∃ x, g x = x := by
  let g := fun x : ℝ => Real.sqrt (x ^ 2 + 1)
  have hgt (x : ℝ) : |x| < g x := by
    apply Real.lt_sqrt_of_sq_lt
    rw [sq_abs]
    exact lt_add_of_pos_right _ zero_lt_one
  have hs (x : ℝ) : g x ^ 2 = x ^ 2 + 1 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg x) zero_le_one)
  refine ⟨inferInstance, not_compactSpace_iff.mpr inferInstance, g, ?_, ?_⟩
  · intro x y hxy
    have hp : 0 < g x + g y :=
      add_pos ((abs_nonneg _).trans_lt (hgt x)) ((abs_nonneg _).trans_lt (hgt y))
    rw [Real.dist_eq, Real.dist_eq]
    apply (mul_lt_mul_iff_left₀ hp).mp
    calc
      |g x - g y| * (g x + g y) = |(g x + g y) * (g x - g y)| := by
        rw [abs_mul, abs_of_pos hp, mul_comm]
      _ = |(x + y) * (x - y)| := by
        rw [← sq_sub_sq, ← sq_sub_sq, hs, hs, add_sub_add_right_eq_sub]
      _ = |x + y| * |x - y| := abs_mul _ _
      _ < (g x + g y) * |x - y| :=
        mul_lt_mul_of_pos_right ((abs_add_le x y).trans_lt (add_lt_add (hgt x) (hgt y)))
          (abs_pos.mpr (sub_ne_zero.mpr hxy))
      _ = |x - y| * (g x + g y) := mul_comm _ _
  · rintro ⟨x, hx⟩
    exact ((le_abs_self x).trans_lt (hgt x)).ne hx.symm

abbrev FixedPointFreeWeakContractionOnTheCompleteLine := exercise_13_12_21_d

theorem exercise_13_12_21_e [Nonempty X] :
    (CompactSpace X → CompleteSpace X) ∧
    (∀ g : X → X, (∃ K : ℝ≥0, ContractingWith K g) → p910_l21 g) ∧
    (CompleteSpace X → ∀ g : X → X, (∃ K : ℝ≥0, ContractingWith K g) → ∃! x, g x = x) ∧
    (CompactSpace X → ∀ g : X → X, p910_l21 g → ∃! x, g x = x) := by
  refine ⟨?_, (note_360_hypotheses (X := X)).1, ?_, ?_⟩
  · intro hc
    letI : CompactSpace X := hc
    infer_instance
  · rintro hc g ⟨K, hK⟩
    letI : CompleteSpace X := hc
    exact ⟨ContractingWith.fixedPoint g hK, hK.fixedPoint_isFixedPt,
      fun _ hx => hK.fixedPoint_unique hx⟩
  · intro hc g hg
    letI : CompactSpace X := hc
    exact exercise_13_12_21_c hg

abbrev BanachAndCompactWeakFixedPointHypotheses := @exercise_13_12_21_e

end Bruckner.ElementaryRealAnalysis.Chapter13

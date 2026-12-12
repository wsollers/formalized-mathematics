import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.Exercises01
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.EuclideanSpaces

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
open scoped ComplexConjugate BigOperators

theorem exercise_1_8 (o : LinearOrder ℂ) : ¬ @IsStrictOrderedRing ℂ _ o.toPartialOrder := by
  intro h
  letI := o
  letI := h
  have hs := sq_nonneg Complex.I
  rw [Complex.I_sq] at hs
  have hn : (-1 : ℂ) < 0 := neg_neg_of_pos zero_lt_one
  exact (not_le_of_gt hn) hs
abbrev ComplexFieldCannotBeOrdered := @exercise_1_8

def exercise_1_9_lex (z w : ℂ) : Prop := z.re < w.re ∨ z.re = w.re ∧ z.im < w.im
abbrev ComplexLexicographicLess := @exercise_1_9_lex

theorem exercise_1_9_order :
    (∀ z : ℂ, ¬exercise_1_9_lex z z) ∧
    (∀ x y z, exercise_1_9_lex x y → exercise_1_9_lex y z → exercise_1_9_lex x z) ∧
    (∀ z w, exercise_1_9_lex z w ∨ z = w ∨ exercise_1_9_lex w z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z; simp [exercise_1_9_lex]
  · intro x y z hxy hyz
    rcases hxy with h | ⟨h, h'⟩ <;> rcases hyz with k | ⟨k, k'⟩
    · exact Or.inl (h.trans k)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨h.trans k, h'.trans k'⟩
  · intro z w
    rcases lt_trichotomy z.re w.re with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy z.im w.im with k | k | k
      · exact Or.inl (Or.inr ⟨h,k⟩)
      · exact Or.inr (Or.inl (Complex.ext h k))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm,k⟩))
    · exact Or.inr (Or.inr (Or.inl h))
abbrev ComplexLexicographicStrictTotalOrder := @exercise_1_9_order

def exercise_1_9_le (z w : ℂ) : Prop := exercise_1_9_lex z w ∨ z = w
abbrev ComplexLexicographicAtMost := @exercise_1_9_le

theorem helper_lex_vertical_upper_bound (w : ℂ) :
    (∀ t : ℝ, exercise_1_9_le ⟨0,t⟩ w) ↔ 0 < w.re := by
  constructor
  · intro h
    have ht := h (w.im + 1)
    rcases ht with (hr | ⟨hr,hi⟩) | he
    · exact hr
    · dsimp at hi; linarith
    · have hi := congrArg Complex.im he; dsimp at hi; linarith
  · intro h t
    exact Or.inl (Or.inl h)
abbrev LexicographicVerticalLineUpperBounds := @helper_lex_vertical_upper_bound

theorem exercise_1_9_no_supremum :
    (∃ w : ℂ, ∀ t : ℝ, exercise_1_9_le ⟨0,t⟩ w) ∧
    ¬ ∃ s : ℂ, (∀ t : ℝ, exercise_1_9_le ⟨0,t⟩ s) ∧
      ∀ w : ℂ, (∀ t : ℝ, exercise_1_9_le ⟨0,t⟩ w) → exercise_1_9_le s w := by
  refine ⟨⟨1, (helper_lex_vertical_upper_bound 1).mpr (by norm_num)⟩, ?_⟩
  rintro ⟨s,hs,hmin⟩
  have hp := (helper_lex_vertical_upper_bound s).mp hs
  have hhalf : ∀ t : ℝ, exercise_1_9_le ⟨0,t⟩ ⟨s.re/2,0⟩ :=
    (helper_lex_vertical_upper_bound _).mpr (by dsimp; linarith)
  rcases hmin _ hhalf with (h | ⟨h,_⟩) | h
  · dsimp at h; linarith
  · dsimp at h; linarith
  · have hh := congrArg Complex.re h; dsimp at hh; linarith
abbrev ComplexLexicographicOrderLacksSuprema := @exercise_1_9_no_supremum

noncomputable def exercise_1_10_root (w : ℂ) : ℂ :=
  ⟨Real.sqrt ((‖w‖ + w.re)/2), Real.sqrt ((‖w‖ - w.re)/2)⟩
noncomputable abbrev ExplicitComplexSquareRootCandidate := @exercise_1_10_root

theorem helper_square_root_coordinates (w : ℂ) :
    (exercise_1_10_root w).re ^ 2 - (exercise_1_10_root w).im ^ 2 = w.re ∧
    2 * (exercise_1_10_root w).re * (exercise_1_10_root w).im = |w.im| := by
  have hr := Complex.abs_re_le_norm w
  have ha := Real.sq_sqrt (show 0 ≤ (‖w‖ + w.re)/2 by have := neg_abs_le w.re; linarith)
  have hb := Real.sq_sqrt (show 0 ≤ (‖w‖ - w.re)/2 by have := le_abs_self w.re; linarith)
  have hn := Complex.sq_norm w
  simp only [Complex.normSq_apply] at hn
  have hapos := Real.sqrt_nonneg ((‖w‖ + w.re)/2)
  have hbpos := Real.sqrt_nonneg ((‖w‖ - w.re)/2)
  dsimp [exercise_1_10_root]
  constructor
  · linarith
  · have hprod := mul_nonneg hapos hbpos
    have hs : (2 * Real.sqrt ((‖w‖ + w.re)/2) * Real.sqrt ((‖w‖ - w.re)/2)) ^ 2 = w.im ^ 2 := by
      calc
        _ = 4 * (Real.sqrt ((‖w‖ + w.re)/2) ^ 2 * Real.sqrt ((‖w‖ - w.re)/2) ^ 2) := by ring
        _ = w.im ^ 2 := by rw [ha,hb]; nlinarith [hn]
    nlinarith [sq_abs w.im, abs_nonneg w.im]
abbrev ComplexRootCoordinateIdentities := @helper_square_root_coordinates

theorem exercise_1_10_signs (w : ℂ) :
    (0 ≤ w.im → exercise_1_10_root w ^ 2 = w) ∧
    (w.im ≤ 0 → (conj (exercise_1_10_root w)) ^ 2 = w) := by
  obtain ⟨hr,hi⟩ := helper_square_root_coordinates w
  constructor
  · intro h
    rw [abs_of_nonneg h] at hi
    apply Complex.ext <;> simp only [pow_two,Complex.mul_re,Complex.mul_im]
    · nlinarith
    · nlinarith
  · intro h
    rw [abs_of_nonpos h] at hi
    apply Complex.ext <;> simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    · nlinarith
    · nlinarith
abbrev ComplexSquareRootSignFormulas := @exercise_1_10_signs

theorem exercise_1_10_two_roots (w : ℂ) (hw : w ≠ 0) :
    ∃ z : ℂ, z ≠ -z ∧ ∀ v : ℂ, v ^ 2 = w ↔ v = z ∨ v = -z := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, z^2=w := by
    by_cases h : 0 ≤ w.im
    · exact ⟨_, (exercise_1_10_signs w).1 h⟩
    · exact ⟨_, (exercise_1_10_signs w).2 (le_of_not_ge h)⟩
  refine ⟨z, ?_, ?_⟩
  · intro h
    have hzero : z = 0 := by
      have htwo : (2 : ℂ) * z = 0 := by linear_combination h
      exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
    subst z; simp at hz; exact hw hz.symm
  · intro v; rw [← hz, sq_eq_sq_iff_eq_or_eq_neg]
abbrev NonzeroComplexNumbersHaveExactlyTwoSquareRoots := @exercise_1_10_two_roots

theorem exercise_1_11 (z : ℂ) : ∃ r : ℝ, ∃ w : ℂ,
    0 ≤ r ∧ ‖w‖ = 1 ∧ z = (r : ℂ) * w := by
  by_cases hz : z = 0
  · subst z; exact ⟨0,1,le_rfl,by simp,by simp⟩
  · refine ⟨‖z‖, z / (‖z‖ : ℂ), norm_nonneg _, ?_, ?_⟩
    · simp [Complex.norm_real, norm_ne_zero_iff.mpr hz]
    · have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using norm_ne_zero_iff.mpr hz
      field_simp
abbrev ComplexMagnitudeTimesUnit := @exercise_1_11

theorem exercise_1_11_unique_radius (z w : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hw : ‖w‖ = 1) (hz : z = (r : ℂ) * w) : r = ‖z‖ := by
  rw [hz, norm_mul,hw,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
abbrev UnitFactorizationRadiusUnique := @exercise_1_11_unique_radius

theorem exercise_1_11_unique_unit {z u v : ℂ} {r s : ℝ} (hz : z ≠ 0)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hzu : z = (r : ℂ)*u) (hzv : z = (s : ℂ)*v) : u = v := by
  have hr' := exercise_1_11_unique_radius z u r hr hu hzu
  have hs' := exercise_1_11_unique_radius z v s hs hv hzv
  subst r; subst s
  exact mul_left_cancel₀ (by simpa using norm_ne_zero_iff.mpr hz) (hzu.symm.trans hzv)
abbrev NonzeroComplexUnitFactorUnique := @exercise_1_11_unique_unit

theorem exercise_1_11_zero_nonunique : (1 : ℂ) ≠ -1 ∧ ‖(1 : ℂ)‖ = 1 ∧
    ‖(-1 : ℂ)‖ = 1 ∧ (0 : ℂ) = 0 * 1 ∧ (0 : ℂ) = 0 * (-1) := by norm_num
abbrev ZeroComplexUnitFactorNotUnique := @exercise_1_11_zero_nonunique

theorem exercise_1_12 {n : ℕ} (z : Fin n → ℂ) : ‖∑ i, z i‖ ≤ ∑ i, ‖z i‖ :=
  norm_sum_le _ _
abbrev FiniteComplexTriangleInequality := @exercise_1_12

theorem exercise_1_13 (x y : ℂ) : |‖x‖ - ‖y‖| ≤ ‖x-y‖ := abs_norm_sub_norm_le x y
abbrev ComplexReverseTriangleInequality := @exercise_1_13

theorem exercise_1_14 (z : ℂ) (hz : ‖z‖ = 1) : ‖1+z‖^2 + ‖1-z‖^2 = 4 := by
  have h := parallelogram_law_with_norm ℂ (1 : ℂ) z
  norm_num [hz] at h ⊢
  nlinarith [h]
abbrev UnitComplexParallelogramSum := @exercise_1_14

theorem exercise_1_15 {n : ℕ} (a b : Fin n → ℂ) :
    ‖∑ j, a j * conj (b j)‖ ^ 2 = (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 ↔
      (∀ j, b j = 0) ∨ ∃ c : ℂ, ∀ j, a j = c * b j := by
  let A : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 a
  let B : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 b
  have hi : inner ℂ B A = ∑ j, a j * conj (b j) := by
    simp [A,B,PiLp.inner_apply,mul_comm]
  have h := (norm_inner_eq_norm_tfae ℂ B A).out 0 2
  change (‖inner ℂ B A‖ = ‖B‖ * ‖A‖ ↔ B = 0 ∨ ∃ c : ℂ, A = c • B) at h
  have hsq : ‖inner ℂ B A‖ ^ 2 = ‖B‖ ^ 2 * ‖A‖ ^ 2 ↔
      ‖inner ℂ B A‖ = ‖B‖ * ‖A‖ := by
    rw [← mul_pow]
    exact sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [← hi, ← EuclideanSpace.norm_sq_eq A, ← EuclideanSpace.norm_sq_eq B, mul_comm, hsq, h]
  constructor
  · rintro (hb | ⟨c,hc⟩)
    · exact Or.inl (fun j => congrArg (fun x : EuclideanSpace ℂ (Fin n) => x j) hb)
    · exact Or.inr ⟨c, fun j => congrArg (fun x : EuclideanSpace ℂ (Fin n) => x j) hc⟩
  · rintro (hb | ⟨c,hc⟩)
    · exact Or.inl (by ext j; exact hb j)
    · exact Or.inr ⟨c, by ext j; exact hc j⟩
abbrev ComplexSchwarzEqualityCriterion := @exercise_1_15

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

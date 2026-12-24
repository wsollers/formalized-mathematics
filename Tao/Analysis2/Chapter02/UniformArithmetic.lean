import Tao.Analysis2.Chapter02.UniformContinuity

/-! Exercise 2.3.6. Uniform continuity and the real operations (PDF 45). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set
open scoped Classical

variable {X : Type*} {d : X → X → ℝ} {f g : X → ℝ}

theorem uniformIdentity (d : X → X → ℝ) : UniformIn d d id :=
  fun ε hε => ⟨ε, hε, fun _ _ h => h⟩

theorem exercise_2_3_6_plane :
    UniformIn euclideanDistance RealDistance (fun z : Coordinates 2 => z 0 + z 1) ∧
    UniformIn euclideanDistance RealDistance (fun z : Coordinates 2 => z 0 - z 1) ∧
    ¬ UniformIn euclideanDistance RealDistance (fun z : Coordinates 2 => z 0 * z 1) := by
  refine ⟨?_, ?_, fun h => exercise_2_3_3.2 ?_⟩
  · intro ε hε
    refine ⟨ε / 2, half_pos hε, fun x y h => ?_⟩
    change |x 0 + x 1 - (y 0 + y 1)| < ε
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans_lt ((add_lt_add
      ((coordinate_le_euclidean x y 0).trans_lt h)
      ((coordinate_le_euclidean x y 1).trans_lt h)).trans_eq (add_halves ε))
  · intro ε hε
    refine ⟨ε / 2, half_pos hε, fun x y h => ?_⟩
    change |x 0 - x 1 - (y 0 - y 1)| < ε
    rw [sub_sub_sub_comm, sub_eq_add_neg (x 0 - y 0)]
    apply (abs_add_le _ _).trans_lt
    rw [abs_neg]
    exact (add_lt_add ((coordinate_le_euclidean x y 0).trans_lt h)
      ((coordinate_le_euclidean x y 1).trans_lt h)).trans_eq (add_halves ε)
  · have hi := uniformIdentity RealDistance
    have ht := exercise_2_3_4 (exercise_2_3_5 hi hi) h
    simp_rw [sq]
    exact ht

abbrev UniformPlaneOperations := exercise_2_3_6_plane

theorem exercise_2_3_6_sum (hf : UniformIn d RealDistance f) (hg : UniformIn d RealDistance g) :
    UniformIn d RealDistance (fun x => f x + g x) ∧
    UniformIn d RealDistance (fun x => f x - g x) :=
  ⟨exercise_2_3_4 (exercise_2_3_5 hf hg) exercise_2_3_6_plane.1,
    exercise_2_3_4 (exercise_2_3_5 hf hg) exercise_2_3_6_plane.2.1⟩

abbrev UniformSumDifference := @exercise_2_3_6_sum

theorem exercise_2_3_6_mul :
    ∃ f g : ℝ → ℝ, UniformIn RealDistance RealDistance f ∧
      UniformIn RealDistance RealDistance g ∧
      ¬ UniformIn RealDistance RealDistance (fun x => f x * g x) := by
  refine ⟨id, id, uniformIdentity _, uniformIdentity _, ?_⟩
  intro uniformProduct
  obtain ⟨δ, positive, controls⟩ := uniformProduct 1 zero_lt_one
  -- A step of δ/2 at 1/δ changes the product by at least one.
  let x := 1 / δ
  let y := x + δ / 2
  have near : RealDistance y x < δ := by
    change |x + δ / 2 - x| < δ
    rw [add_sub_cancel_left, abs_of_pos (half_pos positive)]
    exact half_lt_self positive
  have small : |y * y - x * x| < 1 := controls y x near
  have changeInProduct : y * y - x * x = 1 + (δ / 2) ^ 2 := by
    unfold y x
    field_simp
    ring
  rw [changeInProduct] at small
  exact (not_lt_of_ge ((le_add_of_nonneg_right (sq_nonneg (δ / 2))).trans
    (le_abs_self _))) small

abbrev UniformProductFailure := exercise_2_3_6_mul

theorem exercise_2_3_6_extrema (hf : UniformIn d RealDistance f) (hg : UniformIn d RealDistance g) :
    UniformIn d RealDistance (fun x => max (f x) (g x)) ∧
    UniformIn d RealDistance (fun x => min (f x) (g x)) := by
  constructor <;> intro ε hε <;> obtain ⟨δ, hδ, hf'⟩ := hf ε hε <;>
    obtain ⟨η, hη, hg'⟩ := hg ε hε <;>
    refine ⟨min δ η, lt_min hδ hη, fun x y hxy => ?_⟩
  · exact (abs_max_sub_max_le_max _ _ _ _).trans_lt
      (max_lt (hf' x y (lt_min_iff.mp hxy).1) (hg' x y (lt_min_iff.mp hxy).2))
  · exact (abs_min_sub_min_le_max _ _ _ _).trans_lt
      (max_lt (hf' x y (lt_min_iff.mp hxy).1) (hg' x y (lt_min_iff.mp hxy).2))

abbrev UniformExtrema := @exercise_2_3_6_extrema

theorem exercise_2_3_6_div :
    let E := Ioo (0 : ℝ) 2
    let dE := fun x y : E => RealDistance x y
    ∃ f g : E → ℝ, UniformIn dE RealDistance f ∧ UniformIn dE RealDistance g ∧
      (∀ x, g x ≠ 0) ∧ ¬ UniformIn dE RealDistance (fun x => f x / g x) := by
  intro E dE
  refine ⟨fun _ => 1, Subtype.val, ?_, fun ε positive => ⟨ε, positive, fun _ _ near => near⟩,
    fun x => x.property.1.ne', ?_⟩
  · intro ε positive
    exact ⟨1, zero_lt_one, fun _ _ _ => by rw [example_1_1_4.self]; exact positive⟩
  · intro uniformQuotient
    obtain ⟨δ, positive, controls⟩ := uniformQuotient 1 zero_lt_one
    let t := min δ 1
    have tPositive : 0 < t := lt_min positive zero_lt_one
    have tSmall : t ≤ 1 := min_le_right _ _
    have tBelowTwo : t < 2 := tSmall.trans_lt one_lt_two
    let x : E := ⟨t / 2, half_pos tPositive, (half_lt_self tPositive).trans tBelowTwo⟩
    let y : E := ⟨t, tPositive, tBelowTwo⟩
    have near : dE x y < δ := by
      change |t / 2 - t| < δ
      rw [abs_sub_comm, sub_half, abs_of_pos (half_pos tPositive)]
      exact (half_lt_self tPositive).trans_le (min_le_left _ _)
    have small : |1 / (t / 2) - 1 / t| < 1 := controls x y near
    have reciprocalGap : 1 / (t / 2) - 1 / t = 1 / t := by
      field_simp
      ring
    have large : 1 ≤ 1 / t := (le_div_iff₀ tPositive).mpr (by simpa using tSmall)
    rw [reciprocalGap] at small
    exact (large.trans (le_abs_self _)).not_gt small

abbrev UniformQuotientFailure := exercise_2_3_6_div

theorem exercise_2_3_6_scale (hf : UniformIn d RealDistance f) (c : ℝ) :
    UniformIn d RealDistance (fun x => c * f x) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hf (ε / (|c| + 1)) (by positivity)
  refine ⟨δ, hδ, fun x y h => ?_⟩
  change |c * f x - c * f y| < ε
  rw [← mul_sub, abs_mul]
  have ht := (lt_div_iff₀ (by positivity : 0 < |c| + 1)).mp (hd x y h)
  change |f x - f y| * (|c| + 1) < ε at ht
  nlinarith [abs_nonneg (f x - f y)]

abbrev UniformScalarMultiple := @exercise_2_3_6_scale

end

end Tao.Analysis2.Chapter02

import Bruckner.ElementaryRealAnalysis.Chapter11.Norms
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Abel

/-! §11.2, the comparison paragraph and Exercises 6–8. Results about validity
for a whole space retain the exceptional dimensions zero and one. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Filter
open scoped RealInnerProductSpace Topology

variable {n : ℕ}

abbrev toOneCoordinates (n : ℕ) :
    Rn n ≃L[ℝ] PiLp 1 (fun _ : Fin n => ℝ) :=
  (p666_l17 n).trans (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin n => ℝ)).symm

abbrev OneNormCoordinateEquivalence := toOneCoordinates

theorem p673_l21 (x : Rn n) : oneNorm x = ‖toOneCoordinates n x‖ := by
  rw [PiLp.norm_eq_of_L1]
  simp only [Real.norm_eq_abs] <;> rfl

abbrev SumNormIsTheOneProductNorm := @p673_l21

theorem p673_l27 [NeZero n] (x : Rn n) :
    IsGreatest (Set.range fun i => |x i|) (maxNorm x) := by
  simpa only [maxNorm, Real.norm_eq_abs] using IsGreatest.pi_norm (fun i => x i)

abbrev MaximumAbsoluteCoordinateAttained := @p673_l27

theorem p672_l20 (S : Set (Rn n)) (u : ℕ → Rn n) (x : Rn n) :
    (IsOpen S ↔ IsOpen (toOneCoordinates n '' S)) ∧
    (IsOpen S ↔ IsOpen (p666_l17 n '' S)) ∧
    (IsClosed S ↔ IsClosed (toOneCoordinates n '' S)) ∧
    (IsClosed S ↔ IsClosed (p666_l17 n '' S)) ∧
    (Tendsto u atTop (𝓝 x) ↔ Tendsto (toOneCoordinates n ∘ u) atTop (𝓝 (toOneCoordinates n x))) ∧
    (Tendsto u atTop (𝓝 x) ↔ Tendsto (p666_l17 n ∘ u) atTop (𝓝 (p666_l17 n x))) :=
  ⟨(toOneCoordinates n).toHomeomorph.isOpen_image.symm,
    (p666_l17 n).toHomeomorph.isOpen_image.symm,
    (toOneCoordinates n).toHomeomorph.isClosed_image.symm,
    (p666_l17 n).toHomeomorph.isClosed_image.symm,
    (toOneCoordinates n).toHomeomorph.isInducing.tendsto_nhds_iff,
    (p666_l17 n).toHomeomorph.isInducing.tendsto_nhds_iff⟩

abbrev ThreeNormsPreserveOpennessClosednessAndConvergence := @p672_l20

abbrev p673_l25 {E : Type*} [AddCommGroup E] [Module ℝ E] (N : E → ℝ) : Prop :=
  @NormedSpace.Core ℝ E _ _ _ ⟨N⟩

abbrev RealVectorNormLaws := @p673_l25

theorem note_264 {E : Type*} [AddCommGroup E] [Module ℝ E] (N : E → ℝ) :
    p673_l25 N ↔ (∀ x, 0 ≤ N x ∧ (N x = 0 ↔ x = 0)) ∧
      (∀ (a : ℝ) x, N (a • x) = |a| * N x) ∧ (∀ x y, N (x + y) ≤ N x + N y) := by
  letI : Norm E := ⟨N⟩
  constructor
  · intro h
    refine ⟨fun x => ⟨h.norm_nonneg x, h.norm_eq_zero_iff x⟩, ?_, h.norm_triangle⟩
    intro a x
    rw [← Real.norm_eq_abs]
    exact h.norm_smul a x
  · rintro ⟨hi, hii, hiii⟩
    exact { norm_nonneg := fun x => (hi x).1
            norm_smul := fun c x => by rw [Real.norm_eq_abs]; exact hii c x
            norm_triangle := hiii
            norm_eq_zero_iff := fun x => (hi x).2 }

abbrev NormedLinearSpaceByTheThreeNormConditions := @note_264

private theorem normFromCoordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Rn n ≃L[ℝ] E) (N : Rn n → ℝ) (he : ∀ x, N x = ‖e x‖) : p673_l25 N := by
  apply (note_264 N).2
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [he]
    exact ⟨norm_nonneg _, norm_eq_zero.trans e.map_eq_zero_iff⟩
  · intro a x
    rw [he, he, map_smul, norm_smul, Real.norm_eq_abs]
  · intro x y
    rw [he, he, he, map_add]
    exact norm_add_le _ _

theorem exercise_11_2_6_a (n : ℕ) : p673_l25 (@oneNorm n) :=
  normFromCoordinates (toOneCoordinates n) oneNorm p673_l21

abbrev SumOfAbsoluteCoordinatesIsANorm := exercise_11_2_6_a

theorem exercise_11_2_6_b (x y z : Rn n) :
    0 ≤ oneNorm (x - y) ∧ (oneNorm (x - y) = 0 ↔ x = y) ∧
    oneNorm (x - y) = oneNorm (y - x) ∧
    oneNorm (x - z) ≤ oneNorm (x - y) + oneNorm (y - z) := by
  simp only [p673_l21, map_sub, ← dist_eq_norm]
  exact ⟨dist_nonneg, dist_eq_zero.trans (toOneCoordinates n).injective.eq_iff,
    dist_comm _ _, dist_triangle _ _ _⟩

abbrev SumNormDistanceIsAMetric := @exercise_11_2_6_b

theorem exercise_11_2_6_c (x : Rn n) :
    ‖x‖ ≤ oneNorm x ∧ oneNorm x ≤ Real.sqrt n * ‖x‖ := by
  constructor
  · refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [oneNorm, sq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |x i|)
        (fun _ _ => abs_nonneg _))
  · refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.real_norm_sq_eq]
    simpa only [oneNorm, Finset.card_univ, Fintype.card_fin, sq_abs] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |x i|))

abbrev EuclideanAndSumNormBounds := @exercise_11_2_6_c

theorem exercise_11_2_7_a (n : ℕ) : p673_l25 (@maxNorm n) :=
  normFromCoordinates (p666_l17 n) maxNorm (fun _ => rfl)

abbrev MaximumAbsoluteCoordinateIsANorm := exercise_11_2_7_a

theorem p672_l21 (x : Rn n) : maxNorm x ≤ ‖x‖ ∧ oneNorm x ≤ n * maxNorm x := by
  constructor
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    exact PiLp.norm_apply_le x
  · simpa only [oneNorm, maxNorm, Real.norm_eq_abs, Fintype.card_fin, nsmul_eq_mul] using
      Pi.sum_norm_apply_le_norm (fun i => x i)

abbrev ComparisonWithMaximumNorm := @p672_l21

private theorem smallDimension (hn : n ≤ 1) (x : Rn n) :
    oneNorm x = ‖x‖ ∧ maxNorm x = ‖x‖ := by
  have h : oneNorm x ≤ maxNorm x := (p672_l21 x).2.trans
    (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast hn))
  exact ⟨le_antisymm (h.trans (p672_l21 x).1) (exercise_11_2_6_c x).1,
    le_antisymm (p672_l21 x).1 ((exercise_11_2_6_c x).1.trans h)⟩

private theorem twoCoordinates {i j : Fin n} (hij : i ≠ j) (x : Rn n) (t : ℝ)
    (ht : |t| ≤ 1) (hx : ∀ k, x k = (if k = i then 1 else 0) + (if k = j then t else 0)) :
    oneNorm x = 1 + |t| ∧ maxNorm x = 1 ∧ ⟪x, x⟫ = 1 + t ^ 2 := by
  have habs (k : Fin n) :
      |x k| = (if k = i then 1 else 0) + (if k = j then |t| else 0) := by
    by_cases h : k = i
    · subst k; simp [hx, hij]
    · by_cases h' : k = j <;> simp [hx, h, h', hij.symm]
  have hsq (k : Fin n) :
      x k ^ 2 = (if k = i then 1 else 0) + (if k = j then t ^ 2 else 0) := by
    by_cases h : k = i
    · subst k; simp [hx, hij]
    · by_cases h' : k = j <;> simp [hx, h, h', hij.symm]
  refine ⟨?_, le_antisymm ?_ ?_, ?_⟩
  · simp [oneNorm, habs, Finset.sum_add_distrib]
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro k
    rw [Real.norm_eq_abs, habs]
    by_cases h : k = i
    · subst k; simp [hij]
    · by_cases h' : k = j <;> simp [h, h', ht, hij.symm]
  · have hi := norm_le_pi_norm (fun k => x k) i
    rw [Real.norm_eq_abs, habs, if_pos rfl, if_neg hij, add_zero] at hi
    exact hi
  · rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    simp [hsq, Finset.sum_add_distrib]

private theorem twoAxes (hn : 1 < n) :
    ∃ x y : Rn n, oneNorm x = 1 ∧ oneNorm y = 1 ∧ maxNorm x = 1 ∧ maxNorm y = 1 ∧
      oneNorm (x + y) = 2 ∧ oneNorm (x - y) = 2 ∧
      maxNorm (x + y) = 1 ∧ maxNorm (x - y) = 1 ∧ ⟪x + y, x + y⟫ = 2 := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp
    (show 1 < Fintype.card (Fin n) by simpa using hn)
  let u (i : Fin n) : Rn n := WithLp.toLp 2 (fun k => if k = i then 1 else 0)
  have hu (i k : Fin n) : u i k = if k = i then 1 else 0 := rfl
  have hx := twoCoordinates hij (u i) 0 (by norm_num) (by simp [hu])
  have hy := twoCoordinates hij.symm (u j) 0 (by norm_num) (by simp [hu])
  have hp := twoCoordinates hij (u i + u j) 1 (by norm_num) (by simp [hu])
  have hm := twoCoordinates hij (u i - u j) (-1) (by norm_num) (by
    intro k
    by_cases h : k = j <;> simp [hu, h, sub_eq_add_neg])
  norm_num at hx hy hp hm
  exact ⟨u i, u j, hx.1, hy.1, hx.2.1, hy.2.1, hp.1, hm.1, hp.2.1, hm.2.1, by simpa only [real_inner_self_eq_norm_sq] using hp.2.2⟩

theorem exercise_11_2_7_b (n : ℕ) :
    (∀ x y : Rn n, |⟪x, y⟫| ≤ ‖x‖ * ‖y‖) ∧
    (∀ x y : Rn n, |⟪x, y⟫| ≤ oneNorm x * oneNorm y) ∧
    ((∀ x y : Rn n, |⟪x, y⟫| ≤ maxNorm x * maxNorm y) ↔ n ≤ 1) := by
  refine ⟨theorem_11_5, ?_, ?_⟩
  · intro x y
    exact (theorem_11_5 x y).trans (mul_le_mul (exercise_11_2_6_c x).1
      (exercise_11_2_6_c y).1 (norm_nonneg _) ((norm_nonneg _).trans (exercise_11_2_6_c x).1))
  · constructor
    · intro h
      by_contra hn
      obtain ⟨x, y, _, _, _, _, _, _, hp, _, hd⟩ := twoAxes (lt_of_not_ge hn)
      have hh := h (x + y) (x + y)
      rw [hd, hp] at hh
      norm_num at hh
    · intro hn x y
      rw [(smallDimension hn x).2, (smallDimension hn y).2]
      exact theorem_11_5 x y

abbrev CauchySchwarzForThreeNorms := exercise_11_2_7_b

theorem exercise_11_2_7_c (n : ℕ) :
    (∀ x : Rn n, |⟪x, x⟫| = ‖x‖ ^ 2) ∧
    ((∀ x : Rn n, |⟪x, x⟫| = oneNorm x ^ 2) ↔ n ≤ 1) ∧
    ((∀ x : Rn n, |⟪x, x⟫| = maxNorm x ^ 2) ↔ n ≤ 1) := by
  have he (x : Rn n) : |⟪x, x⟫| = ‖x‖ ^ 2 :=
    (real_inner_self_abs x).trans (real_inner_self_eq_norm_sq x)
  refine ⟨he, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    by_contra hn
    obtain ⟨x, y, _, _, _, _, hp, _, _, _, hd⟩ := twoAxes (lt_of_not_ge hn)
    have hh := h (x + y)
    rw [hd, hp] at hh
    norm_num at hh
  · intro hn x
    rw [(smallDimension hn x).1, he]
  · intro h
    by_contra hn
    obtain ⟨x, y, _, _, _, _, _, _, hp, _, hd⟩ := twoAxes (lt_of_not_ge hn)
    have hh := h (x + y)
    rw [hd, hp] at hh
    norm_num at hh
  · intro hn x
    rw [(smallDimension hn x).2, he]

abbrev SelfProductForThreeNorms := exercise_11_2_7_c

theorem exercise_11_2_8_a (x y : Rn n) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  parallelogram_law_with_norm ℝ x y

abbrev EuclideanParallelogramLaw := @exercise_11_2_8_a

theorem exercise_11_2_8_b (a x y : Rn n) :
    dist (a + x + y) a ^ 2 + dist (a + x) (a + y) ^ 2 =
      dist (a + x) a ^ 2 + dist (a + x + y) (a + x) ^ 2 +
      dist (a + x + y) (a + y) ^ 2 + dist (a + y) a ^ 2 := by
  simp only [dist_eq_norm]
  rw [show a + x + y - a = x + y by abel, show a + x - (a + y) = x - y by abel,
    show a + x - a = x by abel, show a + x + y - (a + x) = y by abel,
    show a + x + y - (a + y) = x by abel, show a + y - a = y by abel,
    exercise_11_2_8_a]
  ring

abbrev SquaredDiagonalsSumToSquaredSides := @exercise_11_2_8_b

theorem exercise_11_2_8_c (n : ℕ) :
    ((∀ x y : Rn n, oneNorm (x + y) ^ 2 + oneNorm (x - y) ^ 2 =
      2 * (oneNorm x ^ 2 + oneNorm y ^ 2)) ↔ n ≤ 1) ∧
    ((∀ x y : Rn n, maxNorm (x + y) ^ 2 + maxNorm (x - y) ^ 2 =
      2 * (maxNorm x ^ 2 + maxNorm y ^ 2)) ↔ n ≤ 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    by_contra hn
    obtain ⟨x, y, hx, hy, _, _, hp, hm, _, _, _⟩ := twoAxes (lt_of_not_ge hn)
    have hh := h x y
    norm_num [hx, hy, hp, hm] at hh
  · intro hn x y
    rw [(smallDimension hn (x + y)).1, (smallDimension hn (x - y)).1,
      (smallDimension hn x).1, (smallDimension hn y).1, exercise_11_2_8_a]
  · intro h
    by_contra hn
    obtain ⟨x, y, _, _, hx, hy, _, _, hp, hm, _⟩ := twoAxes (lt_of_not_ge hn)
    have hh := h x y
    norm_num [hx, hy, hp, hm] at hh
  · intro hn x y
    rw [(smallDimension hn (x + y)).2, (smallDimension hn (x - y)).2,
      (smallDimension hn x).2, (smallDimension hn y).2, exercise_11_2_8_a]

abbrev ParallelogramLawForTheOtherNorms := exercise_11_2_8_c

end Bruckner.ElementaryRealAnalysis.Chapter11

import Bruckner.ElementaryRealAnalysis.Chapter11.NormsAlternatives
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Basic

/-! Notes 264 and 265, printed p. 686. An inner product need not give
completeness, and the parallelogram identity does not prescribe *which*
inner product gives the norm. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Filter
open scoped RealInnerProductSpace Topology lp

-- Note 264 uses "Hilbert" for what is usually called a pre-Hilbert space.
abbrev note_264_hilbert (E : Type*) [NormedAddCommGroup E] := InnerProductSpace ℝ E

abbrev InnerProductSpaceInTheBooksTerminology := note_264_hilbert

theorem note_264_self_product {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) : ‖x‖ ^ 2 = ⟪x, x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm

abbrev NormInducedByARealInnerProduct := @note_264_self_product

-- The eventually zero sequences contain all finite truncations of the
-- geometric sequence in ℓ² but do not contain their limit.
theorem note_264_counterexample :
    ∃ S : Submodule ℝ ℓ²(ℕ, ℝ), (∀ x : S, ‖x‖ ^ 2 = ⟪x, x⟫_ℝ) ∧ ¬ CompleteSpace S := by
  let S : Submodule ℝ ℓ²(ℕ, ℝ) :=
    { carrier := {x | ∀ᶠ i in atTop, x i = 0}
      zero_mem' := Eventually.of_forall fun _ => rfl
      add_mem' := by
        intro x y hx hy
        change ∀ᶠ i in atTop, x i = 0 at hx
        change ∀ᶠ i in atTop, y i = 0 at hy
        exact (hx.and hy).mono fun i hi => by
          change x i + y i = 0
          rw [hi.1, hi.2, add_zero]
      smul_mem' := by
        intro a x hx
        change ∀ᶠ i in atTop, x i = 0 at hx
        exact hx.mono fun i hi => by
          change a * x i = 0
          rw [hi, mul_zero] }
  refine ⟨S, note_264_self_product, ?_⟩
  intro hc
  have hclosed : IsClosed (S : Set ℓ²(ℕ, ℝ)) := (completeSpace_coe_iff_isComplete.mp hc).isClosed
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  have hg : Memℓp (E := fun _ : ℕ => ℝ) (fun i => (1 / 2 : ℝ) ^ i) 1 := by
    apply memℓp_gen
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg half.le] using summable_geometric_of_lt_one half.le (by norm_num)
  let x : ℓ²(ℕ, ℝ) := ⟨fun i : ℕ => (1 / 2 : ℝ) ^ i, hg.of_exponent_ge (by norm_num)⟩
  have ht : Tendsto
      (fun s : Finset ℕ => ∑ i ∈ s, lp.single (E := fun _ : ℕ => ℝ) 2 i (x i))
      atTop (𝓝 x) := lp.hasSum_single (by simp) x
  have hx : x ∈ S := by
    apply hclosed.mem_of_tendsto ht
    refine Eventually.of_forall fun s => S.sum_mem fun i _ => ?_
    change ∀ᶠ j in atTop, lp.single (E := fun _ : ℕ => ℝ) 2 i (x i) j = 0
    exact (eventually_gt_atTop i).mono fun j hj => lp.single_apply_ne _ _ _ hj.ne'
  change ∀ᶠ i : ℕ in atTop, (1 / 2 : ℝ) ^ i = 0 at hx
  obtain ⟨i, hi⟩ := hx.exists
  exact pow_ne_zero i half.ne' hi

abbrev InnerProductAloneDoesNotGiveCompleteness := note_264_counterexample

theorem note_264_euclidean (n : ℕ) :
    (∀ x : Rn n, ‖x‖ ^ 2 = ⟪x, x⟫_ℝ) ∧ CompleteSpace (Rn n) :=
  ⟨note_264_self_product, inferInstance⟩

abbrev EuclideanSpaceIsHilbertInTheCompleteSense := note_264_euclidean

theorem p673_l25_scales (n : ℕ) {c : ℝ} (hc : 0 < c) :
    p673_l25 (fun x : Rn n => c * ‖x‖) ∧
    ∀ x y : Rn n, (c * ‖x + y‖) ^ 2 + (c * ‖x - y‖) ^ 2 =
      2 * ((c * ‖x‖) ^ 2 + (c * ‖y‖) ^ 2) := by
  constructor
  · apply (note_264 _).2
    refine ⟨fun x => ⟨mul_nonneg hc.le (norm_nonneg _), ?_⟩, ?_, ?_⟩
    · simp [hc.ne']
    · intro a x
      rw [theorem_11_6_ii]
      ring
    · intro x y
      simpa only [mul_add] using mul_le_mul_of_nonneg_left (norm_add_le x y) hc.le
  · intro x y
    rw [mul_pow, mul_pow, ← mul_add, exercise_11_2_8_a]
    ring

abbrev PositiveRescalingPreservesNormAndParallelogramLaws := p673_l25_scales

theorem p673_l25_distinct (n : ℕ) [NeZero n] :
    Function.Injective (fun c : ℝ => fun x : Rn n => c * ‖x‖) := by
  intro c d h
  have he := congrFun h (EuclideanSpace.single (0 : Fin n) (1 : ℝ))
  simpa [EuclideanSpace.single] using he

abbrev DistinctScalesGiveDistinctLengths := p673_l25_distinct

theorem note_265_counterexample (n : ℕ) [NeZero n] :
    ∃ N : Rn n → ℝ, p673_l25 N ∧
      (∀ x y, N (x + y) ^ 2 + N (x - y) ^ 2 = 2 * (N x ^ 2 + N y ^ 2)) ∧
      N ≠ (fun x => ‖x‖) := by
  obtain ⟨hn, hp⟩ := p673_l25_scales n (show (0 : ℝ) < 2 by norm_num)
  refine ⟨fun x => 2 * ‖x‖, hn, hp, ?_⟩
  intro he
  have h : (2 : ℝ) = 1 := p673_l25_distinct n (by simpa only [one_mul] using he)
  norm_num at h

abbrev TwiceEuclideanNormRefutesParallelogramUniqueness := note_265_counterexample

theorem note_265_corrected (E : Type*) [NormedAddCommGroup E] [space : NormedSpace ℝ E] :
    (∀ x y : E, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) ↔
    ∃ I : InnerProductSpace ℝ E, I.toNormedSpace = space := by
  constructor
  · intro h
    have hm : ∀ x y : E, ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ =
        2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
      simpa only [pow_two] using h
    exact ⟨InnerProductSpace.ofNorm ℝ hm, rfl⟩
  · rintro ⟨I, _⟩
    letI : InnerProductSpace ℝ E := I
    exact parallelogram_law_with_norm ℝ

abbrev ParallelogramLawCharacterizesInnerProductNorms := @note_265_corrected

theorem note_265_fixed_product {n : ℕ} (N : Rn n → ℝ) (hn : p673_l25 N)
    (h : ∀ x, N x ^ 2 = ⟪x, x⟫_ℝ) : N = (fun x => ‖x‖) := by
  funext x
  have hnonneg : 0 ≤ N x := (((note_264 N).mp hn).1 x).1
  exact (sq_eq_sq₀ hnonneg (norm_nonneg x)).mp ((h x).trans (real_inner_self_eq_norm_sq x))

abbrev FixingTheStandardDotProductRestoresUniqueness := @note_265_fixed_product

end Bruckner.ElementaryRealAnalysis.Chapter11

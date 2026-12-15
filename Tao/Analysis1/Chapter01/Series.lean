import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §1.2, Examples 1.2.1–1.2.5 (PDF 20–23). Series are limits in their
given order. The matrix indexes start at zero on both axes. -/

namespace Tao.Analysis1.Chapter01

noncomputable section

open Filter Finset Real
open scoped Topology

theorem example_1_2_1 :
    (∀ a b c : ℝ, c ≠ 0 → a * c = b * c → a = b) ∧
    (1 : ℝ) * 0 = 2 * 0 ∧ (1 : ℝ) ≠ 2 :=
  ⟨fun _ _ _ hc h => mul_right_cancel₀ hc h, by norm_num, by norm_num⟩

abbrev CancellationNeedsNonzeroFactor := example_1_2_1

private def partialGeom (x : ℝ) (n : ℕ) := ∑ i ∈ range n, x ^ i

private theorem partialGeom_step (x : ℝ) (n : ℕ) :
    partialGeom x (n + 1) = 1 + x * partialGeom x n := by
  unfold partialGeom
  rw [sum_range_succ', mul_sum]
  simp only [pow_succ', pow_zero, add_comm]

theorem example_1_2_2_shift (x S : ℝ)
    (h : Tendsto (fun n => ∑ i ∈ range n, x ^ i) atTop (𝓝 S)) :
    S = 1 + x * S := by
  have h' : Tendsto (partialGeom x) atTop (𝓝 S) := h
  have hs := h'.comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, partialGeom_step] at hs
  exact tendsto_nhds_unique hs ((h'.const_mul x).const_add 1)

abbrev ShiftOfConvergentGeometricSeries := example_1_2_2_shift

theorem example_1_2_2 :
    Tendsto (fun n => ∑ i ∈ range n, (1 / 2 : ℝ) ^ i) atTop (𝓝 2) ∧
    (∀ S : ℝ, Tendsto (fun n => ∑ i ∈ range n, (1 / 2 : ℝ) ^ i) atTop (𝓝 S) →
      2 * S = 2 + S ∧ S = 2) := by
  constructor
  · have h := (hasSum_geometric_of_lt_one (r := 1 / 2) (by norm_num)
      (by norm_num)).tendsto_sum_nat
    rw [show ((1 : ℝ) - 1 / 2)⁻¹ = 2 by norm_num] at h
    exact h
  · intro S h
    have e := example_1_2_2_shift _ S h
    constructor <;> linarith

abbrev SummingTheHalves := example_1_2_2

theorem example_1_2_2_doubling :
    Tendsto (fun n => ∑ i ∈ range n, (2 : ℝ) ^ i) atTop atTop ∧
    (∀ S : ℝ, ¬ Tendsto (fun n => ∑ i ∈ range n, (2 : ℝ) ^ i) atTop (𝓝 S)) ∧
    (∀ S : ℝ, S = 1 + 2 * S → 2 * S = S - 1 ∧ S = -1) := by
  have h : Tendsto (fun n => ∑ i ∈ range n, (2 : ℝ) ^ i) atTop atTop := by
    simp_rw [geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num)]
    rw [show (2 : ℝ) - 1 = 1 by norm_num]
    simp only [div_one]
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ)
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  refine ⟨h, not_tendsto_nhds_of_tendsto_atTop h, ?_⟩
  intro S hS
  constructor <;> linarith

abbrev DoublingSeriesEscapes := example_1_2_2_doubling

theorem example_1_2_2_pairs (n : ℕ) :
    (∑ i ∈ range (2 * n), (-1 : ℝ) ^ i) = 0 ∧
    (∑ i ∈ range (2 * n + 1), (-1 : ℝ) ^ i) = 1 := by
  simp only [geom_sum_eq (show (-1 : ℝ) ≠ 1 by norm_num), pow_succ, pow_mul]
  norm_num

abbrev AlternatingPairTotals := example_1_2_2_pairs

theorem example_1_2_2_alternating :
    (∀ S : ℝ, S = 1 - S → S = 1 / 2) ∧
    (∀ S : ℝ, ¬ Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i) atTop (𝓝 S)) := by
  refine ⟨fun S h => by linarith, ?_⟩
  intro S h
  have hs := example_1_2_2_shift _ S h
  have he : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id
  have hz : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 S) :=
    (h.comp he).congr fun n => (example_1_2_2_pairs n).1
  have hS : S = 0 := tendsto_nhds_unique hz tendsto_const_nhds
  linarith

abbrev AlternatingOnesHaveNoSum := example_1_2_2_alternating

theorem example_1_2_3 (x L : ℝ) (h : Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 L)) :
    x * L = L ∧ (x = 1 ∨ L = 0) := by
  have hs := h.comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, pow_succ'] at hs
  have e := tendsto_nhds_unique (h.const_mul x) hs
  refine ⟨e, ?_⟩
  by_cases hL : L = 0
  · exact Or.inr hL
  · exact Or.inl (mul_right_cancel₀ hL (e.trans (one_mul L).symm))

abbrev PowerLimitFixedPoint := example_1_2_3

theorem example_1_2_3_counterexamples :
    ((1 / 2 : ℝ) ≠ 1 ∧ Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop ∧
    (∀ L : ℝ, ¬ Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop (𝓝 L)) ∧
    (∀ n : ℕ, |(-1 : ℝ) ^ n| = 1) ∧
    (∀ L : ℝ, ¬ Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) atTop (𝓝 L)) := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  refine ⟨⟨by norm_num, tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)⟩,
    h, not_tendsto_nhds_of_tendsto_atTop h, fun n => by simp [abs_pow], ?_⟩
  intro L hL
  have hz := (example_1_2_3 (-1) L hL).2.resolve_left (by norm_num)
  subst L
  have := tendsto_pow_atTop_nhds_zero_iff.mp hL
  norm_num at this

abbrev UnboundedAndBoundedDivergentPowers := example_1_2_3_counterexamples

theorem example_1_2_4_shift (L : ℝ) (h : Tendsto sin atTop (𝓝 L)) :
    L = -L ∧ L = 0 ∧ Tendsto cos atTop (𝓝 0) := by
  have hπ := h.comp (tendsto_atTop_add_const_right atTop π tendsto_id)
  simp only [Function.comp_def, id_eq, sin_add_pi] at hπ
  have e : L = -L := tendsto_nhds_unique hπ h.neg
  have hz : L = 0 := by linarith
  refine ⟨e, hz, ?_⟩
  rw [← hz]
  simpa only [Function.comp_def, id_eq, sin_add_pi_div_two] using
    h.comp (tendsto_atTop_add_const_right atTop (π / 2) tendsto_id)

abbrev ConsequencesOfASineLimit := example_1_2_4_shift

theorem example_1_2_4 :
    (∀ x : ℝ, sin x ^ 2 + cos x ^ 2 = 1) ∧
    (∀ L : ℝ, ¬ Tendsto sin atTop (𝓝 L)) ∧
    (∀ L : ℝ, ¬ Tendsto cos atTop (𝓝 L)) := by
  have hs (L : ℝ) (h : Tendsto sin atTop (𝓝 L)) : False := by
    obtain ⟨_, rfl, hc⟩ := example_1_2_4_shift L h
    have ht := (h.pow 2).add (hc.pow 2)
    have hzero : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 0) := by
      simpa [Real.sin_sq_add_cos_sq] using ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)
  refine ⟨Real.sin_sq_add_cos_sq, hs, ?_⟩
  intro L h
  apply hs (-L)
  simpa only [Function.comp_def, id_eq, cos_add_pi_div_two, neg_neg] using
    (h.comp (tendsto_atTop_add_const_right atTop (π / 2) tendsto_id)).neg

abbrev NeitherSineNorCosineHasALimit := example_1_2_4

theorem example_1_2_5_finite (m n : ℕ) (a : Fin m → Fin n → ℝ) :
    (∑ i, ∑ j, a i j) = ∑ j, ∑ i, a i j :=
  Finset.sum_comm

abbrev FiniteMatrixSummation := example_1_2_5_finite

theorem example_1_2_5_table :
    let a : Fin 3 → Fin 3 → ℕ := fun i j => 3 * i.val + j.val + 1
    (∑ j, a 0 j) = 6 ∧ (∑ j, a 1 j) = 15 ∧ (∑ j, a 2 j) = 24 ∧
    (∑ i, a i 0) = 12 ∧ (∑ i, a i 1) = 15 ∧ (∑ i, a i 2) = 18 ∧
    (∑ i, ∑ j, a i j) = 45 ∧ (∑ j, ∑ i, a i j) = 45 := by
  simp only [Fin.sum_univ_three]
  decide

abbrev ThreeByThreeTotals := example_1_2_5_table

def example_1_2_5_matrix (i j : ℕ) : ℝ :=
  (if i = j then 1 else 0) - (if i = j + 1 then 1 else 0)

abbrev LowerBidiagonalMatrix := example_1_2_5_matrix

theorem example_1_2_5 :
    (∀ i, HasSum (example_1_2_5_matrix i) (if i = 0 then 1 else 0)) ∧
    (∀ j, HasSum (fun i => example_1_2_5_matrix i j) 0) ∧
    HasSum (fun i => ∑' j, example_1_2_5_matrix i j) 1 ∧
    HasSum (fun j => ∑' i, example_1_2_5_matrix i j) 0 ∧
    (∑' i, ∑' j, example_1_2_5_matrix i j) ≠ ∑' j, ∑' i, example_1_2_5_matrix i j := by
  have hr (i : ℕ) : HasSum (fun j => example_1_2_5_matrix i j) (if i = 0 then 1 else 0) := by
    cases i with
    | zero => simpa [example_1_2_5_matrix] using hasSum_ite_eq' (0 : ℕ) (1 : ℝ)
    | succ i =>
      simpa [example_1_2_5_matrix] using
        (hasSum_ite_eq' (i + 1) (1 : ℝ)).sub (hasSum_ite_eq' i (1 : ℝ))
  have hc (j : ℕ) : HasSum (fun i => example_1_2_5_matrix i j) 0 := by
    simpa [example_1_2_5_matrix] using
      (hasSum_ite_eq j (1 : ℝ)).sub (hasSum_ite_eq (j + 1) (1 : ℝ))
  have h1 : HasSum (fun i => ∑' j, example_1_2_5_matrix i j) 1 := by
    simp_rw [fun i => (hr i).tsum_eq]
    exact hasSum_ite_eq 0 1
  have h0 : HasSum (fun j => ∑' i, example_1_2_5_matrix i j) 0 := by
    simp_rw [fun j => (hc j).tsum_eq]
    exact hasSum_zero
  exact ⟨hr, hc, h1, h0, by rw [h1.tsum_eq, h0.tsum_eq]; exact one_ne_zero⟩

abbrev UnequalIteratedMatrixSums := example_1_2_5

end

end Tao.Analysis1.Chapter01

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Example 1.2.13 (PDF 28). The polygonal lengths sum Euclidean edge
lengths. The convergence is Hausdorff convergence of the entire traces,
not merely approximation of the vertices. -/

namespace Tao.Analysis1.Chapter01

noncomputable section

open Filter Metric Set Real
open scoped Topology

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private def pt (x y : ℝ) : Plane := !₂[x, y]
private def grid (N k : ℕ) := (k : ℝ) / N
private def hyp (x : ℝ) := pt x (1 - x)
private def corner (N k : ℕ) := pt (grid N (k + 1)) (1 - grid N k)

private theorem dist_pt (a b c d : ℝ) :
    dist (pt a b) (pt c d) = √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change √(dist a c ^ 2 + dist b d ^ 2) = _
  simp [Real.dist_eq]

private theorem dist_horizontal (a b c : ℝ) :
    dist (pt a c) (pt b c) = |a - b| := by
  simp [dist_pt, Real.sqrt_sq_eq_abs]

private theorem dist_vertical (a b c : ℝ) :
    dist (pt c a) (pt c b) = |a - b| := by
  simp [dist_pt, Real.sqrt_sq_eq_abs]

theorem example_1_2_13_triangle :
    dist (pt 0 0) (pt 1 0) = 1 ∧ dist (pt 0 0) (pt 0 1) = 1 ∧
    dist (pt 0 1) (pt 1 0) = √2 ∧ (2 : ℝ) ≠ √2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [dist_horizontal]
  · norm_num [dist_vertical]
  · norm_num [dist_pt]
  · intro h
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [← h] at hs
    norm_num at hs

abbrev RightTriangleLengths := example_1_2_13_triangle

def example_1_2_13_stairs (N : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ k : ℕ, k < N ∧ ∃ t ∈ Icc (grid N k) (grid N (k + 1)),
    p = pt t (1 - grid N k) ∨ p = pt (grid N (k + 1)) (1 - t)}

abbrev StaircaseTrace := example_1_2_13_stairs

def example_1_2_13_length (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (dist (hyp (grid N k)) (corner N k) + dist (corner N k) (hyp (grid N (k + 1))))

abbrev StaircasePolygonalLength := example_1_2_13_length

private theorem spacing (N k : ℕ) : grid N (k + 1) - grid N k = 1 / (N : ℝ) := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  ring

theorem example_1_2_13_edges (N : ℕ) (hN : 0 < N) :
    hyp (grid N 0) = pt 0 1 ∧ hyp (grid N N) = pt 1 0 ∧
    (∀ k : ℕ, k < N →
      dist (hyp (grid N k)) (corner N k) = 1 / (N : ℝ) ∧
      dist (corner N k) (hyp (grid N (k + 1))) = 1 / (N : ℝ)) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  refine ⟨by simp [hyp, grid], by simp [hyp, grid, hn], ?_⟩
  intro k _
  unfold hyp corner
  rw [dist_horizontal, dist_vertical, abs_sub_comm (grid N k), spacing,
    show 1 - grid N k - (1 - grid N (k + 1)) = grid N (k + 1) - grid N k by ring,
    spacing, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
  exact ⟨rfl, rfl⟩

abbrev StaircaseEndpointsAndEdgeLengths := example_1_2_13_edges

theorem example_1_2_13_total (N : ℕ) (hN : 0 < N) :
    example_1_2_13_length N = 2 * (N : ℝ) / N ∧ 2 * (N : ℝ) / N = 2 := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  refine ⟨?_, by field_simp⟩
  calc
    example_1_2_13_length N = ∑ _k ∈ Finset.range N, (1 / (N : ℝ) + 1 / (N : ℝ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨h₁, h₂⟩ := (example_1_2_13_edges N hN).2.2 k (Finset.mem_range.mp hk)
      rw [h₁, h₂]
    _ = 2 * (N : ℝ) / N := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

abbrev StaircaseHasLengthTwo := example_1_2_13_total

private theorem cell (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k : ℕ, k < N ∧ t ∈ Icc (grid N k) (grid N (k + 1)) := by
  have hn : 0 < (N : ℝ) := by positivity
  rcases ht.2.eq_or_lt with he | hl
  · subst t
    refine ⟨N - 1, by omega, ?_, ?_⟩
    · exact (div_le_one hn).mpr (by exact_mod_cast Nat.sub_le N 1)
    · simp [grid, Nat.sub_add_cancel hN, hn.ne']
  · have h0 : 0 ≤ t * N := mul_nonneg ht.1 hn.le
    refine ⟨⌊t * N⌋₊, (Nat.floor_lt h0).mpr (by simpa using mul_lt_mul_of_pos_right hl hn),
      (div_le_iff₀ hn).mpr (Nat.floor_le h0), (le_div_iff₀ hn).mpr ?_⟩
    simpa using (Nat.lt_floor_add_one (t * N)).le

theorem example_1_2_13_distance (N : ℕ) (hN : 0 < N) :
    hausdorffDist (example_1_2_13_stairs N) (hyp '' Icc 0 1) ≤ 1 / (N : ℝ) := by
  have hn : 0 < (N : ℝ) := by positivity
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨k, hk, t, ⟨hl, hu⟩, rfl | rfl⟩
    · have ht : t ∈ Icc (0 : ℝ) 1 :=
        ⟨le_trans (by unfold grid; positivity) hl,
          hu.trans ((div_le_one hn).mpr (by exact_mod_cast Nat.succ_le_of_lt hk))⟩
      refine ⟨hyp t, ⟨t, ht, rfl⟩, ?_⟩
      unfold hyp
      rw [dist_vertical, abs_of_nonneg (by linarith)]
      linarith [spacing N k]
    · have ht : t ∈ Icc (0 : ℝ) 1 :=
        ⟨le_trans (by unfold grid; positivity) hl,
          hu.trans ((div_le_one hn).mpr (by exact_mod_cast Nat.succ_le_of_lt hk))⟩
      refine ⟨hyp t, ⟨t, ht, rfl⟩, ?_⟩
      unfold hyp
      rw [dist_horizontal, abs_of_nonneg (sub_nonneg.mpr hu)]
      linarith [spacing N k]
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, hk, hl, hu⟩ := cell N hN t ht
    refine ⟨pt t (1 - grid N k), ⟨k, hk, t, ⟨hl, hu⟩, Or.inl rfl⟩, ?_⟩
    unfold hyp
    rw [dist_vertical, abs_of_nonpos (by linarith)]
    linarith [spacing N k]

abbrev StaircaseHausdorffBound := example_1_2_13_distance

theorem example_1_2_13 :
    Tendsto (fun N => hausdorffDist (example_1_2_13_stairs N) (hyp '' Icc 0 1))
      atTop (𝓝 0) ∧
    Tendsto example_1_2_13_length atTop (𝓝 2) ∧
    ¬ Tendsto example_1_2_13_length atTop (𝓝 (dist (pt 0 1) (pt 1 0))) := by
  have h : Tendsto example_1_2_13_length atTop (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    obtain ⟨ha, hb⟩ := example_1_2_13_total N hN
    exact (ha.trans hb).symm
  refine ⟨?_, h, ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun _ => hausdorffDist_nonneg)
      ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact example_1_2_13_distance N hN
  · intro hd
    exact example_1_2_13_triangle.2.2.2
      ((tendsto_nhds_unique h hd).trans example_1_2_13_triangle.2.2.1)

abbrev ConvergentStaircasesWithIncorrectLimitingLength := example_1_2_13

end

end Tao.Analysis1.Chapter01

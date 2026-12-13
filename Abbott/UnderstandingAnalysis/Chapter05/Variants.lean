import Abbott.UnderstandingAnalysis.Chapter05.Grid
import Mathlib.Analysis.Normed.Group.Tannery

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

theorem ternaryInt (k : ℤ) : wave 3 (1/2) k = 2*tent k := by
  have h := waveStep 3 k (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have e := wavePeriod 3 (1/2) k k
  push_cast at e
  rw [show (3:ℝ)*k = k+2*(k:ℝ) by ring,e] at h
  linarith
theorem ternaryBend (k : ℤ) : 1 ≤ |bend (wave 3 (1/2)) 3 0 k| := by
  have aux (j : ℤ) : wave 3 (1/2) (k+j/3) = tent (k+j/3)+tent (3*k+j) := by
    rw [waveStep _ _ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),
      show (3:ℝ)*(k+j/3)=((↑(3*k+j : ℤ)):ℝ) by push_cast; ring,ternaryInt]
    push_cast; ring
  have a := aux 2
  have b := aux 1
  push_cast at a b
  unfold bend
  simp only [Nat.cast_ofNat,pow_zero,div_one]
  rw [a,b,ternaryInt]
  obtain ⟨u,v,h⟩ := tentLine k
  rw [h ((k:ℝ)+2/3) (by constructor <;> linarith),h ((k:ℝ)+1/3) (by constructor <;> linarith),
    h (k:ℝ) (by constructor <;> linarith)]
  have eq := h (k:ℝ) (by constructor <;> linarith)
  have t (x : ℝ) (j : ℤ) (e : x = 2*j) : tent x = 0 := by
    rw [tentCell j (by rw [e]; simp),e]; simp
  have s (x : ℝ) (j : ℤ) (e : x = 2*j+1) : tent x = 1 := by
    rw [tentCell j (by rw [e]; simp),e]; simp
  obtain ⟨j,e|e⟩ := intCases k
  · rw [e] at eq ⊢; push_cast at eq ⊢
    rw [t _ (3*j+1) (by push_cast; ring),s _ (3*j) (by push_cast; ring)]
    rw [t _ j rfl] at eq
    apply le_trans _ (neg_le_abs _); linarith
  · rw [e] at eq ⊢; push_cast at eq ⊢
    rw [s _ (3*j+2) (by push_cast; ring),t _ (3*j+2) (by push_cast; ring)]
    rw [s _ j rfl] at eq
    apply le_trans _ (le_abs_self _); linarith

theorem exercise_5_4_8_a (x : ℝ) : ¬ DifferentiableAt ℝ (wave 3 (1/2)) x := by
  simpa using gridObstruction 3 (by decide) (r := 1/2) (by norm_num) (by norm_num)
    (by norm_num) (by push_cast; exact ternaryBend) x
abbrev FasterFrequency := @exercise_5_4_8_a

theorem tentSmooth {x : ℝ} (h : ∀ k : ℤ, x ≠ k) : DifferentiableAt ℝ tent x := by
  obtain ⟨u,v,e⟩ := tentLine ⌊x⌋
  have hl := (Int.floor_le x).lt_of_ne (h _).symm
  refine ((differentiableAt_const u).mul (differentiableAt_id (𝕜 := ℝ) (x := x)) |>.add
    (differentiableAt_const v)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hl (Int.lt_floor_add_one x)] with y hy using e _ hy

theorem exercise_5_4_8_b {x : ℝ} (hx : ∀ n : ℕ, ∀ k : ℤ, 2^n*x ≠ k) : DifferentiableAt ℝ (wave 2 (1/3)) x := by
  let F := fun n : ℕ => fun y : ℝ => (1/3:ℝ)^n * tent (2^n*y)
  have hd (n : ℕ) : DifferentiableAt ℝ (F n) x :=
    (differentiableAt_const _).mul ((tentSmooth (hx n)).comp x
      ((differentiableAt_const _).mul differentiableAt_id))
  have bound (y : ℝ) (hy : y ≠ x) (n : ℕ) : ‖slope (F n) x y‖ ≤ (2/3:ℝ)^n := by
    have hl : LipschitzWith 1 tent := lipschitz_infDist_pt _
    have h := hl.dist_le_mul (2^n*y) (2^n*x)
    rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^n)] at h
    norm_num at h
    rw [Real.norm_eq_abs,slope_def_field,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hy))]
    unfold F
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<(1/3:ℝ)^n),
      show (2/3:ℝ)^n=(1/3:ℝ)^n * 2^n by rw [← mul_pow]; norm_num,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have t := tendsto_tsum_of_dominated_convergence
    (f := fun y n => slope (F n) x y) (g := fun n => deriv (F n) x)
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num))
    (fun n => hasDerivAt_iff_tendsto_slope.mp (hd n).hasDerivAt)
    (eventually_mem_nhdsWithin.mono fun y hy => bound y hy)
  apply HasDerivAt.differentiableAt
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine t.congr fun y => ?_
  simp only [slope_def_field,F,wave]
  rw [tsum_div_const, ← (waveSum 2 y (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)).tsum_sub
    (waveSum 2 x (by norm_num) (by norm_num))]
abbrev FasterDecay := @exercise_5_4_8_b

theorem theorem_P176L032 {x : ℝ} (hx : ∀ n : ℕ, ∀ k : ℤ, 2^n*x ≠ k) (n : ℕ) :
    ∃ k : ℤ, k/2^n < x ∧ x < (k+1:ℝ)/2^n := by
  refine ⟨⌊2^n*x⌋,?_⟩
  rw [div_lt_iff₀ (by positivity),lt_div_iff₀ (by positivity),mul_comm x]
  exact ⟨(Int.floor_le _).lt_of_ne (hx n _).symm,Int.lt_floor_add_one _⟩
abbrev DyadicBrackets := @theorem_P176L032

end Abbott.UnderstandingAnalysis.Chapter05

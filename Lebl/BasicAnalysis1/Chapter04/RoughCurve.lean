import Lebl.BasicAnalysis1.Chapter04.Derivative
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter
open scoped Topology

private def tent (x : ℝ) := |x - round x|

private theorem tentLip (x y : ℝ) : |tent x - tent y| ≤ |x-y| := by
  have upper (u v : ℝ) : tent u ≤ |u-v| + tent v :=
    (round_le u (round v)).trans (abs_sub_le _ _ _)
  have h := upper y x
  rw [abs_sub_comm y x] at h
  rw [abs_le]
  constructor <;> linarith [upper x y]

private def term (n : ℕ) (x : ℝ) := (1/2 : ℝ)^n * tent (8^n * x)
private def rough (x : ℝ) := ∑' n, term n x

private theorem majorant (n : ℕ) (x : ℝ) : ‖term n x‖ ≤ (1/2:ℝ)^n := by
  rw [Real.norm_eq_abs, term, abs_mul, abs_of_pos (by positivity : 0 < (1/2:ℝ)^n)]
  apply mul_le_of_le_one_right (by positivity)
  rw [tent, abs_abs]
  exact (abs_sub_round _).trans (by norm_num)

private theorem geom : Summable (fun n : ℕ => (1/2:ℝ)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem roughEq (x : ℝ) : rough x = tent x + (1/2) * rough (8*x) := by
  have h : Summable (fun n => term n x) :=
    Summable.of_norm_bounded geom (fun n => majorant n x)
  rw [rough, h.tsum_eq_zero_add, rough, ← tsum_mul_left]
  congr 1
  · simp [term]
  · apply tsum_congr
    intro n
    simp only [term, pow_succ, mul_assoc]
    ring

private theorem integerZero (k : ℤ) : rough k = 0 := by
  have e (n : ℕ) : term n k = 0 := by
    have h : (8:ℝ)^n * k = ((8^n*k : ℤ) : ℝ) := by norm_cast
    unfold term
    rw [h]
    unfold tent
    rw [round_intCast, sub_self, abs_zero]
    simp
  simp [rough,e]

private theorem halfValue (k : ℤ) : rough ((k:ℝ) + 1/2) = 1/2 := by
  rw [roughEq, show 8*((k:ℝ)+1/2) = ((8*k+4:ℤ):ℝ) by push_cast; ring,
    integerZero, tent, round_intCast_add]
  norm_num [one_div, round_two_inv, show (k:ℝ) + 2⁻¹ - (k + 1) = -(2⁻¹:ℝ) by ring]

-- A pair of adjacent grid points at half a cell's separation. The new
-- oscillation outweighs the possible cancellation from the coarser grid.
private theorem grid (n : ℕ) (k : ℤ) (u v : ℝ)
    (hu : 8^n*u = k) (hv : 8^n*v = (k:ℝ)+1/2) :
    2^n * |u-v| ≤ |rough u - rough v| := by
  induction n generalizing u v with
  | zero =>
    simp only [pow_zero, one_mul] at hu hv ⊢
    rw [hu, hv, integerZero, halfValue]
    simp
  | succ n ih =>
    rw [pow_succ, mul_assoc] at hu hv
    have h := ih _ _ hu hv
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)] at h
    have t := abs_sub_le (rough u - rough v) 0 (tent u - tent v)
    rw [sub_zero, zero_sub, abs_neg, show rough u - rough v - (tent u - tent v) =
        (1/2)*(rough (8*u)-rough (8*v)) by rw [roughEq u,roughEq v]; ring,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2)] at t
    rw [pow_succ]
    nlinarith [tentLip u v, mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)) (abs_nonneg (u-v)), abs_nonneg (u-v)]

theorem p157_l11 : ∃ f : ℝ → ℝ, Continuous f ∧ ∀ x, ¬ DifferentiableAt ℝ f x := by
  have hl : LipschitzWith 1 tent := lipschitzWith_iff_dist_le_mul.mpr fun x y => by
    simpa [Real.dist_eq] using tentLip x y
  refine ⟨rough, continuous_tsum (f := term) (fun n =>
    continuous_const.mul (hl.continuous.comp (continuous_const.mul continuous_id'))) geom majorant,
    fun x hd => ?_⟩
  obtain ⟨a,b,h,_⟩ := exercise_4_1_14 (I := univ) hd.hasDerivAt.hasDerivWithinAt
  obtain ⟨δ,hδ,he⟩ := h 1 zero_lt_one
  have ha : a = rough x := by
    have := he x (mem_univ _) (by simpa using hδ)
    simpa [sub_eq_zero] using this
  subst a
  have loc (y : ℝ) (hy : |y-x| < δ) : |rough y - rough x| ≤ (1+|b|)*|y-x| := by
    have h₁ := he y (mem_univ _) hy
    rw [abs_sub_comm] at h₁
    have h₂ := abs_sub_le (rough y) (rough x + b*(y-x)) (rough x)
    rw [add_sub_cancel_left, abs_mul] at h₂
    linarith
  obtain ⟨n,hn,hb⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 8 by norm_num)
    |>.eventually (eventually_gt_atTop (1/δ))).and
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).eventually
      (eventually_gt_atTop (4*(1+|b|))))).exists
  let m : ℝ := 8^n
  have hm : 0 < m := by unfold m; positivity
  have hδm : 1/m < δ := (div_lt_iff₀ hm).mpr (by
    linarith [(div_lt_iff₀ hδ).mp hn])
  let k := ⌊m*x⌋
  let u := (k:ℝ)/m
  let v := ((k:ℝ)+1/2)/m
  have hu : m*u = k := mul_div_cancel₀ _ hm.ne'
  have hv : m*v = (k:ℝ)+1/2 := mul_div_cancel₀ _ hm.ne'
  have bd (y : ℝ) (l : (k:ℝ) ≤ m*y) (r : m*y ≤ k+1) : |y-x| ≤ 1/m := by
    rw [abs_le, ← neg_div, div_le_iff₀ hm, le_div_iff₀ hm]
    constructor <;> linarith [show (k:ℝ) ≤ m*x from Int.floor_le _,
      show m*x < (k:ℝ)+1 from Int.lt_floor_add_one _]
  have bu := bd u hu.ge (by linarith)
  have bv := bd v (by linarith) (by linarith)
  have eq : |u-v| = (1/m)/2 := by
    rw [show u-v = -((1/m)/2) by unfold u v; ring, abs_neg, abs_of_pos (by positivity)]
  have low := grid n k u v hu hv
  rw [eq] at low
  have high (y : ℝ) (hy : |y-x| ≤ 1/m) := (loc y (hy.trans_lt hδm)).trans
    (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 1+|b|))
  have t := abs_sub_le (rough u) (rough x) (rough v)
  rw [abs_sub_comm (rough x)] at t
  nlinarith [high u bu, high v bv, mul_lt_mul_of_pos_right hb (by positivity : 0 < 1/m)]
abbrev ContinuousNowhereDifferentiableCurve := p157_l11

end Lebl.BasicAnalysis1.Chapter04

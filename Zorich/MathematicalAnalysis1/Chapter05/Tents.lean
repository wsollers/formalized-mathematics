import Zorich.MathematicalAnalysis1.Chapter05.Differential
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Filter Topology Set

-- 210:39-55 definition ScaledTent | Use distance to the nearest integer at the indicated geometric scale.
def p210_l39 (n : ℕ) (x : ℝ) := |4^n*x - round (4^n*x)| / 4^n

-- 210:39-211:7 claim TentPeriod | Fractional-part form gives the two linear pieces and exact period 4⁻ⁿ.
theorem p211_l04 (n : ℕ) :
    Function.Periodic (p210_l39 n) ((4:ℝ)^n)⁻¹ ∧
    ∀ x, p210_l39 n x = min (Int.fract (4^n*x)) (1-Int.fract (4^n*x)) / 4^n := by
  simp only [Function.Periodic,p210_l39,abs_sub_round_eq_min]
  simp [mul_add,Int.fract_add_one]

-- 211:4-7 claim TentSlopes | Strictly inside a half-cell the function is affine with unit absolute slope.
theorem p211_l05 (n : ℕ) (x : ℝ) (hx : ∀ k : ℤ, x ≠ k / (2*4^n)) :
    HasDerivAt (p210_l39 n) 1 x ∨ HasDerivAt (p210_l39 n) (-1) x := by
  let k := ⌊(4:ℝ)^n*x⌋
  let u := fun z : ℝ => 4^n*z-k
  have lo : 0 < u x := by
    apply lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le _))
    intro e; apply hx (2*k); push_cast; field_simp; dsimp only [u,k] at *; linarith
  have hi : u x < 1 := by unfold u k; linarith [Int.lt_floor_add_one ((4:ℝ)^n*x)]
  have mid : u x ≠ 1/2 := by
    intro e; apply hx (2*k+1); push_cast; field_simp; dsimp only [u,k] at *; linarith
  have du : HasDerivAt u (4^n) x := by simpa [u] using
    (((hasDerivAt_id' x).const_mul ((4:ℝ)^n)).sub_const (k:ℝ))
  have eq : p210_l39 n =ᶠ[𝓝 x] fun z => min (u z) (1-u z)/4^n := by
    filter_upwards [du.continuousAt.eventually (Ioo_mem_nhds lo hi)] with z hz
    rw [(p211_l04 n).2,show Int.fract (4^n*z) = u z by
      rw [Int.fract,Int.floor_eq_iff.mpr (show (k:ℝ) ≤ 4^n*z ∧ 4^n*z < (k:ℝ)+1 by
        unfold u at hz; constructor <;> linarith [hz.1,hz.2])]]
  rcases lt_or_gt_of_ne mid with hl|hr
  · left
    have h : HasDerivAt (fun z => u z/4^n) 1 x := by simpa using du.div_const ((4:ℝ)^n)
    apply h.congr_of_eventuallyEq
    filter_upwards [eq,du.continuousAt.eventually (gt_mem_nhds hl)] with z h hz
    rw [h,min_eq_left (by linarith [show u z < 1/2 from hz])]
  right
  have h : HasDerivAt (fun z => (1-u z)/4^n) (-1) x := by
    simpa [neg_div] using (du.const_sub 1).div_const ((4:ℝ)^n)
  apply h.congr_of_eventuallyEq
  filter_upwards [eq,du.continuousAt.eventually (lt_mem_nhds hr)] with z h hz
  rw [h,min_eq_right (by linarith [show 1/2 < u z from hz])]

-- 211:8-14 exercise TentSeries | Starting at book index one, the series converges and its sum is continuous on the entire line.
theorem exercise_5_1_5_continuous :
    (∀ x, Summable (fun i : ℕ => p210_l39 (i+1) x)) ∧
    Continuous (fun x => ∑' i : ℕ, p210_l39 (i+1) x) := by
  have s := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have b : ∀ i x, ‖p210_l39 (i+1) x‖ ≤ (1/4:ℝ)^i := by
    intro i x
    rw [Real.norm_eq_abs,p210_l39,abs_of_nonneg (by positivity),div_pow,one_pow,pow_succ]
    field_simp
    linarith [abs_sub_round ((4:ℝ)^i*4*x)]
  refine ⟨fun x => s.of_norm_bounded fun i => b i x, continuous_tsum ?_ s b⟩
  intro i
  have u : Continuous (fun x : ℝ => min x (1-x)) := by fun_prop
  have v := u.continuousOn.comp_fract'' (by norm_num)
  change Continuous (fun x => p210_l39 (i+1) x)
  simp_rw [(p211_l04 (i+1)).2]
  exact (v.comp (continuous_const.mul continuous_id)).div_const _

private def tentDistance (x : ℝ) := |x - round x|

private lemma nearestClosed (x : ℝ) (r : ℤ) (h : |x-r| ≤ 1/2) :
    tentDistance x = |x-r| := by
  rcases eq_or_ne (round x) r with e|e
  · simp [tentDistance,e]
  refine le_antisymm (round_le x r) ?_
  have p : (1:ℝ) ≤ |(round x:ℝ)-r| := by
    exact_mod_cast (show (1:ℤ) ≤ |round x-r| from
      (Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr e))))
  unfold tentDistance
  linarith [abs_sub_le (round x:ℝ) x r,abs_sub_comm x (round x:ℝ)]

private lemma coarseMidpoint (k d : ℤ) (hd : 0 < d) :
    2*tentDistance (((k:ℝ)+1/2)/(2*d))-tentDistance ((k:ℝ)/(2*d))-
      tentDistance (((k:ℝ)+1)/(2*d)) = 0 := by
  have u : 0 < (d:ℝ) := by exact_mod_cast hd
  let r := round (((k:ℝ)+1/2)/(2*d))
  have v : |((k:ℝ)+1/2)/(2*d)-r| ≤ 1/2 := abs_sub_round _
  have a := abs_le.mp v
  have p : -(d:ℝ) ≤ k-2*(d:ℝ)*r := by
    have l : -(d:ℝ) < k-2*(d:ℝ)*r+1 := by
      have b := (le_div_iff₀ (by positivity : 0 < 2*(d:ℝ))).mp
        (show -1/2+(r:ℝ) ≤ ((k:ℝ)+1/2)/(2*d) by linarith [a.1])
      linarith
    have h : -d < k-2*d*r+1 := by exact_mod_cast l
    exact_mod_cast (show -d ≤ k-2*d*r by omega)
  have q : (k:ℝ)+1-2*d*r ≤ d := by
    have l : (k:ℝ)-2*d*r < d := by
      have b := (div_le_iff₀ (by positivity : 0 < 2*(d:ℝ))).mp
        (show ((k:ℝ)+1/2)/(2*d) ≤ 1/2+(r:ℝ) by linarith [a.2])
      linarith
    have h : k-2*d*r < d := by exact_mod_cast l
    exact_mod_cast (show k+1-2*d*r ≤ d by omega)
  have eq (s : ℝ) (hs : 0 ≤ s) (h : s ≤ 1) :
      tentDistance ((k+s)/(2*d)) = |(k:ℝ)+s-2*d*r|/(2*d) := by
    have e : ((k:ℝ)+s)/(2*d)-r = (k+s-2*d*r)/(2*d) := by field_simp <;> ring
    rw [nearestClosed _ r (by
      rw [e,abs_div,abs_of_pos (by positivity : 0 < 2*(d:ℝ)),div_le_iff₀ (by positivity),abs_le]
      constructor <;> linarith),e,abs_div,abs_of_pos (by positivity : 0 < 2*(d:ℝ))]
  have l := eq 0 le_rfl zero_le_one
  simp only [add_zero] at l
  rw [l,eq 1 zero_le_one le_rfl,eq (1/2) (by norm_num) (by norm_num)]
  by_cases b : 2*d*r ≤ k
  · have e : 2*(d:ℝ)*r ≤ k := by exact_mod_cast b
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    ring
  have e : (k:ℝ)+1 ≤ 2*d*r := by exact_mod_cast (show k+1 ≤ 2*d*r by omega)
  rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
  ring

private def grid (n : ℕ) (k : ℤ) (s : ℝ) := (k+s)/(4:ℝ)^n

private lemma gridDifference (n i : ℕ) (k : ℤ) :
    2*p210_l39 i (grid n k (1/2))-p210_l39 i (grid n k 0)-p210_l39 i (grid n k 1) =
      if i = n then 1/(4:ℝ)^n else 0 := by
  rcases lt_trichotomy i n with h|rfl|h
  · rw [if_neg h.ne]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    let d := 2*(4:ℤ)^j
    have e (s : ℝ) : p210_l39 i (grid (i+1+j) k s) =
        tentDistance ((k+s)/(2*d))/4^i := by
      unfold p210_l39 grid tentDistance
      rw [show (4:ℝ)^i*((k+s)/4^(i+1+j)) = (k+s)/(2*d) by
        unfold d; push_cast; rw [pow_add,pow_succ]; field_simp <;> ring]
    rw [e,e,e,← mul_div_assoc,← sub_div,← sub_div,add_zero,
      coarseMidpoint k d (by unfold d; positivity),zero_div]
  · have e (s : ℝ) : p210_l39 i (grid i k s) = tentDistance s/4^i := by
      simp [p210_l39,grid,tentDistance,mul_div_cancel₀,round_intCast_add]
    rw [e,e,e,if_pos rfl]
    norm_num [tentDistance,one_div,round_two_inv] <;> ring
  rw [if_neg h.ne']
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  have e (s : ℝ) (z : ℤ) (p : 4*s = z) : p210_l39 (n+1+j) (grid n k s) = 0 := by
    have a : (4:ℝ)^(n+1+j)*grid n k s = ↑((4*k+z)*(4:ℤ)^j) := by
      unfold grid; push_cast; rw [pow_add,pow_succ,← p]; field_simp <;> ring
    rw [p210_l39,a,round_intCast,sub_self,abs_zero,zero_div]
  rw [e (1/2) 2 (by norm_num),e 0 0 (by norm_num),e 1 4 (by norm_num)]; ring

-- 211:13-16 exercise NowhereDifferentiableTents | On every grid cell only its own scale has nonzero centered second difference. Linear approximation at any point of the cell would make this smaller than the mesh.
theorem exercise_5_1_5 (x : ℝ) :
    ¬ DifferentiableAt ℝ (fun t => ∑' i : ℕ, p210_l39 (i+1) t) x := by
  let F := fun t => ∑' i : ℕ, p210_l39 (i+1) t
  intro h
  let m := deriv F x
  have v := (hasDerivAt_iff_isLittleO.mp
    (show HasDerivAt F m x from h.hasDerivAt)).bound (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨δ,hδ,l⟩ := Metric.mem_nhds_iff.mp v
  have w : Tendsto (fun j : ℕ => 1/(4:ℝ)^(j+1)) atTop (𝓝 0) := by
    simpa [div_pow,Function.comp_def] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨j,hj⟩ := (w.eventually (gt_mem_nhds hδ)).exists
  let n := j+1
  let k := ⌊(4:ℝ)^n*x⌋
  let D := 1/(4:ℝ)^n
  have d : 0 < D := by unfold D; positivity
  have bound (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
      |F (grid n k s)-F x-(grid n k s-x)*m| ≤ 1/8*D := by
    have z : |grid n k s-x| ≤ D := by
      unfold D grid k
      rw [abs_le]
      constructor <;> field_simp <;>
        linarith [Int.floor_le ((4:ℝ)^n*x),Int.lt_floor_add_one ((4:ℝ)^n*x)]
    have p := l (show grid n k s ∈ Metric.ball x δ by
      rw [Metric.mem_ball,Real.dist_eq]; exact z.trans_lt hj)
    simp only [smul_eq_mul,Real.norm_eq_abs] at p
    exact p.trans (mul_le_mul_of_nonneg_left z (by norm_num))
  have a := exercise_5_1_5_continuous.1
  have b : 2*F (grid n k (1/2))-F (grid n k 0)-F (grid n k 1) = D := by
    unfold F
    rw [← tsum_mul_left,← ((a _).mul_left 2).tsum_sub (a _),
      ← (((a _).mul_left 2).sub (a _)).tsum_sub (a _)]
    simp_rw [gridDifference]
    simp [n,D]
  have p := (abs_le.mp (bound (1/2) (by norm_num) (by norm_num))).2
  have q := (abs_le.mp (bound 0 le_rfl zero_le_one)).1
  have r := (abs_le.mp (bound 1 zero_le_one le_rfl)).1
  have u : (2*grid n k (1/2)-grid n k 0-grid n k 1)*m = 0 := by unfold grid; ring
  linarith

abbrev ScaledTent := @p210_l39
abbrev TentPeriod := @p211_l04
abbrev TentSlopes := @p211_l05
abbrev TentSeries := @exercise_5_1_5_continuous
abbrev NowhereDifferentiableTents := @exercise_5_1_5

end
end Zorich.MathematicalAnalysis1.Chapter05

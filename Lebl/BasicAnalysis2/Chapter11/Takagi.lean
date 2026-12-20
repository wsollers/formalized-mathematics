import Lebl.BasicAnalysis2.Chapter11.Uniform
import Mathlib.Algebra.Order.Round

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Set Filter
open scoped Topology

def p150_l06 (x : ℝ) := 2*|x/2 - round (x/2)|
abbrev Tent := p150_l06 -- 150:5-9 Twice the distance of the half argument to the nearest integer.

theorem p150_l09 (x : ℝ) (m : ℤ) : Tent (x+2*m) = Tent x ∧ Tent x ≤ 1 ∧
    (x ∈ Icc (-1 : ℝ) 1 → Tent x = |x|) := by
  unfold Tent p150_l06
  refine ⟨?_,by linarith [abs_sub_round (x/2)],?_⟩
  · rw [show (x+2*m)/2 = x/2+m by ring,round_add_intCast,Int.cast_add,add_sub_add_right_eq_sub]
  rintro ⟨a,b⟩
  rcases b.eq_or_lt with rfl|b
  · norm_num [show round ((1 : ℝ)/2) = 1 by rw [round_eq_iff]; norm_num]
  rw [round_eq_zero_iff.mpr ⟨by linarith,by linarith⟩]
  simp [abs_div]; ring
abbrev TentExtension := p150_l09 -- 150:6-10 The tent is two-periodic, bounded by one and agrees with absolute value on the central cell.

theorem p150_l10 : LipschitzWith 1 Tent := by
  have u (x y : ℝ) : Tent x - Tent y ≤ |x-y| := by
    unfold Tent p150_l06
    have h := abs_sub_le (x/2) (y/2) (round (y/2) : ℝ)
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    linarith [round_le (x/2) (round (y/2))]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq,abs_le,neg_le_sub_iff_le_add,sub_le_iff_le_add] using
    (show |Tent x - Tent y| ≤ |x-y| from abs_sub_le_iff.mpr ⟨u x y,by rw [abs_sub_comm x]; exact u y x⟩)
abbrev TentLipschitz := p150_l10 -- 150:9-29 Nearest-point comparison gives Lipschitz constant one.

def tooth (n : ℕ) (x : ℝ) := (3/4 : ℝ)^n * Tent (4^n*x)
def p150_l40 (x : ℝ) := ∑' n, tooth n x
abbrev Takagi := p150_l40 -- 150:30-59 The lacunary tent sum starts at scale zero.

private theorem major (n : ℕ) (x : ℝ) : ‖tooth n x‖ ≤ (3/4 : ℝ)^n := by
  rw [tooth,Real.norm_eq_abs,abs_of_nonneg (by unfold Tent p150_l06; positivity)]
  exact mul_le_of_le_one_right (by positivity) (p150_l09 _ 0).2.1
private theorem geo : Summable (fun n : ℕ => (3/4 : ℝ)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem p150_l30 : TendstoUniformly («prefix» tooth) Takagi atTop ∧ Continuous Takagi := by
  have t := tendstoUniformly_tsum_nat geo major
  refine ⟨t,corollary_11_2_8 (fun n => ?_) t⟩
  have c := p150_l10.continuous
  unfold tooth
  fun_prop
abbrev TakagiUniformLimit := p150_l30 -- 150:30-59 The geometric bound yields a continuous uniform limit.

theorem p150_l60 (x : ℝ) : ∃ s : ℝ, |s| = 1/2 ∧ |Tent (x+s)-Tent x| = 1/2 := by
  let y := x-2*(round (x/2) : ℝ)
  have a : |y| ≤ 1 := by
    rw [show y = 2*(x/2-round (x/2)) by unfold y; ring,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub_round (x/2)]
  have e (t : ℝ) : Tent (x+t) = Tent (y+t) := by
    convert (p150_l09 (y+t) (round (x/2))).1 using 2
    unfold y; ring
  have b : Tent x = |y| := by
    simpa using (e 0).trans (by simpa using (p150_l09 y 0).2.2 (abs_le.mp a) :
      Tent (y+0) = |y|)
  rw [b]
  obtain ⟨l,r⟩ := abs_le.mp a
  rcases le_total 0 y with h|h <;> rcases le_total |y| (1/2) with k|k
  · refine ⟨1/2,by norm_num,?_⟩
    rw [abs_of_nonneg h] at k ⊢
    rw [e,(p150_l09 _ 0).2.2 ⟨by linarith,by linarith⟩,abs_of_nonneg (by linarith : 0 ≤ y+1/2)]
    norm_num
  · refine ⟨-(1/2),by norm_num,?_⟩
    rw [abs_of_nonneg h] at k ⊢
    rw [e,(p150_l09 _ 0).2.2 ⟨by linarith,by linarith⟩,abs_of_nonneg (by linarith : 0 ≤ y+ -(1/2))]
    norm_num
  · refine ⟨-(1/2),by norm_num,?_⟩
    rw [abs_of_nonpos h] at k ⊢
    rw [e,(p150_l09 _ 0).2.2 ⟨by linarith,by linarith⟩,abs_of_nonpos (by linarith : y+ -(1/2) ≤ 0)]
    ring_nf; norm_num
  · refine ⟨1/2,by norm_num,?_⟩
    rw [abs_of_nonpos h] at k ⊢
    rw [e,(p150_l09 _ 0).2.2 ⟨by linarith,by linarith⟩,abs_of_nonpos (by linarith : y+1/2 ≤ 0)]
    ring_nf; norm_num
abbrev HalfStep := p150_l60 -- 150:60-66 One signed half-step stays on a single linear face.

theorem p151_l22 (x : ℝ) (m : ℕ) :
    ∃ d : ℝ, |d| = 1/2 / 4^m ∧ (3^m+1)/2 ≤ |(Takagi (x+d)-Takagi x)/d| := by
  obtain ⟨s,a,b⟩ := p150_l60 (4^m*x)
  let d := s/4^m
  have e : |d| = 1/2 / 4^m := by simp [d,abs_div,abs_pow,a]
  have p : 0 < |d| := by rw [e]; positivity
  let q := fun n => (tooth n (x+d)-tooth n x)/d
  have Q : HasSum q ((Takagi (x+d)-Takagi x)/d) :=
    ((Summable.of_norm_bounded geo (fun n => major n (x+d))).hasSum.sub
      (Summable.of_norm_bounded geo (fun n => major n x)).hasSum).div_const d
  have j (n : ℕ) (hn : n ∉ Finset.range (m+1)) : q n = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt (mt Finset.mem_range.mpr hn))
    obtain ⟨i,hi⟩ : ∃ i : ℤ, s = (i : ℝ)/2 := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1/2) |>.mp a with h|h
      · exact ⟨1,by simpa using h⟩
      · exact ⟨-1,by push_cast; linarith⟩
    have u : 4^(m+1+k)*(x+d) = 4^(m+1+k)*x+2*((4^k*i : ℤ) : ℝ) := by
      unfold d; rw [hi]; push_cast; rw [pow_add,pow_succ]; field_simp; ring
    simp only [q,tooth,u,(p150_l09 _ (4^k*i)).1,sub_self,zero_div]
  have v (n : ℕ) : |q n| ≤ 3^n := by
    have t := p150_l10.dist_le_mul (4^n*(x+d)) (4^n*x)
    simp only [Real.dist_eq,NNReal.coe_one,one_mul,← mul_sub,add_sub_cancel_left,abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 4^n)] at t
    rw [show q n = (3/4)^n*(Tent (4^n*(x+d))-Tent (4^n*x))/d by
      unfold q tooth; ring,abs_div,abs_mul,abs_of_pos (by positivity : (0 : ℝ) < (3/4)^n)]
    apply (div_le_iff₀ p).mpr
    convert mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (3/4 : ℝ)^n) using 1
    rw [← mul_assoc,← mul_pow]; norm_num
  have w : |q m| = 3^m := by
    have h : 4^m*(x+d) = 4^m*x+s := by unfold d; field_simp
    unfold q tooth
    rw [← mul_sub,h,abs_div,abs_mul,b,e,abs_of_pos (by positivity : (0 : ℝ) < (3/4)^m),div_pow]
    field_simp
  refine ⟨d,e,?_⟩
  rw [Q.unique (hasSum_sum_of_ne_finset_zero j),Finset.sum_range_succ]
  have u := (Finset.abs_sum_le_sum_abs q (Finset.range m)).trans
    (Finset.sum_le_sum fun i _ => v i)
  rw [geom_sum_eq (by norm_num : (3 : ℝ) ≠ 1)] at u
  have r := abs_sub_le (∑ n ∈ Finset.range m, q n) ((∑ n ∈ Finset.range m, q n)+q m) 0
  simp only [sub_zero,sub_add_cancel_left,abs_neg] at r
  linarith [abs_add_le (-(∑ n ∈ Finset.range m, q n)) ((∑ n ∈ Finset.range m, q n)+q m),
    show |q m| ≤ |∑ n ∈ Finset.range m, q n| + |(∑ n ∈ Finset.range m, q n)+q m| by
      simpa [add_assoc] using abs_add_le (-(∑ n ∈ Finset.range m, q n))
        ((∑ n ∈ Finset.range m, q n)+q m)]
abbrev DominatingTooth := p151_l22 -- 151:3-176 Higher scales cancel, the chosen scale gives 3^m and the earlier scales cost at most the geometric «prefix».

theorem example_11_2_15 : Continuous Takagi ∧ ∀ x, ¬ DifferentiableAt ℝ Takagi x := by
  refine ⟨p150_l30.2,fun x h => ?_⟩
  choose d e b using p151_l22 x
  have t : Tendsto d atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_,Eventually.of_forall
      (fun n => abs_pos.mp (by rw [e]; positivity : 0 < |d n|))⟩
    simp_rw [Real.norm_eq_abs,e]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have u := ((hasDerivAt_iff_tendsto_slope_zero.mp h.hasDerivAt).comp t).abs
  simp only [Function.comp_def,smul_eq_mul,← div_eq_inv_mul] at u
  obtain ⟨n,i,j⟩ := ((u.eventually (gt_mem_nhds (lt_add_one _))).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).eventually
      (eventually_gt_atTop (2*(|deriv Takagi x|+1))))).exists
  linarith [b n]
abbrev NowhereDifferentiableTentSeries := example_11_2_15 -- 150:3-151:179 Continuous everywhere with unbounded difference quotients at every point.

end Lebl.BasicAnalysis2.Chapter11

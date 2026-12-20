import Lebl.BasicAnalysis1.Chapter06.Corners
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02
open scoped Topology

def thin (n : ℕ) (x : ℝ) := x/(1+(idx n*x)^2)
def thinD (n : ℕ) (x : ℝ) := (1-(idx n*x)^2)/(1+(idx n*x)^2)^2

theorem p245_l32 (n : ℕ) (x : ℝ) : HasDerivAt (thin n) (thinD n x) x := by
  convert! (hasDerivAt_id' x).div
    ((((hasDerivAt_id' x).const_mul (idx n)).fun_pow 2).const_add 1) (by positivity) using 1
  unfold thinD
  ring
abbrev ThinDerivative := p245_l32

theorem thinBound (n : ℕ) (x : ℝ) : |thin n x| ≤ reciprocal n := by
  rw [thin,abs_div,abs_of_pos (by positivity : 0 < 1+(idx n*x)^2),reciprocal,
    div_le_div_iff₀ (by positivity) (idxPos n)]
  have v := sq_nonneg (|idx n*x|-1)
  rw [abs_mul,abs_of_pos (idxPos n)] at v
  nlinarith [sq_abs x, sq_nonneg (idx n*|x|), show (idx n*|x|)^2 = (idx n*x)^2 by
    rw [mul_pow,sq_abs,mul_pow]]

theorem exercise_6_2_21_a : UC thin (fun _ => 0) univ :=
  uniformMajorant example_2_1_4 fun n x _ => by simpa using thinBound n x
abbrev ThinUniformLimit := exercise_6_2_21_a

theorem exercise_6_2_21_b (n : ℕ) (x : ℝ) : |thinD n x| ≤ 1 := by
  rw [thinD,abs_div,abs_of_pos (by positivity : 0 < (1+(idx n*x)^2)^2),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> nlinarith [sq_nonneg (idx n*x),sq_nonneg ((idx n*x)^2)]
abbrev BoundedThinDerivatives := exercise_6_2_21_b

theorem exercise_6_2_21_c : PW thinD pin univ ∧ ¬ ContinuousAt pin 0 := by
  refine ⟨fun x _ => ?_,fun h => pinJump h.continuousWithinAt⟩
  by_cases hx : x = 0
  · simp [hx,pin,thinD,Lim]
  rw [pin,if_neg hx]
  have t := example_2_1_4.pow 2
  have u := (t.mul (t.sub_const (x^2))).div ((t.add_const (x^2)).pow 2) (by simp [hx])
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_div] at u
  refine u.congr' (Eventually.of_forall fun n => ?_)
  have p := idxPos n
  simp only [Pi.div_apply,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply,Pi.add_apply]
  unfold thinD reciprocal
  field_simp
  <;> ring
abbrev ThinDerivativeLimitJump := exercise_6_2_21_c

def dyad (k : ℕ) := (1:ℝ)/2/2^k
def spread (e : ℕ ≃ ℚ) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range (n+1), dyad k*thin n (x-e k)
def spreadD (e : ℕ ≃ ℚ) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range (n+1), dyad k*thinD n (x-e k)
def dust (e : ℕ ≃ ℚ) (x : ℝ) := ∑' k, dyad k*pin (x-e k)
theorem dyadPos (k : ℕ) : 0 < dyad k := by unfold dyad; positivity

theorem exercise_6_2_21_d (e : ℕ ≃ ℚ) : UC (spread e) (fun _ => 0) univ := by
  refine uniformMajorant example_2_1_4 fun n x _ => ?_
  rw [sub_zero,spread]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), dyad k*reciprocal n := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_of_pos (dyadPos k)]
      exact mul_le_mul_of_nonneg_left (thinBound _ _) (dyadPos k).le
    _ ≤ reciprocal n := by
      rw [← Finset.sum_mul]
      have h : HasSum dyad 1 := hasSum_geometric_two' 1
      simpa [h.tsum_eq] using mul_le_mul_of_nonneg_right (h.summable.sum_le_tsum (Finset.range (n+1))
        (fun k _ => (dyadPos k).le)) (recPos n).le
abbrev DistributedThinLimit := exercise_6_2_21_d

theorem dustZero (e : ℕ ≃ ℚ) {x} (i : Irrational x) : dust e x = 0 := by
  have h (k : ℕ) : x-(e k:ℝ) ≠ 0 := sub_ne_zero.mpr fun l => i ⟨e k,l.symm⟩
  simp [dust,pin,h]

theorem dustValue (e : ℕ ≃ ℚ) (j : ℕ) : dust e (e j) = dyad j := by
  unfold dust
  rw [tsum_eq_single j]
  · simp [pin]
  intro k hk
  have h : (e j:ℝ) - e k ≠ 0 := sub_ne_zero.mpr fun l =>
    hk (e.injective (by exact_mod_cast l.symm))
  simp [pin,h]

theorem dustCont (e : ℕ ≃ ℚ) {x} (hx : Irrational x) : ContinuousAt (dust e) x := by
  refine tendsto_tsum_of_dominated_convergence (f := fun y k => dyad k*pin (y-e k))
    (g := fun k => dyad k*pin (x-e k)) (bound := dyad) (summable_geometric_two' 1)
    (fun k => ?_) (Eventually.of_forall fun y k => ?_)
  · have h : x ≠ (e k:ℝ) := fun l => hx ⟨e k,l.symm⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_nhds h] with y hy
    simp [pin,sub_ne_zero.mpr h,sub_ne_zero.mpr hy]
  · rw [Real.norm_eq_abs,abs_mul,abs_of_pos (dyadPos k)]
    unfold pin
    split <;> simp [(dyadPos k).le]

theorem exercise_6_2_21_e (e : ℕ ≃ ℚ) :
    (∀ n x, HasDerivAt (spread e n) (spreadD e n x) x) ∧ PW (spreadD e) (dust e) univ ∧
    (∀ q : ℚ, ¬ContinuousAt (dust e) q ∧ dust e q ≠ 0) ∧
    ∀ x, Irrational x → ContinuousAt (dust e) x := by
  refine ⟨fun n x => ?_,fun x _ => ?_,fun q => ?_,fun _ => dustCont e⟩
  · apply HasDerivAt.fun_sum
    intro k _
    simpa [Function.comp_def] using ((p245_l32 n (x-e k)).comp x
      ((hasDerivAt_id' x).sub_const (e k:ℝ))).const_mul (dyad k)
  · let u (n k : ℕ) := if k < n+1 then dyad k*thinD n (x-e k) else 0
    have t : Lim (fun n => ∑' k, u n k) (dust e x) := by
      refine tendsto_tsum_of_dominated_convergence (f := u) (bound := dyad)
        (g := fun k => dyad k*pin (x-e k)) (summable_geometric_two' 1) (fun k => ?_)
        (Eventually.of_forall fun n k => ?_)
      · refine ((exercise_6_2_21_c.1 (x-e k) trivial).const_mul (dyad k)).congr' ?_
        filter_upwards [eventually_ge_atTop k] with n hn
        simp [u,Nat.lt_succ_of_le hn,not_lt.mpr hn]
      · rw [Real.norm_eq_abs]
        unfold u
        split
        · rw [abs_mul,abs_of_pos (dyadPos k)]
          exact mul_le_of_le_one_right (dyadPos k).le (exercise_6_2_21_b _ _)
        · simpa using (dyadPos k).le
    refine t.congr' (Eventually.of_forall fun n => ?_)
    rw [tsum_eq_sum (s := Finset.range (n+1)) (fun k hk => by simpa [u,Finset.mem_range] using
      (if_neg (show ¬k < n+1 by simpa using hk) :
        (if k < n+1 then dyad k*thinD n (x-e k) else 0) = 0))]
    exact Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.mp hk)
  · obtain ⟨j,rfl⟩ := e.surjective q
    have t : 0 < dust e (e j) := by rw [dustValue]; exact dyadPos j
    refine ⟨fun c => ?_,t.ne'⟩
    obtain ⟨d,p,h⟩ := Metric.continuousAt_iff.mp c _ t
    obtain ⟨y,i,l,r⟩ := exists_irrational_btwn (lt_add_of_pos_right (e j:ℝ) p)
    have k := h (x := y) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr l)]; linarith)
    simpa [Real.dist_eq,dustZero e i,abs_of_pos t] using k
abbrev RationalDerivativeDiscontinuities := exercise_6_2_21_e

end Lebl.BasicAnalysis1.Chapter06

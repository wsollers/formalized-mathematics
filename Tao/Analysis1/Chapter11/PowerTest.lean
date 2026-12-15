import Tao.Analysis1.Chapter11.IntegralTest
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Tao.Analysis1.Chapter11
open Set Chapter07

def powerTail (p x : ℝ) := 1 / (x+1)^p
def dyadic (n : ℕ) : ℝ := 2^n - 1

theorem powerAnti {p : ℝ} (d : 0 < p) : AntitoneOn (powerTail p) (Ici 0) := by
  intro x m y _ l
  have u : 0 < x+1 := by linarith [show 0 ≤ x from m]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos u _) (Real.rpow_le_rpow u.le
    (by linarith : x+1 ≤ y+1) d.le)

theorem tailPos (p x : ℝ) (m : x ∈ Ici (0:ℝ)) : 0 ≤ powerTail p x :=
  (one_div_pos.mpr (Real.rpow_pos_of_pos (show 0 < x+1 by linarith [show 0 ≤ x from m]) p)).le

theorem dyadicStep (n : ℕ) : 0 ≤ dyadic n ∧ dyadic n ≤ dyadic (n+1) ∧
    dyadic (n+1) - dyadic n = 2^n := by
  unfold dyadic; rw [pow_succ]
  have := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n)
  refine ⟨by linarith,by linarith,by ring⟩

theorem dyadicBound {p : ℝ} (d : 1 < p) : finiteArea (powerTail p) := by
  let r := (2:ℝ) / 2^p
  have a := powerAnti (show 0 < p by linarith)
  have e : r < 1 := by
    apply (div_lt_one (by positivity : (0:ℝ) < 2^p)).mpr
    simpa using Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num) d
  have k : 0 ≤ r := by unfold r; positivity
  have v (n : ℕ) : area (powerTail p) (dyadic n) ≤ ∑ i ∈ Finset.range n, r^i := by
    induction n with
    | zero => simp [dyadic,areaZero]
    | succ n ih =>
      obtain ⟨u,b,c⟩ := dyadicStep n
      have t := (antiBlock a u b).2
      have z : powerTail p (dyadic n) * (dyadic (n+1) - dyadic n) = r^n := by
        rw [c]; unfold powerTail dyadic r
        rw [sub_add_cancel,div_pow,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
          mul_comm (n:ℝ) p,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
        ring
      rw [z] at t
      rw [Finset.sum_range_succ]; linarith
  obtain ⟨L,m⟩ := summable_geometric_of_lt_one k e
  refine ⟨L,fun x h => ?_⟩
  obtain ⟨n,j⟩ := pow_unbounded_of_one_lt (x+1) (show (1:ℝ) < 2 by norm_num)
  have s : x ≤ dyadic n := by unfold dyadic; linarith
  exact (RI.subinterval (antiArea a _) (antiArea a x) (Icc_subset_Icc le_rfl s)
    (fun y l => tailPos p y l.1)).trans ((v n).trans
      (prefix_le_limit (a := fun i => r^i) (fun i => pow_nonneg k i)
        ((p187_l11_bridge (fun i => pow_nonneg k i) L).mpr m) n))

theorem harmonicAreas : ¬ finiteArea (powerTail 1) := by
  have v (n : ℕ) : (n:ℝ)/2 ≤ area (powerTail 1) (dyadic n) := by
    induction n with
    | zero => simp [dyadic,areaZero]
    | succ n ih =>
      obtain ⟨u,b,c⟩ := dyadicStep n
      have t := (antiBlock (powerAnti one_pos) u b).1
      have z : powerTail 1 (dyadic (n+1)) * (dyadic (n+1) - dyadic n) = 1/2 := by
        rw [c]; simp only [powerTail,dyadic,sub_add_cancel,Real.rpow_one,pow_succ]
        field_simp
      rw [z] at t
      push_cast; linarith
  rintro ⟨M,m⟩
  obtain ⟨n,k⟩ := exists_nat_gt (2*M)
  have d : 0 < dyadic (n+1) := by
    unfold dyadic; exact sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _))
  have b := v (n+1)
  push_cast at b; linarith [m _ d]

theorem corollary_11_6_5 (p : ℝ) :
    (1 < p → Absolute (fun n : ℕ => 1/((n:ℝ)+1)^p)) ∧
    (p ≤ 1 → ¬ SeriesConverges (fun n : ℕ => 1/((n:ℝ)+1)^p)) := by
  have t (q : ℝ) (n : ℕ) : 0 ≤ samples (powerTail q) n := tailPos q _ (Nat.cast_nonneg (α := ℝ) n)
  constructor
  · intro d
    exact (p187_l11 (t p)).mpr ((proposition_11_6_4 (powerAnti (by linarith : 0 < p))
      (tailPos p)).mpr (dyadicBound d))
  intro d h
  apply harmonicAreas
  apply (proposition_11_6_4 (powerAnti one_pos) (tailPos 1)).mp
  obtain ⟨M,u⟩ := (proposition_7_3_1 (t p)).mp h
  refine (proposition_7_3_1 (t 1)).mpr ⟨M,fun n => le_trans ?_ (u n)⟩
  apply Finset.sum_le_sum
  intro j _
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity : 0 < (j:ℝ)+1) p)
    (Real.rpow_le_rpow_of_exponent_le (by simp) d)
abbrev RealPowerSeriesThreshold := corollary_11_6_5
abbrev exercise_11_6_5 := corollary_11_6_5
abbrev PowerTestByDyadicIntegrals := exercise_11_6_5

end Tao.Analysis1.Chapter11

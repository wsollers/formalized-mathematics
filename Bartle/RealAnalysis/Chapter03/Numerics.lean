import Bartle.RealAnalysis.Chapter03.LogSeries
import Mathlib.NumberTheory.Real.Irrational

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Finset Topology

theorem harmonicWindow (n : ℕ) (h : 20 < n) :
    0.550 + Real.log n < p082_l26 n ∧ p082_l26 n < 0.61 + Real.log n := by
  have t := Real.strictMono_eulerMascheroniSeq (show 19 < n by omega)
  have u := Real.strictAnti_eulerMascheroniSeq' h
  have w : 3.547 < (harmonic 19:ℝ) ∧ (harmonic 20:ℝ) < 3.6 := by
    norm_num [harmonic,sum_range_succ]
  have e : Real.log 20 = Real.log 2+Real.log 2+Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  norm_num [Real.eulerMascheroniSeq,Real.eulerMascheroniSeq',show n ≠ 0 by omega] at t u
  have g := Real.log_le_log (by positivity : 0 < (n:ℝ)) (show (n:ℝ) ≤ n+1 by linarith)
  unfold p082_l26
  constructor <;> linarith [w.1,w.2,Real.log_two_lt_d9,Real.log_two_gt_d9,
    Real.log_five_lt_d9,Real.log_five_gt_d9]

-- 82:30-34 HarmonicDecimalEstimates
theorem p082_l33 : |p082_l26 50000-11.4| < 0.05 ∧ |p082_l26 100000-12.1| < 0.05 := by
  have h := harmonicWindow 50000 (by decide)
  have g := harmonicWindow 100000 (by decide)
  have a : Real.log 50000 = Real.log 5+4*Real.log 10 := by
    rw [show (50000:ℝ) = 5*10^4 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  have b : Real.log 100000 = 5*Real.log 10 := by
    rw [show (100000:ℝ) = 10^5 by norm_num,Real.log_pow]; norm_num
  norm_num only [Nat.cast_ofNat] at h g
  rw [abs_lt,abs_lt]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [h.1,h.2,g.1,g.2,Real.log_ten_eq,
    Real.log_two_lt_d9,Real.log_two_gt_d9,Real.log_five_lt_d9,Real.log_five_gt_d9]

def expPrefix (n : ℕ) : ℝ := ∑ k ∈ range (n+1), 1/(k.factorial:ℝ)

theorem expRemainder (n : ℕ) (hn : 2 ≤ n) :
    0 < (n.factorial:ℝ)*(Real.exp 1-expPrefix n) ∧
    (n.factorial:ℝ)*(Real.exp 1-expPrefix n) < 1 := by
  have l := (NormedSpace.expSeries_div_hasSum_exp (1:ℝ)).tendsto_sum_nat
  rw [← Real.exp_eq_exp_ℝ] at l
  simp only [one_pow] at l
  have m : StrictMono expPrefix := strictMono_nat_of_lt_succ fun k => by
    unfold expPrefix; rw [sum_range_succ _ (k+1)]; exact lt_add_of_pos_right _ (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)) : (0:ℝ) < _)
  have t : Lim expPrefix (Real.exp 1) := (tendsto_add_atTop_iff_nat (f := fun n => ∑ k ∈ range n, 1/(k.factorial:ℝ)) 1).mpr l
  have p : expPrefix (n+1) ≤ Real.exp 1 := ge_of_tendsto t
    ((eventually_ge_atTop (n+1)).mono fun _ e => m.monotone e)
  have e := Real.exp_bound' (x := 1) zero_le_one le_rfl (Nat.succ_pos n)
  simp only [one_pow,one_mul,Nat.cast_succ,Nat.factorial_succ n,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at e
  have r : Real.exp 1-expPrefix n ≤ ((n:ℝ)+1+1)/(((n:ℝ)+1)*n.factorial*(n+1)) := by
    unfold expPrefix; linarith
  refine ⟨mul_pos (by positivity) (sub_pos.mpr ((m (Nat.lt_succ_self _)).trans_le p)),
    (mul_le_mul_of_nonneg_left r (by positivity : (0:ℝ) ≤ n.factorial)).trans_lt ?_⟩
  have q : (2:ℝ) ≤ n := by exact_mod_cast hn
  field_simp; nlinarith

theorem integralPrefix (n : ℕ) : ∃ z : ℤ, (n.factorial:ℝ)*expPrefix n = z := by
  refine ⟨∑ k ∈ range (n+1), ((n.factorial/k.factorial:ℕ):ℤ),?_⟩
  rw [expPrefix,mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro k hk
  have h := Nat.factorial_dvd_factorial (show k ≤ n from Nat.le_of_lt_succ (mem_range.mp hk))
  rw [Int.cast_natCast,Nat.cast_div h (by positivity)]
  ring

-- 85:83-85 EulerIrrational
theorem p085_l84 : Irrational (Real.exp 1) := by
  apply (irrational_iff_ne_rational _).mpr
  intro a b hb e
  let n := b.natAbs+2
  have h : 2 ≤ n := by unfold n; omega
  have d : b.natAbs ∣ n.factorial := Nat.dvd_factorial (by omega) (by unfold n; omega)
  have r : b ∣ (n.factorial:ℤ) := by
    obtain ⟨k,hk⟩ := d
    rw [hk,Nat.cast_mul,Int.natCast_natAbs]
    apply dvd_mul_of_dvd_left
    rcases le_total 0 b with p|p
    · rw [abs_of_nonneg p]
    · rw [abs_of_nonpos p]; exact ⟨-1,by ring⟩
  obtain ⟨k,hk⟩ := r
  have w : (n.factorial:ℝ) = (b:ℝ)*k := by exact_mod_cast hk
  have z : (n.factorial:ℝ)*Real.exp 1 = ((k*a:ℤ):ℝ) := by
    rw [w,e,Int.cast_mul]
    have : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    field_simp
  obtain ⟨j,hj⟩ := integralPrefix n
  obtain ⟨p,q⟩ := expRemainder n h
  rw [mul_sub,z,hj] at p q
  have hp : (0:ℤ) < k*a-j := by exact_mod_cast p
  have hq : k*a-j < (1:ℤ) := by exact_mod_cast q
  omega

abbrev HarmonicDecimalEstimates := @p082_l33
abbrev EulerIrrational := @p085_l84

end
end Bartle.RealAnalysis.Chapter03

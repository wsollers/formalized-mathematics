import Lebl.BasicAnalysis1.Chapter01.DecimalEndpoints
import Mathlib.Data.Fintype.Pigeonhole

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter01
open Set
open scoped Classical

def p047_l66 (d : Decimal) := ∃ N P : ℕ, 0 < P ∧ ∀ n ≥ N, d n = d (n+P)
abbrev EventuallyRepeating := p047_l66

theorem p047_l74 {d : Decimal} {q r : ℕ} (hq : 0 < q) (ho : ordinary d)
    (n : ℕ) (hr : q * residual d n = r) :
    (d n).val = 10*r/q ∧ q * residual d (n+1) = (↑(10*r%q) : ℝ) := by
  have he := res_step d n
  norm_num at he
  have ae : (10:ℝ)*r = q * (d n).val + q * residual d (n+1) := by
    rw [← hr, ← mul_add, ← he]
    ring
  have lo : q*(d n).val ≤ 10*r := by
    exact_mod_cast (show (q : ℝ)*(d n).val ≤ 10*r by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (res_mem d (n+1)).1])
  have hi : 10*r < q*((d n).val+1) := by
    exact_mod_cast (show (10:ℝ)*r < q*((d n).val+1) by
      linarith [mul_lt_mul_of_pos_left (ho (n+1)) (show (0:ℝ) < q by positivity)])
  have hd : 10*r/q = (d n).val :=
    Nat.div_eq_of_lt_le (by simpa [Nat.mul_comm] using lo) (by simpa [Nat.mul_comm] using hi)
  have ht := Nat.div_add_mod (10*r) q
  rw [hd] at ht
  have ht' : (q : ℝ) * (d n).val + ↑(10*r%q) = 10*r := by exact_mod_cast ht
  exact ⟨hd.symm, by linarith⟩
abbrev LongDivisionStep := @p047_l74

private theorem shifted_eq (d : Decimal) (i j : ℕ) (h : residual d i = residual d j) :
    (fun k => d (k+i)) = (fun k => d (k+j)) := by
  have shift (l n : ℕ) : residual (fun k => d (k+l)) n = residual d (n+l) := by
    simp [residual, Nat.add_assoc]
  apply digit_ext h
  rcases decimal_sides d with hr | ho
  · exact .inl ⟨fun n => by rw [shift]; exact hr _, fun n => by rw [shift]; exact hr _⟩
  · exact .inr ⟨fun n => by rw [shift]; exact ho _, fun n => by rw [shift]; exact ho _⟩

private theorem repeats_from {d : Decimal} {i j : ℕ} (h : residual d i = residual d j)
    (hij : i < j) : ∀ n ≥ i, d n = d (n+(j-i)) := by
  intro n hn
  have e := congrFun (shifted_eq d i j h) (n-i)
  simpa only [show n-i+i = n by omega, show n-i+j = n+(j-i) by omega] using e

theorem exercise_1_5_7 (d : Decimal) {p : ℤ} {q : ℕ} (hq : 1 < q)
    (hx : Real.ofDigits d = (p : ℝ)/q) :
    ∃ N P : ℕ, N < q ∧ 0 < P ∧ P ≤ q-1 ∧ ∀ n ≥ N, d n = d (n+P) := by
  by_cases he : ∃ n < q, residual d n = 0 ∨ residual d n = 1
  · obtain ⟨n,hnq,hn⟩ := he
    refine ⟨n, 1, hnq, by decide, by omega, fun k hk => ?_⟩
    rcases hn with hn | hn
    · have h := (p046_l21 d n).1.mp hn
      exact (h _ hk).trans (h _ (by omega)).symm
    · have h := (p046_l21 d n).2.1.mp hn
      exact (h _ hk).trans (h _ (by omega)).symm
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have residues (i : Fin q) : ∃ r : Fin (q-1), (q:ℝ)*residual d i.val = (r.val:ℝ)+1 := by
    let n := i.val
    obtain ⟨m, _, hm⟩ := prefix_integer d n
    let z : ℤ := 10^n * p - q * m
    have hz : (z : ℝ) = q * residual d n := by
      unfold z
      push_cast
      rw [hx] at hm
      norm_num at hm
      field_simp at hm
      linarith
    have ht : 0 < residual d n :=
      lt_of_le_of_ne (res_mem d n).1 (fun h => he ⟨n,i.isLt,.inl h.symm⟩)
    have hu : residual d n < 1 :=
      lt_of_le_of_ne (res_mem d n).2 (fun h => he ⟨n,i.isLt,.inr h⟩)
    have h₁ : 0 < z := by exact_mod_cast (show (0:ℝ) < z by rw [hz]; positivity)
    have h₂ : z < (q : ℤ) := by
      exact_mod_cast (show (z:ℝ) < q by rw [hz]; simpa using mul_lt_mul_of_pos_left hu hp)
    refine ⟨⟨z.toNat-1, by omega⟩, ?_⟩
    rw [← hz]
    change (z:ℝ) = ↑(z.toNat-1) + 1
    exact_mod_cast (show z = ((z.toNat-1 : ℕ) : ℤ)+1 by omega)
  choose r hr using residues
  obtain ⟨i,j,hij,hij'⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp; omega)
  have e : residual d i.val = residual d j.val := by
    apply mul_left_cancel₀ hp.ne'
    rw [hr i, hr j, hij']
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j.val-i.val, i.isLt, by omega, by omega, repeats_from e h⟩
  · exact ⟨j, i.val-j.val, j.isLt, by omega, by omega, repeats_from e.symm h⟩
abbrev PeriodBoundByNonzeroRemainders := exercise_1_5_7

theorem proposition_1_5_3 (d : Decimal) (h : Real.ofDigits d ∈ range (Rat.cast : ℚ → ℝ)) :
    EventuallyRepeating d := by
  obtain ⟨r, hr⟩ := h
  have hp := r.den_pos
  have he : Real.ofDigits d = ((2*r.num : ℤ) : ℝ)/((2*r.den : ℕ) : ℝ) := by
    rw [← hr, Rat.cast_def]
    push_cast
    field_simp
  obtain ⟨N,P,_,hp',_,hP⟩ := exercise_1_5_7 d (by omega : 1 < 2*r.den) he
  exact ⟨N,P,hp',hP⟩
abbrev RationalDigitsRepeat := proposition_1_5_3

theorem p047_l63 (x : ℚ) (k : ℤ) (d : Decimal) (he : (x : ℝ) = k + Real.ofDigits d) :
    EventuallyRepeating d :=
  proposition_1_5_3 d ⟨x-k, by push_cast; linarith⟩
abbrev RepeatAfterAnyIntegerPart := p047_l63

theorem exercise_1_5_2 {d : Decimal} (h : EventuallyRepeating d) :
    Real.ofDigits d ∈ range (Rat.cast : ℚ → ℝ) := by
  obtain ⟨N,P,hp,hP⟩ := h
  have he : residual d N = residual d (N+P) := by
    unfold residual
    congr 1
    funext k
    rw [← Nat.add_assoc]
    exact hP _ (by omega)
  obtain ⟨m,_,hm⟩ := prefix_integer d N
  obtain ⟨k,_,hk⟩ := prefix_integer d (N+P)
  rw [he] at hm
  norm_num at hm hk
  have hd : (10:ℝ)^N < 10^(N+P) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  refine ⟨((k:ℚ)-m)/(10^(N+P)-10^N), ?_⟩
  push_cast
  apply (div_eq_iff (sub_pos.mpr hd).ne').mpr
  linarith
abbrev RepeatingDigitsAreRational := @exercise_1_5_2

def marker : ℕ → ℕ
  | 0 => 0
  | n+1 => marker n + n + 2

def sparse : Decimal := fun n => if n ∈ range marker then 1 else 0

theorem p048_l20 (N P : ℕ) (hp : 0 < P) :
    ∃ n ≥ N, sparse n = 1 ∧ ∀ i : ℕ, 0 < i → i ≤ P → sparse (n+i) = 0 := by
  have hm : StrictMono marker := strictMono_nat_of_lt_succ fun n => by rw [marker]; omega
  have hn (n : ℕ) : n ≤ marker n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [marker]; omega
  let k := N+P
  refine ⟨marker k, (show N ≤ k by unfold k; omega).trans (hn k),
    by simp [sparse], fun i hi hi' => ?_⟩
  have h : marker k+i ∉ range marker := by
    rintro ⟨j,hj⟩
    have h₁ : k < j := hm.lt_iff_lt.mp (by omega)
    have h₂ := hm.monotone (show k+1 ≤ j from h₁)
    rw [marker] at h₂
    unfold k at *
    omega
  simp [sparse,h]
abbrev IncreasingBlocksOfZeros := p048_l20

theorem example_1_5_4 : Irrational (Real.ofDigits sparse) := by
  intro h
  obtain ⟨N,P,hp,hP⟩ := proposition_1_5_3 sparse h
  obtain ⟨n,hn,h₁,h₀⟩ := p048_l20 N P hp
  exact (by decide : (1 : Fin 10) ≠ 0) (h₁.symm.trans ((hP n hn).trans (h₀ P hp le_rfl)))
abbrev SparseDecimalIrrational := example_1_5_4

end Lebl.BasicAnalysis1.Chapter01

import Bartle.RealAnalysis.Chapter02.DigitUniqueness
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Choose

/-! §2.5. Long division is a finite-state process. The initial remainder counts as state zero. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set Real
open scoped Classical

def p061_l45 (d : ℕ → Fin 10) (k m : ℕ) := 0 < m ∧ ∀ n ≥ k, d (n+m) = d n

def p061_l46 (d : ℕ → Fin 10) := ∃ k m, p061_l45 d k m

def p061_l47 (d : ℕ → Fin 10) (m : ℕ) := IsLeast {t | ∃ k, p061_l45 d k t} m

theorem p061_l47_least (d : ℕ → Fin 10) (h : p061_l46 d) : ∃! m, p061_l47 d m := by
  obtain ⟨k,m,t⟩ := h
  have e : ∃ j, ∃ i, p061_l45 d i j := ⟨m,k,t⟩
  have hl : p061_l47 d (Nat.find e) := ⟨Nat.find_spec e,fun _ hx => Nat.find_min' e hx⟩
  exact ⟨_,hl,fun _ hu => IsLeast.unique hu hl⟩

def p061_l49 (d : ℕ → Fin 10) := endsIn d 0

theorem p061_l50 (d : ℕ → Fin 10) (v : ℕ) (h : endsIn d v) : p061_l46 d ∧ p061_l47 d 1 := by
  obtain ⟨k,hk⟩ := h
  have t : p061_l45 d k 1 :=
    ⟨Nat.one_pos,fun n hn => Fin.ext ((hk _ (by omega)).trans (hk n hn).symm)⟩
  exact ⟨⟨k,1,t⟩,⟨k,t⟩,by rintro m ⟨j,hj⟩; exact hj.1⟩

variable {q : ℕ}

def nextRem (r : Fin q) : Fin q := ⟨(10*r.val)%q,Nat.mod_lt _ (by have := r.isLt; omega)⟩

def quotDigit (r : Fin q) : Fin 10 :=
  ⟨10*r.val/q,(Nat.div_lt_iff_lt_mul (by have := r.isLt; omega)).mpr
    (Nat.mul_lt_mul_of_pos_left r.isLt (by decide))⟩

def remAt (r : Fin q) : ℕ → Fin q
  | 0 => r
  | n+1 => nextRem (remAt r n)

def quotientDigits (r : Fin q) (n : ℕ) := quotDigit (remAt r n)

theorem p061_l56 (r : Fin q) (n : ℕ) :
    10^n*r.val = q*numeral (quotientDigits r) n + (remAt r n).val := by
  induction n with
  | zero => simp [remAt,numeral]
  | succ n ih =>
    have h := Nat.div_add_mod (10*(remAt r n).val) q
    rw [pow_succ',mul_assoc,ih,numeral,remAt]
    change 10 * _ = q*(10*_+10*(remAt r n).val/q)+(10*(remAt r n).val)%q
    rw [mul_add,mul_add q,add_assoc,h]
    ring

theorem p061_l57 (r : Fin q) : ofDigits (quotientDigits r) = (r.val : ℝ)/q := by
  have hq : 0 < q := by have := r.isLt; omega
  have hq' : 0 < (q : ℝ) := by positivity
  symm
  apply (p060_l69 (by decide) _ _).mp
  intro n
  have t : (10 : ℝ)^n * r.val = (q : ℝ) * numeral (quotientDigits r) n + (remAt r n).val := by
    exact_mod_cast p061_l56 r n
  have e := scalePrefix (by decide : 1 < 10) (quotientDigits r) n
  norm_num only [Nat.cast_ofNat] at e
  have u : ((remAt r n).val : ℝ) < q := by exact_mod_cast (remAt r n).isLt
  have l := Nat.cast_nonneg (α := ℝ) (remAt r n).val
  have k : 0 < (10 : ℝ)^n := by positivity
  constructor
  · apply (mul_le_mul_iff_right₀ k).mp
    rw [e,mul_div_assoc',le_div_iff₀ hq']; linarith
  · norm_num only [Nat.cast_ofNat]
    apply (mul_le_mul_iff_right₀ k).mp
    rw [mul_add,e,mul_inv_cancel₀ k.ne',mul_div_assoc',div_le_iff₀ hq']; linarith

theorem p061_l58 (r : Fin q) : ∃ i j : ℕ, i < j ∧ j ≤ q ∧
    remAt r i = remAt r j ∧ p061_l45 (quotientDigits r) i (j-i) := by
  obtain ⟨a,b,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (q+1) => remAt r i.val) (by simp)
  have ord : ∃ i j : ℕ, i < j ∧ j ≤ q ∧ remAt r i = remAt r j := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨a,b,l,by omega,h⟩
    · exact ⟨b,a,l,by omega,h.symm⟩
  obtain ⟨i,j,lt,u,e⟩ := ord
  refine ⟨i,j,lt,u,e,by omega,fun n hn => congrArg quotDigit ?_⟩
  change remAt r (n+(j-i)) = remAt r n
  induction n,hn using Nat.le_induction with
  | base => rw [Nat.add_sub_of_le lt.le,e]
  | succ n _ ih => rw [Nat.succ_add,remAt,remAt,ih]

private theorem rationalExpansion (d : ℕ → Fin 10) (h : ofDigits d ∈ range ((↑) : ℚ → ℝ)) :
    p061_l46 d := by
  rcases (ofDigits_le_one d).eq_or_lt with t|t
  · exact (p061_l50 d 9 ⟨0,(endDigits (by decide) d 0).2 (by change ofDigits d = 1; exact t)⟩).1
  obtain ⟨z,hz⟩ := h
  have hz0 : 0 ≤ z := by exact_mod_cast (hz.symm ▸ ofDigits_nonneg d : (0 : ℝ) ≤ (z : ℝ))
  have e : (z.num.natAbs : ℝ)/z.den = ofDigits d := by
    rw [← hz,Rat.cast_def,← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (Rat.num_nonneg.mpr hz0)]
  have lt : z.num.natAbs < z.den := by
    have hp := z.den_pos
    have k := (div_lt_iff₀ (show 0 < (z.den : ℝ) by positivity)).mp (e.trans_lt t)
    rw [one_mul] at k
    exact_mod_cast k
  let r : Fin z.den := ⟨z.num.natAbs,lt⟩
  have hd : ofDigits (quotientDigits r) = ofDigits d := (p061_l57 r).trans e
  by_cases eq : quotientDigits r = d
  · obtain ⟨i,j,_,_,_,cyc⟩ := p061_l58 r
    exact ⟨i,j-i,eq ▸ cyc⟩
  rcases oppositeEnds (by decide) _ _ hd eq with ⟨_,p⟩|⟨p,_⟩
  · exact (p061_l50 d _ p).1
  · exact (p061_l50 d _ p).1

theorem p061_l63 (d : ℕ → Fin 10) (k m : ℕ) (h : p061_l45 d k m) :
    ((10 : ℝ)^(k+m)-10^k)*ofDigits d = (numeral d (k+m) : ℝ) - numeral d k := by
  have he : tailAt d (k+m) = tailAt d k := by
    funext i; unfold tailAt; rw [← add_assoc]; exact h.2 _ (by omega)
  rw [sub_mul]
  have s := scaleDigits (by decide : 1 < 10) d (k+m)
  have t := scaleDigits (by decide : 1 < 10) d k
  rw [he] at s
  norm_num only [Nat.cast_ofNat] at s t
  linarith

theorem p061_l52 (B : ℕ) (d : ℕ → Fin 10) :
    (B+ofDigits d : ℝ) ∈ range ((↑) : ℚ → ℝ) ↔ p061_l46 d := by
  constructor
  · rintro ⟨r,hr⟩
    exact rationalExpansion d ⟨r-B,by push_cast; linarith⟩
  rintro ⟨k,m,h⟩
  have hk := pow_lt_pow_right₀ (show (1 : ℝ) < 10 by norm_num) (show k < k+m by have := h.1; omega)
  refine ⟨B+((numeral d (k+m) : ℚ) - numeral d k)/(10^(k+m)-10^k),?_⟩
  push_cast
  rw [add_right_inj,div_eq_iff (sub_pos.mpr hk).ne',mul_comm]
  exact (p061_l63 d k m h).symm

def p062_l30 (a : ℕ → ℕ → Fin 10) (i : ℕ) : Fin 10 := if 5 ≤ (a i i).val then 2 else 7

theorem p062_l38 (a : ℕ → ℕ → Fin 10) (n : ℕ) : ofDigits (p062_l30 a) ≠ ofDigits (a n) := by
  have ne : p062_l30 a ≠ a n := by
    intro h
    have k := congrArg (fun d : ℕ → Fin 10 => (d n).val) h
    dsimp [p062_l30] at k
    split at k <;> norm_num at k <;> omega
  intro h
  rcases oppositeEnds (by decide) _ _ h ne with ⟨⟨i,hi⟩,_⟩|⟨_,⟨i,hi⟩⟩ <;>
    have t := hi i le_rfl <;> unfold p062_l30 at t <;> split at t <;> norm_num at t

theorem theorem_2_5_5 : ¬ (Icc (0 : ℝ) 1).Countable := by
  intro h
  obtain ⟨x,hx⟩ := h.exists_eq_range ⟨0,by simp⟩
  have expansions (n : ℕ) : ∃ d : ℕ → Fin 10, ofDigits d = x n := by
    obtain ⟨d,e,_⟩ := p061_l13 (x n) (by rw [hx]; exact mem_range_self n)
    exact ⟨d,e⟩
  choose a ha using expansions
  have k : ofDigits (p062_l30 a) ∈ Icc (0 : ℝ) 1 := ⟨ofDigits_nonneg _,ofDigits_le_one _⟩
  rw [hx] at k
  obtain ⟨n,hn⟩ := k
  exact p062_l38 a n (hn.symm.trans (ha n).symm)

abbrev RepeatingBlock := @p061_l45
abbrev PeriodicDecimal := @p061_l46
abbrev DecimalPeriod := @p061_l47
abbrev LeastPeriod := @p061_l47_least
abbrev TerminatingDecimal := @p061_l49
abbrev ConstantTailPeriod := @p061_l50
abbrev DivisionInvariant := @p061_l56
abbrev DivisionValue := @p061_l57
abbrev RemainderCycle := @p061_l58
abbrev CancelRepeatedBlock := @p061_l63
abbrev RationalPeriodic := @p061_l52
abbrev DiagonalStream := @p062_l30
abbrev DiagonalAvoidance := @p062_l38
abbrev DecimalDiagonal := @theorem_2_5_5

end

end Bartle.RealAnalysis.Chapter02

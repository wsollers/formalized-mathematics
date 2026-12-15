import Zoerich.MathematicalAnalysis1.Chapter02.Positional
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Powerset

namespace Zoerich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set

def binaryMagnitudes := {x : ℝ | ∃ (p : ℤ) (m : ℕ), |p| ≤ 64 ∧ 2^34 ≤ m ∧ m < 2^35 ∧
  x = (2 : ℝ)^p * ((m : ℝ)/2^35)}

-- 90:32-47 exercise BinaryRange | Nonzero absolute magnitudes with a 35-bit normalized mantissa and signed exponent bounded by 64.
theorem exercise_2_2_25 : IsLeast binaryMagnitudes (1/36893488147419103232) ∧
    IsGreatest binaryMagnitudes 18446744073172680704 := by
  have h := (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).monotone
  constructor
  · refine ⟨⟨-64,2^34,by norm_num,le_rfl,by norm_num,by norm_num⟩,?_⟩
    rintro _ ⟨p,m,hp,l,u,rfl⟩
    have k : (2 : ℝ)^34 ≤ m := by exact_mod_cast l
    refine le_trans ?_ (mul_le_mul (h (abs_le.mp hp).1)
      (div_le_div_of_nonneg_right k (by positivity)) (by positivity) (by positivity))
    norm_num
  · refine ⟨⟨64,2^35-1,by norm_num,by norm_num,by norm_num,by norm_num⟩,?_⟩
    rintro _ ⟨p,m,hp,l,u,rfl⟩
    have k : (m : ℝ) ≤ 34359738367 := by exact_mod_cast (show m ≤ 34359738367 by omega)
    refine le_trans (mul_le_mul (h (abs_le.mp hp).2)
      (div_le_div_of_nonneg_right k (by positivity)) (by positivity) (by positivity)) ?_
    norm_num

-- 90:32-45 counterexample MantissaShift | Mantissa one half with exponent zero has order minus one by (2.4).
theorem exercise_2_2_25_obstruction : definition_2_2_10 2 (1/2) (-1) ∧
    ¬ definition_2_2_10 2 (1/2) 0 := by norm_num [definition_2_2_10]

-- 90:32-45 claim MantissaOrder | The machine exponent is the mathematical order plus one.
theorem exercise_2_2_25_corrected (p : ℤ) (t : ℝ) (h : 1/2 ≤ t) (k : t < 1) :
    definition_2_2_10 2 (2^p*t) (p-1) := by
  unfold definition_2_2_10
  rw [sub_add_cancel,zpow_sub₀ (by norm_num),zpow_one]
  have := show (0 : ℝ) < 2^p by positivity
  constructor <;> nlinarith

def six (s : List ℕ) := Nat.ofDigits 6 s.reverse

-- 90:48-48 exercise SenaryTable | Tensor of all two-digit products, tens and units in base six.
def exercise_2_2_26_a (i j : Fin 6) : ℕ × ℕ := (i.val*j.val/6,i.val*j.val%6)

-- 90:48-48 claim DecodeTable | All 36 cells are digit pairs with the required value.
theorem p090_l48 : ∀ i j : Fin 6, (exercise_2_2_26_a i j).1 < 6 ∧
    (exercise_2_2_26_a i j).2 < 6 ∧
    6*(exercise_2_2_26_a i j).1+(exercise_2_2_26_a i j).2 = i.val*j.val := by decide

-- 90:49-53 exercise SenaryProduct | Partial rows 4344, 3412, 532, then column shifts and decimal check.
theorem exercise_2_2_26_b :
    six [5,3,2]*5 = six [4,3,4,4] ∧ six [5,3,2]*4 = six [3,4,1,2] ∧
    six [4,3,4,4]+6*six [3,4,1,2]+36*six [5,3,2] = six [1,4,0,1,0,4] ∧
    six [5,3,2] = 200 ∧ six [1,4,5] = 65 ∧ 200*65 = six [1,4,0,1,0,4] := by decide

-- 91:4-7 exercise SenaryDivision | Divide the initial 130 by 25, bring down one, check 325 = 17·19 + 2.
theorem exercise_2_2_26_c :
    six [1,3,0] = 3*six [2,5]+3 ∧ six [3,1] = six [2,5]+2 ∧ 2 < six [2,5] ∧
    six [1,3,0,1] = six [2,5]*six [3,1]+2 ∧ six [1,3,0,1] = 325 ∧ 325 = 17*19+2 := by decide

-- 91:8-11 exercise AmbiguousSenarySign | Both the requested sum and the product indicated by the printed sign.
theorem exercise_2_2_26_d : six [4,0,5,2]+six [3,1,2,5] = six [1,1,2,2,1] ∧
    six [4,0,5,2]*six [3,1,2,5] = six [2,1,2,4,3,5,0,4] := by decide

-- 91:12-12 exercise HundredDigits | Binary 1100100 and ternary 10201 in most-significant-first order.
theorem exercise_2_2_27 : Nat.ofDigits 2 [0,0,1,0,0,1,1] = 100 ∧
    Nat.ofDigits 3 [1,0,2,0,1] = 100 := by decide

def balanced : List ℤ → ℤ
  | [] => 0
  | a::l => a + 3 * balanced l

-- 91:13-17 counterexample ExtraTernaryPlace | The ordinary one-digit integer two needs a carry in balanced notation.
theorem exercise_2_2_28_a_obstruction : Nat.ofDigits 3 [2] = 2 ∧
    (¬ ∃ d : ℤ, -1 ≤ d ∧ d ≤ 1 ∧ balanced [d] = 2) ∧ balanced [-1,1] = 2 := by
  simp [Nat.ofDigits,balanced]
  <;> omega

-- 91:13-17 exercise BalancedTernary | Allow a leading carry and recursively choose the residue in the symmetric digit set.
theorem exercise_2_2_28_a_corrected (z : ℤ) :
    ∃ l : List ℤ, balanced l = z ∧ ∀ d ∈ l, -1 ≤ d ∧ d ≤ 1 := by
  by_cases h : z = 0
  · exact ⟨[],by simp [balanced,h]⟩
  obtain ⟨l,e,k⟩ := exercise_2_2_28_a_corrected ((z+1)/3)
  refine ⟨(z+1)%3-1::l,by rw [balanced,e]; omega,?_⟩
  intro d hd
  rcases List.mem_cons.mp hd with rfl|hd
  · omega
  · exact k _ hd
termination_by z.natAbs
decreasing_by omega

def pan : Fin 13 → Fin 3 → ℤ :=
  ![![0,0,-1],![0,-1,1],![0,-1,0],![0,-1,-1],![-1,1,1],![-1,1,0],
    ![-1,1,-1],![1,0,-1],![1,0,0],![1,0,1],![-1,-1,1],![1,1,0],![0,0,0]]

-- 91:18-20 exercise BalanceWitness | Three equal-pan weighings separate 13 identities up to sign, or 12 identities with the sign.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exercise_2_2_28_b :
    (∀ j, ∑ i, pan i j = 0) ∧ (∀ i j, |pan i j| ≤ 1) ∧
    (∀ i k : Fin 13, (∀ j, pan i j = pan k j) → i = k) ∧
    (∀ i k : Fin 13, (∀ j, pan i j = -pan k j) → i = 12 ∧ k = 12) ∧
    (∀ j, pan 12 j = 0) := by decide

abbrev Leaves := Fin 2 → Fin 3

-- 91:18-20 claim BalanceUpperBound | A tipped branch distinguishes the two pans. After a level first result only the all-level path can coincide for opposite signs.
theorem p091_l18 (a u : ℕ) (tip : (Bool × Fin a) ↪ Leaves) (level : Bool × Fin u → Leaves)
    (detect : ∀ i j, level i = level j → i.2 = j.2)
    (splitSign : ∀ i, level (false,i) = level (true,i) → level (false,i) = fun _ => 0) :
    2*a+u ≤ 13 ∧ (Function.Injective level → 2*a+u ≤ 12) := by
  classical
  let tag (w : Bool × Fin u) : Leaves ⊕ Unit :=
    if w.1 = true ∧ level w = fun _ => 0 then Sum.inr () else Sum.inl (level w)
  have i : Function.Injective tag := by
    have diff (j : Fin u) : tag (false,j) ≠ tag (true,j) := by
      by_cases k : level (true,j) = (fun _ => 0)
      · simp [tag,k]
      · simp only [tag,Bool.false_eq_true,false_and,if_false,true_and,if_neg k,ne_eq,Sum.inl.injEq]
        exact fun h => k (h.symm.trans (splitSign j h))
    have erase (w : Bool × Fin u) :
        Sum.elim id (fun _ => (fun _ => 0 : Leaves)) (tag w) = level w := by
      unfold tag
      split
      · rename_i h; exact h.2.symm
      · rfl
    rintro ⟨p,j⟩ ⟨q,k⟩ e
    have t : j = k := detect (p,j) (q,k) (by rw [← erase (p,j),e,erase])
    subst k
    cases p <;> cases q
    · rfl
    · exact (diff j e).elim
    · exact (diff j e.symm).elim
    · rfl
  have t := Fintype.card_le_of_injective tip tip.injective
  have l := Fintype.card_le_of_injective tag i
  simp [Leaves,Fintype.card_fun] at t l
  refine ⟨by omega,fun p => ?_⟩
  have k := Fintype.card_le_of_injective level p
  simp [Leaves,Fintype.card_fun] at k
  omega

def response (heavy : Bool) (p : Fin 3) : Fin 3 :=
  if heavy then (if p = 0 then 0 else if p = 1 then 2 else 1) else p

def followUp {u : ℕ} (place : Fin u → Fin 3) (next : Fin 3 → Fin u → Fin 3)
    (w : Bool × Fin u) : Leaves :=
  let t := response w.1 (place w.2)
  ![t,response w.1 (next t w.2)]

-- 91:18-20 claim AdaptiveBalance | After a level first weighing, equal traces for both possible signs force two more level outcomes even for an adaptive final placement.
theorem p091_l19 (a u : ℕ) (tip : Bool × Fin a → Leaves)
    (place : Fin u → Fin 3) (next : Fin 3 → Fin u → Fin 3)
    (ht : ∀ i j, tip i = tip j → i = j)
    (hl : ∀ i j, followUp place next i = followUp place next j → i.2 = j.2) :
    2*a+u ≤ 13 ∧ (Function.Injective (followUp place next) → 2*a+u ≤ 12) := by
  apply p091_l18 a u ⟨tip,fun _ _ e => ht _ _ e⟩ (followUp place next) hl
  intro i h
  have fix : ∀ p : Fin 3, response false p = response true p → response false p = 0 := by decide
  have first : response false (place i) = response true (place i) := congrFun h 0
  have last : response false (next (response false (place i)) i) =
      response true (next (response true (place i)) i) := congrFun h 1
  rw [← first] at last
  funext j
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact fix _ first
  · exact fix _ last

-- 91:21-22 exercise TelephoneBits | Twenty-four binary answers suffice and fewer cannot encode all seven-place strings.
theorem exercise_2_2_29 (k : ℕ) : Nonempty ((Fin 7 → Fin 10) ↪ (Fin k → Bool)) ↔ 24 ≤ k := by
  rw [Function.Embedding.nonempty_iff_card_le]
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  constructor
  · intro h
    by_contra! e
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ 23 by omega)
    omega
  · intro h
    exact le_trans (by decide : 10^7 ≤ 2^24) (Nat.pow_le_pow_right (by decide) h)

-- 91:23-26 exercise TwentySymbols | Ten binary ranks beat two decimal ranks.
theorem exercise_2_2_30_a : 10^(20/10) = 100 ∧ 2^(20/2) = 1024 ∧ 100 < 1024 := by decide

-- 91:27-28 exercise RankBudget | Whole ranks use floor division; exact exponent when q divides the budget.
theorem exercise_2_2_30_b (q n : ℕ) (hq : 1 < q) :
    Fintype.card (Fin (n/q) → Fin q) = q^(n/q) ∧
    (q ∣ n → (q : ℝ)^((n : ℝ)/q) = (q : ℝ)^(n/q)) := by
  refine ⟨by simp,?_⟩
  rintro ⟨m,rfl⟩
  rw [Nat.mul_div_cancel_left _ (by omega),Nat.cast_mul,
    show (q : ℝ)*m/q = m by field_simp,Real.rpow_natCast]

-- 91:27-28 counterexample FractionalRanks | Three available digit symbols in radix two buy one whole rank, not three halves of a rank.
theorem exercise_2_2_30_b_obstruction :
    Fintype.card (Fin (3/2) → Fin 2) = 2 ∧ (2 : ℝ) < (2 : ℝ)^((3 : ℝ)/2) := by
  refine ⟨by simp,?_⟩
  simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (1 : ℝ) < 3/2)

-- 91:29-31 exercise RadixEfficiency | The discrete graph starts at one, rises through two to three and is nonincreasing thereafter.
theorem exercise_2_2_30_c (n : ℝ) (h : 0 < n) :
    let f := fun q : ℕ => (q : ℝ)^(n/(q : ℝ))
    f 1 = 1 ∧ f 1 < f 2 ∧ f 2 < f 3 ∧ AntitoneOn f (Ici 3) := by
  intro f
  have lg (q : ℕ) (p : 0 < q) : Real.log (f q) = n*(Real.log q/q) := by
    unfold f
    rw [Real.log_rpow (by positivity)]
    ring
  have v : f 1 = 1 := by simp [f]
  refine ⟨v,?_,?_,?_⟩
  · rw [v]
    exact Real.one_lt_rpow (by norm_num) (by positivity)
  · apply (Real.log_lt_log_iff (by unfold f; positivity) (by unfold f; positivity)).mp
    rw [lg 2 (by decide),lg 3 (by decide)]
    apply mul_lt_mul_of_pos_left _ h
    have t := Real.log_lt_log (show (0 : ℝ) < 2^3 by norm_num) (show (2 : ℝ)^3 < 3^2 by norm_num)
    rw [Real.log_pow,Real.log_pow] at t
    norm_num at t ⊢
    linarith
  · intro i hi j hj hij
    change 3 ≤ i at hi
    change 3 ≤ j at hj
    have ip : 0 < i := by omega
    have jp : 0 < j := by omega
    apply (Real.log_le_log_iff (by unfold f; positivity) (by unfold f; positivity)).mp
    rw [lg _ jp,lg _ ip]
    exact mul_le_mul_of_nonneg_left (Real.log_div_self_antitoneOn
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast hi))
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast hj)) (by exact_mod_cast hij)) h.le

abbrev BinaryRange := @exercise_2_2_25
abbrev MantissaShift := @exercise_2_2_25_obstruction
abbrev MantissaOrder := @exercise_2_2_25_corrected
abbrev SenaryTable := @exercise_2_2_26_a
abbrev DecodeTable := @p090_l48
abbrev SenaryProduct := @exercise_2_2_26_b
abbrev SenaryDivision := @exercise_2_2_26_c
abbrev AmbiguousSenarySign := @exercise_2_2_26_d
abbrev HundredDigits := @exercise_2_2_27
abbrev ExtraTernaryPlace := @exercise_2_2_28_a_obstruction
abbrev BalancedTernary := @exercise_2_2_28_a_corrected
abbrev BalanceWitness := @exercise_2_2_28_b
abbrev BalanceUpperBound := @p091_l18
abbrev AdaptiveBalance := @p091_l19
abbrev TelephoneBits := @exercise_2_2_29
abbrev TwentySymbols := @exercise_2_2_30_a
abbrev RankBudget := @exercise_2_2_30_b
abbrev FractionalRanks := @exercise_2_2_30_b_obstruction
abbrev RadixEfficiency := @exercise_2_2_30_c

end
end Zoerich.MathematicalAnalysis1.Chapter02

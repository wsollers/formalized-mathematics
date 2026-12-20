import Lebl.BasicAnalysis1.Chapter01.Expansions

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter01
open Set

abbrev Decimal := ℕ → Fin 10

theorem p045_l04 {b : ℕ} (hb : 1 < b) (d : ℕ → Fin b) (n : ℕ) :
    0 ≤ p044_l27 d n ∧
    p044_l27 d n ≤ 1 - ((b : ℝ)^n)⁻¹ ∧ 1 - ((b : ℝ)^n)⁻¹ < 1 := by
  have hb₀ := Fin.pos (d 0)
  let e : ℕ → Fin b := fun _ => ⟨b-1, Nat.sub_one_lt_of_lt hb⟩
  have he : Real.ofDigits e = 1 := Real.ofDigits_const_last_eq_one' hb
  have hs := splitDigits e n
  have hr : residual e n = 1 := he
  rw [hr, he, mul_one] at hs
  have hle : p044_l27 d n ≤ p044_l27 e n := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show (d i).val ≤ (e i).val by
      change (d i).val ≤ b-1
      have := (d i).isLt
      omega)
  exact ⟨Finset.sum_nonneg fun _ _ => Real.ofDigitsTerm_nonneg, by linarith,
    sub_lt_self _ (by positivity)⟩
abbrev SharpTruncationBound := @p045_l04

theorem p045_l55 {b : ℕ} (d : ℕ → Fin b) (h : regular d) (n : ℕ) :
    let t := (Real.ofDigits d - p044_l27 d n) * (b : ℝ)^(n+1)
    (d n).val < t ∧ t ≤ (d n).val + 1 ∧
      IsGreatest {j : ℤ | (j : ℝ) < t} (d n).val := by
  intro t
  have hb := Fin.pos (d n)
  have he : t = (d n).val + residual d (n+1) := by
    unfold t
    rw [splitDigits d n, add_sub_cancel_left, pow_succ, ← res_step d n]
    field_simp <;> ring
  have hl : ((d n).val : ℝ) < t := by linarith [h (n+1)]
  have hu : t ≤ (d n).val + 1 := by linarith [(res_mem d (n+1)).2]
  refine ⟨hl, hu, by simpa using hl, ?_⟩
  intro j hj
  have h' : j < ((d n).val : ℤ) + 1 := by
    exact_mod_cast (show (j : ℝ) < t from hj).trans_le hu
  omega
abbrev NextDigitByStrictGrid := @p045_l55

theorem p046_l21 (d : Decimal) (n : ℕ) :
    (residual d n = 0 ↔ ∀ k ≥ n, d k = 0) ∧
    (residual d n = 1 ↔ ∀ k ≥ n, d k = 9) ∧
    (p044_l27 d n = Real.ofDigits d ↔ residual d n = 0) := by
  have step0 (i : ℕ) (h : residual d i = 0) : d i = 0 ∧ residual d (i+1) = 0 := by
    have he := res_step d i
    have h₀ := (res_mem d (i+1)).1
    have h₁ := Nat.cast_nonneg (α := ℝ) (d i).val
    norm_num [h] at he
    exact ⟨Fin.ext (by change (d i).val = 0; exact_mod_cast (by linarith : ((d i).val : ℝ) = 0)),
      by linarith⟩
  have step1 (i : ℕ) (h : residual d i = 1) : d i = 9 ∧ residual d (i+1) = 1 := by
    have he := res_step d i
    have h₀ := (res_mem d (i+1)).2
    have h₁ : ((d i).val : ℝ) ≤ 9 := by
      exact_mod_cast (show (d i).val ≤ 9 by have := (d i).isLt; omega)
    norm_num [h] at he
    exact ⟨Fin.ext (by change (d i).val = 9; exact_mod_cast (by linarith : ((d i).val : ℝ) = 9)),
      by linarith⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h k hk
    refine (step0 k ?_).1
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ i _ ih => exact (step0 i ih).2
  · intro h
    have he : (fun i => d (i+n)) = (fun _ : ℕ => (0 : Fin 10)) :=
      funext fun i => h _ (Nat.le_add_left _ _)
    unfold residual
    rw [he]
    simp [Real.ofDigits, Real.ofDigitsTerm]
  · intro h k hk
    refine (step1 k ?_).1
    induction k, hk using Nat.le_induction with
    | base => exact h
    | succ i _ ih => exact (step1 i ih).2
  · intro h
    have he : (fun i => d (i+n)) = (fun _ : ℕ => Fin.last 9) :=
      funext fun i => h _ (Nat.le_add_left _ _)
    rw [residual, he, Real.ofDigits_const_last_eq_one]
  · rw [splitDigits d n, eq_comm, add_eq_left, mul_eq_zero]
    simp
abbrev DecimalEndpointTails := p046_l21

theorem p046_l23 (d : Decimal) :
    (Real.ofDigits d = 0 ↔ d = fun _ => 0) ∧ (Real.ofDigits d = 1 ↔ d = fun _ => 9) := by
  rw [← res_zero, (p046_l21 d 0).1, (p046_l21 d 0).2.1]
  simp [funext_iff]
abbrev UniqueEndpointStreams := p046_l23

theorem p046_l17 :
    let a : Decimal := fun i => if i = 0 then 4 else 9
    let b : Decimal := fun i => if i = 0 then 5 else 0
    a = strictDigits (1/2) 10 ∧ Real.ofDigits a = 1/2 ∧ Real.ofDigits b = 1/2 ∧ a ≠ b := by
  intro a b
  have ha : residual a 1 = 1 := (p046_l21 a 1).2.1.mpr (by intro i hi; simp [a, show i ≠ 0 by omega])
  have hb : residual b 1 = 0 := (p046_l21 b 1).1.mpr (by intro i hi; simp [b, show i ≠ 0 by omega])
  have ae : Real.ofDigits a = 1/2 := by
    rw [splitDigits a 1, ha]
    norm_num [p044_l27, Real.ofDigitsTerm, a]
  have be : Real.ofDigits b = 1/2 := by
    rw [splitDigits b 1, hb]
    norm_num [p044_l27, Real.ofDigitsTerm, b]
  have ar : regular a := by
    intro n
    by_contra! h
    have h' := (p046_l21 a n).1.mp (le_antisymm h (res_mem _ _).1) n le_rfl
    unfold a at h'
    split_ifs at h' <;> revert h' <;> decide
  have hs := strict_spec (by decide : 1 < 10) (show (1/2:ℝ) ∈ Ioc 0 1 by constructor <;> norm_num)
  exact ⟨digit_ext (ae.trans hs.1.symm) (.inl ⟨ar, hs.2⟩), ae, be,
    fun he => (by decide : (4 : Fin 10) ≠ 5) (congrFun he 0)⟩
abbrev TwoExpansionsOfHalf := p046_l17

theorem exercise_1_5_1 :
    let d : Decimal := fun _ => 9
    p044_l33 d 1 ∧ ∀ n, p044_l27 d n < 1 ∧ 1 ≤ p044_l27 d n + ((10 : ℝ)^n)⁻¹ := by
  intro d
  have he : Real.ofDigits d = 1 := Real.ofDigits_const_last_eq_one 9
  refine ⟨he ▸ p045_l29 (by decide : 1 < 10) d, fun n => ?_⟩
  have h := p045_l04 (by decide : 1 < 10) d n
  exact ⟨h.2.1.trans_lt h.2.2, he.symm.trans_le (by simpa using (digit_bounds d n).2)⟩
abbrev OneByNines := exercise_1_5_1

theorem decimal_sides (d : Decimal) : regular d ∨ ordinary d := by
  by_contra! h
  obtain ⟨ha,hb⟩ := h
  unfold regular at ha
  unfold ordinary at hb
  push Not at ha hb
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have h₀ := (p046_l21 d i).1.mp (le_antisymm hi (res_mem _ _).1) (max i j) (le_max_left _ _)
  have h₁ := (p046_l21 d j).2.1.mp (le_antisymm (res_mem _ _).2 hj) (max i j) (le_max_right _ _)
  exact (by decide : (0 : Fin 10) ≠ 9) (h₀.symm.trans h₁)

theorem finite_iff_tail (d : Decimal) : FiniteDecimal (Real.ofDigits d) ↔
    ∃ n, residual d n = 0 ∨ residual d n = 1 := by
  constructor
  · rintro ⟨m, n, he⟩
    obtain ⟨k, _, hk⟩ := prefix_integer d n
    have hm : (m : ℝ) = k + residual d n := by
      rw [← hk, he]; norm_num; field_simp
    have h₁ : k ≤ m := by exact_mod_cast (show (k : ℝ) ≤ m by linarith [(res_mem d n).1])
    have h₂ : m ≤ k+1 := by exact_mod_cast (show (m : ℝ) ≤ k+1 by linarith [(res_mem d n).2])
    refine ⟨n, ?_⟩
    rcases (show m = k ∨ m = k+1 by omega) with he | he <;> rw [he] at hm
    · left; linarith
    · right; push_cast at hm; linarith
  · rintro ⟨n, hn⟩
    obtain ⟨k, _, hk⟩ := prefix_integer d n
    norm_num at hk
    rcases hn with hn | hn
    · exact ⟨k, n, (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; simpa [hn] using hk)⟩
    · exact ⟨k+1, n, (eq_div_iff (by positivity)).mpr (by rw [mul_comm]; simpa [hn] using hk)⟩

theorem exercise_1_5_3 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    let E := {d : Decimal | Real.ofDigits d = x}
    (E.Nontrivial ↔ FiniteDecimal x) ∧
      (FiniteDecimal x → ∃ a b : Decimal, a ≠ b ∧ E = {a,b}) := by
  intro E
  let a := strictDigits x 10
  let b := Real.digits x 10
  have ha : Real.ofDigits a = x ∧ regular a := strict_spec (by decide) ⟨hx.1, hx.2.le⟩
  have hb : Real.ofDigits b = x ∧ ordinary b :=
    ⟨Real.ofDigits_digits (by decide) ⟨hx.1.le,hx.2⟩, ordinary_digits (by decide) ⟨hx.1.le,hx.2⟩⟩
  have pair : E = {a,b} := by
    ext d
    change Real.ofDigits d = x ↔ _
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hd
      rcases decimal_sides d with hr | ho
      · exact .inl (digit_ext (hd.trans ha.1.symm) (.inl ⟨hr, ha.2⟩))
      · exact .inr (digit_ext (hd.trans hb.1.symm) (.inr ⟨ho, hb.2⟩))
    · rintro (rfl | rfl)
      exacts [ha.1, hb.1]
  have diff (h : FiniteDecimal x) : a ≠ b := by
    intro he
    obtain ⟨n, hn⟩ := (finite_iff_tail a).mp (ha.1.symm ▸ h)
    rcases hn with hn | hn
    · exact (ha.2 n).ne' hn
    · rw [he] at hn; exact (hb.2 n).ne hn
  refine ⟨⟨?_, fun h => ⟨a, ha.1, b, hb.1, diff h⟩⟩, fun h => ⟨a,b,diff h,pair⟩⟩
  intro h
  by_contra hf
  have hreg : regular b := by
    intro n
    apply lt_of_le_of_ne (res_mem _ _).1
    intro he
    exact hf (hb.1 ▸ (finite_iff_tail b).mpr ⟨n,.inl he.symm⟩)
  have he := digit_ext (ha.1.trans hb.1.symm) (.inl ⟨ha.2,hreg⟩)
  simpa [pair, he] using h
abbrev ExactlyTwoForTerminatingDecimals := @exercise_1_5_3

theorem p048_l34 {x : ℝ} (hx : 0 ≤ x) :
    FiniteDecimal x ↔ ∃ m n : ℤ, x = (m : ℝ)/(10:ℝ)^n := by
  constructor
  · rintro ⟨m,n,h⟩
    exact ⟨m,n,by simpa using h⟩
  · rintro ⟨m,n,h⟩
    have hp : 0 ≤ m := by
      have : (0:ℝ) ≤ m := by rw [← (eq_div_iff (by positivity)).mp h]; positivity
      exact_mod_cast this
    have hm : (m : ℝ) = (m.toNat : ℝ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hp]
    rw [hm] at h
    cases n with
    | ofNat n => exact ⟨m.toNat,n,by simpa using h⟩
    | negSucc n =>
      refine ⟨m.toNat * 10^(n+1),0,?_⟩
      simpa [zpow_negSucc] using h
abbrev IntegerDecimalGrid := @p048_l34

end Lebl.BasicAnalysis1.Chapter01

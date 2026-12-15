import Bartle.RealAnalysis.Chapter02.Expansions

/-! §2.5. Ambiguity occurs exactly at internal cuts, not at the outside endpoints. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set Real
open scoped Classical
variable {b : ℕ}

theorem tailStep (hb : 1 < b) (d : ℕ → Fin b) (n : ℕ) :
    (b : ℝ)*ofDigits (tailAt d n) = (d n).val + ofDigits (tailAt d (n+1)) := by
  have h := scaleDigits hb (tailAt d n) 1
  have e : tailAt (tailAt d n) 1 = tailAt d (n+1) := by
    funext i; unfold tailAt; congr 1; omega
  simpa [e,numeral,show tailAt d n 0 = d n by simp [tailAt]] using h

theorem endDigits (hb : 1 < b) (d : ℕ → Fin b) (n : ℕ) :
    (ofDigits (tailAt d n) = 0 → ∀ i ≥ n, (d i).val = 0) ∧
    (ofDigits (tailAt d n) = 1 → ∀ i ≥ n, (d i).val = b-1) := by
  have step (i : ℕ) :
      (ofDigits (tailAt d i) = 0 → (d i).val = 0 ∧ ofDigits (tailAt d (i+1)) = 0) ∧
      (ofDigits (tailAt d i) = 1 → (d i).val = b-1 ∧ ofDigits (tailAt d (i+1)) = 1) := by
    have e := tailStep hb d i
    have h0 := ofDigits_nonneg (tailAt d (i+1))
    have h1 := ofDigits_le_one (tailAt d (i+1))
    have hd : ((d i).val : ℝ)+1 ≤ b := by exact_mod_cast (d i).isLt
    constructor
    · intro h; rw [h,mul_zero] at e
      have k := Nat.cast_nonneg (α := ℝ) (d i).val
      exact ⟨by exact_mod_cast (show ((d i).val : ℝ) = 0 by linarith),by linarith⟩
    · intro h; rw [h,mul_one] at e
      have k : (d i).val+1 = b := by
        exact_mod_cast (show ((d i).val : ℝ)+1 = b by linarith)
      exact ⟨by omega,by linarith⟩
  constructor
  · intro h i hi
    suffices e : ofDigits (tailAt d i) = 0 from ((step i).1 e).1
    induction i,hi using Nat.le_induction with
    | base => exact h
    | succ i _ ih => exact ((step i).1 ih).2
  · intro h i hi
    suffices e : ofDigits (tailAt d i) = 1 from ((step i).2 e).1
    induction i,hi using Nat.le_induction with
    | base => exact h
    | succ i _ ih => exact ((step i).2 ih).2

def digitFork (d e : ℕ → Fin b) (n : ℕ) : Prop :=
  (∀ i < n, d i = e i) ∧ (d n).val+1 = (e n).val ∧
  (∀ i ≥ n+1, (d i).val = b-1) ∧ (∀ i ≥ n+1, (e i).val = 0)

private theorem forkAt (hb : 1 < b) (d e : ℕ → Fin b) (n : ℕ)
    (h : ofDigits d = ofDigits e) (k : ∀ i < n, d i = e i) (lt : (d n).val < (e n).val) :
    digitFork d e n ∧ (b : ℝ)^(n+1)*ofDigits e = (numeral e (n+1) : ℝ) := by
  have same : p060_l44 d n = p060_l44 e n :=
    Finset.sum_congr rfl fun i hi => by simp [ofDigitsTerm,k i (Finset.mem_range.mp hi)]
  have eq : ofDigits (tailAt d n) = ofDigits (tailAt e n) := by
    have bp : 0 < b := by omega
    rw [ofDigits_eq_sum_add_ofDigits d n,ofDigits_eq_sum_add_ofDigits e n] at h
    change p060_l44 d n + _ = p060_l44 e n + _ at h
    rw [same] at h
    exact mul_left_cancel₀ (by positivity : ((b : ℝ)^n)⁻¹ ≠ 0) (add_left_cancel h)
  have t := tailStep hb d n
  rw [eq,tailStep hb e n] at t
  have l := ofDigits_nonneg (tailAt e (n+1))
  have r := ofDigits_le_one (tailAt d (n+1))
  have le : ((d n).val : ℝ)+1 ≤ (e n).val := by exact_mod_cast lt
  have he : ofDigits (tailAt e (n+1)) = 0 := by linarith
  have hd : ofDigits (tailAt d (n+1)) = 1 := by linarith
  have ha : (d n).val+1 = (e n).val := by
    exact_mod_cast (show ((d n).val : ℝ)+1 = (e n).val by linarith)
  exact ⟨⟨k,ha,(endDigits hb d _).2 hd,(endDigits hb e _).1 he⟩,
    by rw [scaleDigits hb e,he,add_zero]⟩

theorem p060_l48 (hb : 1 < b) (d e : ℕ → Fin b) (h : ofDigits d = ofDigits e) (ne : d ≠ e) :
    ∃ n, (digitFork d e n ∧ (b : ℝ)^(n+1)*ofDigits e = (numeral e (n+1) : ℝ)) ∨
      (digitFork e d n ∧ (b : ℝ)^(n+1)*ofDigits d = (numeral d (n+1) : ℝ)) := by
  classical
  have he : ∃ i, d i ≠ e i := by by_contra! e; exact ne (funext e)
  let n := Nat.find he
  have hd : (d n).val ≠ (e n).val := fun t => Nat.find_spec he (Fin.ext t)
  have k (i) (hi : i < n) : d i = e i := not_not.mp (Nat.find_min he hi)
  refine ⟨n,?_⟩
  rcases lt_or_gt_of_ne hd with l|l
  · exact Or.inl (forkAt hb d e n h k l)
  · exact Or.inr (forkAt hb e d n h.symm (fun i hi => (k i hi).symm) l)

def endsIn (d : ℕ → Fin b) (v : ℕ) : Prop := ∃ n, ∀ i ≥ n, (d i).val = v

theorem sameEnd (d : ℕ → Fin b) {v w : ℕ} (h : endsIn d v) (k : endsIn d w) : v = w := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := k
  exact (hn (max n m) (le_max_left _ _)).symm.trans (hm _ (le_max_right _ _))

theorem oppositeEnds (hb : 1 < b) (d e : ℕ → Fin b) (h : ofDigits d = ofDigits e) (ne : d ≠ e) :
    endsIn d (b-1) ∧ endsIn e 0 ∨ endsIn e (b-1) ∧ endsIn d 0 := by
  obtain ⟨n,⟨⟨_,_,l,u⟩,_⟩|⟨⟨_,_,l,u⟩,_⟩⟩ := p060_l48 hb d e h ne
  · exact .inl ⟨⟨_,l⟩,⟨_,u⟩⟩
  · exact .inr ⟨⟨_,l⟩,⟨_,u⟩⟩

theorem equalWithSameEnd (hb : 1 < b) (d e : ℕ → Fin b) (v : ℕ)
    (hd : endsIn d v) (he : endsIn e v) (h : ofDigits d = ofDigits e) : d = e := by
  by_contra ne
  rcases oppositeEnds hb d e h ne with ⟨p,q⟩|⟨p,q⟩
  · have := (sameEnd _ p hd).trans (sameEnd _ he q); omega
  · have := (sameEnd _ p he).trans (sameEnd _ hd q); omega

private theorem gridZero (hb : 1 < b) (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1)
    (n m : ℕ) (h : (b : ℝ)^n*x = m) :
    ∃ d : ℕ → Fin b, ofDigits d = x ∧ endsIn d 0 := by
  haveI : NeZero b := ⟨by omega⟩
  let d := digits x b
  have e : ofDigits d = x := ofDigits_digits hb hx
  have t : (b : ℝ)^n * p060_l44 d n = (m : ℝ) := by
    simpa only [p060_l44, d, h, Nat.floor_natCast] using ofDigits_digits_sum_eq (b := b) hx n
  have k := scaleDigits hb d n
  rw [e,h,← scalePrefix hb d n,t] at k
  exact ⟨d,e,n,(endDigits hb d n).1 (by linarith)⟩

private theorem digitComplement (hb : 1 < b) (d : ℕ → Fin b) (h : endsIn d 0) :
    ∃ e : ℕ → Fin b, ofDigits d + ofDigits e = 1 ∧ endsIn e (b-1) := by
  let e : ℕ → Fin b := fun i => ⟨b-1-(d i).val,by omega⟩
  let u : ℕ → Fin b := fun _ => ⟨b-1,by omega⟩
  obtain ⟨n,hn⟩ := h
  refine ⟨e,?_,n,fun i hi => by simp [e,hn i hi]⟩
  have h1 : ofDigits u = 1 := ofDigits_const_last_eq_one' hb
  rw [← h1,ofDigits,ofDigits,ofDigits,← (summable_ofDigitsTerm (digits := d)).tsum_add
    (summable_ofDigitsTerm (digits := e))]
  apply tsum_congr
  intro i
  have t : (d i).val + (e i).val = (u i).val := by
    have := (d i).isLt
    dsimp [e,u]; omega
  rw [ofDigitsTerm,ofDigitsTerm,ofDigitsTerm,← add_mul,← Nat.cast_add,t]

def twoChoices (b : ℕ) (x : ℝ) : Prop :=
  ∃ d e : ℕ → Fin b, d ≠ e ∧ ofDigits d = x ∧ ofDigits e = x ∧ endsIn d 0 ∧
    endsIn e (b-1) ∧ ∀ f : ℕ → Fin b, ofDigits f = x → f = d ∨ f = e

theorem p061_l36 (hb : 1 < b) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (n m : ℕ) (h : (b : ℝ)^n*x = m) : twoChoices b x := by
  obtain ⟨d,hd,h0⟩ := gridZero hb x ⟨hx.1.le,hx.2⟩ n m h
  have t : m ≤ b^n := by
    have k : (m : ℝ) ≤ (b : ℝ)^n := by rw [← h]; exact mul_le_of_le_one_right (by positivity) hx.2.le
    exact_mod_cast k
  have s : (b : ℝ)^n*(1-x) = ((b^n-m : ℕ) : ℝ) := by
    rw [Nat.cast_sub t,Nat.cast_pow,mul_sub,mul_one,h]
  obtain ⟨f,hf,hf0⟩ := gridZero hb (1-x) ⟨sub_nonneg.mpr hx.2.le,by linarith [hx.1]⟩ n _ s
  obtain ⟨e,he,h1⟩ := digitComplement hb f hf0
  have eq : ofDigits e = x := by linarith
  refine ⟨d,e,?_,hd,eq,h0,h1,?_⟩
  · rintro rfl; have := sameEnd _ h0 h1; omega
  intro g hg
  by_cases k : g = d
  · exact .inl k
  rcases oppositeEnds hb g d (hg.trans hd.symm) k with ⟨p,_⟩|⟨p,_⟩
  · exact .inr (equalWithSameEnd hb _ _ _ p h1 (hg.trans eq.symm))
  · have := sameEnd _ p h0; omega

private theorem reducedFork (hb : 1 < b) (d e : ℕ → Fin b) (n : ℕ)
    (h : digitFork d e n) : ¬ b ∣ numeral e (n+1) := by
  have lo := h.2.1
  have hi := (e n).isLt
  rw [numeral,Nat.dvd_add_right (dvd_mul_right _ _)]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hi

theorem p061_l33_corrected (hb : 1 < b) (x : ℝ) :
    (∃ d e : ℕ → Fin b, d ≠ e ∧ ofDigits d = x ∧ ofDigits e = x) ↔
      ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ m < b^n ∧ ¬ b ∣ m ∧ (b : ℝ)^n*x = m := by
  have bp : 0 < b := by omega
  constructor
  · rintro ⟨d,e,ne,hd,he⟩
    have hx : x ∈ Icc (0 : ℝ) 1 := by rw [← hd]; exact ⟨ofDigits_nonneg d,ofDigits_le_one d⟩
    obtain ⟨n,k⟩ := p060_l48 hb d e (hd.trans he.symm) ne
    have aux (m : ℕ) (r : ¬ b ∣ m) (t : (b : ℝ)^(n+1)*x = m) :
        0 < m ∧ m < b^(n+1) := by
      have l : (m : ℝ) ≤ (b : ℝ)^(n+1) := by rw [← t]; exact mul_le_of_le_one_right (by positivity) hx.2
      have u : m ≤ b^(n+1) := by exact_mod_cast l
      exact ⟨Nat.pos_of_ne_zero (by rintro rfl; exact r (dvd_zero _)),
        u.lt_of_ne (by rintro rfl; exact r (dvd_pow_self _ (by omega)))⟩
    rcases k with ⟨f,t⟩|⟨f,t⟩
    · rw [he] at t
      have r := reducedFork hb _ _ _ f
      exact ⟨n+1,_,by omega,(aux _ r t).1,(aux _ r t).2,r,t⟩
    · rw [hd] at t
      have r := reducedFork hb _ _ _ f
      exact ⟨n+1,_,by omega,(aux _ r t).1,(aux _ r t).2,r,t⟩
  · rintro ⟨n,m,_,hm,hu,_,e⟩
    have k : 0 < (b : ℝ)^n := by positivity
    have hx : x ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · apply (mul_lt_mul_iff_right₀ k).mp; rw [mul_zero,e]; positivity
      · apply (mul_lt_mul_iff_right₀ k).mp; rw [mul_one,e]; exact_mod_cast hu
    obtain ⟨d,f,ne,hd,hf,_⟩ := p061_l36 hb x hx n m e
    exact ⟨d,f,ne,hd,hf⟩

theorem p060_l62 (x : ℝ) (h : x ∈ Icc (0 : ℝ) 1) :
    if ∃ n m : ℕ, 0 < n ∧ Odd m ∧ x = m/(2 : ℝ)^n then twoChoices 2 x
    else ∃! d : ℕ → Fin 2, ofDigits d = x := by
  classical
  split
  · rename_i k
    obtain ⟨n,m,hn,ho,e⟩ := k
    have t : ((2 : ℕ) : ℝ)^n*x = m := by rw [e]; norm_num; field_simp
    have nd : ¬ 2 ∣ m := by rwa [← even_iff_two_dvd,Nat.not_even_iff_odd]
    have hx : x ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · exact h.1.lt_of_ne fun he => nd (by
          rw [← he,mul_zero] at t
          have m0 : m = 0 := by exact_mod_cast t.symm
          rw [m0]; exact dvd_zero _)
      · exact h.2.lt_of_ne fun he => nd (by
          rw [he,mul_one] at t
          have me : m = 2^n := by exact_mod_cast t.symm
          rw [me]; exact dvd_pow_self _ hn.ne')
    exact p061_l36 (by decide) x hx n m t
  · rename_i k
    obtain ⟨d,hd,_⟩ := p060_l57 x h
    refine ⟨d,hd,fun e he => ?_⟩
    by_contra ne
    obtain ⟨n,m,hn,_,_,r,t⟩ := (p061_l33_corrected (b := 2) (by decide) x).mp ⟨e,d,ne,he,hd⟩
    apply k
    refine ⟨n,m,hn,by rwa [← Nat.not_even_iff_odd,even_iff_two_dvd],?_⟩
    rw [eq_div_iff (by positivity),mul_comm]
    simpa using t

theorem p061_l33_counterexample :
    (1 : ℝ) = 10/10^1 ∧ ∀ d : ℕ → Fin 10, ofDigits d = 1 → ∀ i, (d i).val = 9 := by
  refine ⟨by norm_num,fun d h i => ?_⟩
  exact (endDigits (by decide) d 0).2 (by change ofDigits d = 1; exact h) i (Nat.zero_le _)

theorem p061_l35 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    if ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ m < 10^n ∧ (10 : ℝ)^n*x = m then twoChoices 10 x
    else ∃! d : ℕ → Fin 10, ofDigits d = x := by
  split
  · rename_i h
    obtain ⟨n,m,_,hm,hu,t⟩ := h
    have k : 0 < (10 : ℝ)^n := by positivity
    have hi : x ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · apply (mul_lt_mul_iff_right₀ k).mp; rw [mul_zero,t]; positivity
      · apply (mul_lt_mul_iff_right₀ k).mp; rw [mul_one,t]; exact_mod_cast hu
    exact p061_l36 (by decide) x hi n m (by simpa using t)
  · rename_i h
    obtain ⟨d,hd,_⟩ := p061_l13 x hx
    refine ⟨d,hd,fun e he => ?_⟩
    by_contra ne
    obtain ⟨n,m,hn,hm,hu,_,t⟩ := (p061_l33_corrected (b := 10) (by decide) x).mp ⟨e,d,ne,he,hd⟩
    exact h ⟨n,m,hn,hm,hu,by simpa using t⟩

abbrev FirstDisagreement := @p060_l48
abbrev TwoAtSubdivision := @p061_l36
abbrev ReducedSubdivision := @p061_l33_corrected
abbrev BinaryAlternatives := @p060_l62
abbrev DecimalEndpoint := @p061_l33_counterexample
abbrev DecimalAlternatives := @p061_l35

end

end Bartle.RealAnalysis.Chapter02

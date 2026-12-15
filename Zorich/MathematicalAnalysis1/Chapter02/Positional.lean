import Zorich.MathematicalAnalysis1.Chapter02.Line
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Topology.Order.MonotoneConvergence

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set Filter Topology

-- 83:4-18 claim GeometricGrowth | Positive powers eventually beat every bound; reciprocal powers tend to zero.
theorem p083_l04 {q : ℝ} (hq : 1 < q) : StrictMono (fun i : ℤ => q^i) ∧
    Tendsto (fun n : ℕ => q^n) atTop atTop ∧ Tendsto (fun n : ℕ => 1/q^n) atTop (𝓝 0) :=
  ⟨zpow_right_strictMono₀ hq,tendsto_pow_atTop_atTop_of_one_lt hq,
    by simpa [one_div, Pi.inv_def] using (tendsto_pow_atTop_atTop_of_one_lt hq).inv_tendsto_atTop⟩

-- 83:27-33 definition PositionalOrder | (2.4) integer order, lower power included.
def definition_2_2_10 (q x : ℝ) (p : ℤ) := q^p ≤ x ∧ x < q^(p+1)

-- 83:27-31 claim UniqueOrder | The order cell is unique for every real base greater than one.
theorem formula_2_4 {q x : ℝ} (hq : 1 < q) (hx : 0 < x) : ∃! p, definition_2_2_10 q x p := by
  obtain ⟨p,h⟩ := exists_mem_Ico_zpow hx hq
  have m := (p083_l04 hq).1.monotone
  refine ⟨p,h,fun j k => ?_⟩
  rcases lt_trichotomy j p with a|a|a
  · exact (k.2.not_ge ((m (show j+1 ≤ p by omega)).trans h.1)).elim
  · exact a
  · exact (h.2.not_ge ((m (show p+1 ≤ j by omega)).trans k.1)).elim

-- 82:53-83:26 lemma GeometricCell | The original index is one larger than the order.
theorem lemma_2_2 {q x : ℝ} (hq : 1 < q) (hx : 0 < x) : ∃! k : ℤ, q^(k-1) ≤ x ∧ x < q^k := by
  obtain ⟨p,h,u⟩ := formula_2_4 hq hx
  refine ⟨p+1,by simpa [definition_2_2_10] using h,fun k hk => ?_⟩
  have := u (k-1) (by simpa [definition_2_2_10] using hk)
  omega

variable {q : ℕ} [NeZero q]

-- 83:27-38 counterexample RealBaseException | Real orders do not imply the stated digit alphabet: base three halves already has too small an upper digit bound.
theorem p083_l38_obstruction : definition_2_2_10 (3/2) 1 0 ∧
    ¬ ∃ i : ℕ, 1 ≤ i ∧ (i : ℝ) ≤ 3/2-1 := by
  refine ⟨by norm_num [definition_2_2_10],?_⟩
  rintro ⟨i,p,t⟩
  linarith [show (1 : ℝ) ≤ i by exact_mod_cast p]

-- 83:34-84:7 claim DigitStep | (2.5–6) divide the residual by the new place value; the leading digit cannot vanish.
theorem formula_2_5_6 (x r w : ℝ) (hw : 0 < w) (h : r ≤ x) (k : x < r+q*w) :
    ∃! d : Fin q, r+d.val*w ≤ x ∧ x < r+d.val*w+w ∧ (r+w ≤ x → d.val ≠ 0) := by
  let t := (x-r)/w
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h) hw.le
  have bound : t < q := (div_lt_iff₀ hw).mpr (by linarith)
  have a := (le_div_iff₀ hw).mp (Nat.floor_le ht)
  have b := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one t)
  refine ⟨⟨⌊t⌋₊,by exact_mod_cast (Nat.floor_le ht).trans_lt bound⟩, ?_, ?_⟩
  · dsimp
    refine ⟨by linarith,by linarith,fun p e => ?_⟩
    rw [e] at b
    norm_num at b
    linarith
  · rintro d ⟨l,u,_⟩
    apply Fin.ext
    exact ((Nat.floor_eq_iff ht).mpr
      ⟨(le_div_iff₀ hw).mpr (by linarith),(div_lt_iff₀ hw).mpr (by linarith)⟩).symm

-- 84:8-13 definition DigitPrefix | (2.7) normalize by q^(p+1); prefix length n+1 runs from rank p to p−n.
def formula_2_7 (d : ℕ → Fin q) (n : ℕ) := ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i

def upperCode (d : ℕ → Fin q) (n : ℕ) := formula_2_7 d n + ((q : ℝ)^n)⁻¹
def regularCode (d : ℕ → Fin q) := ∀ k : ℕ, ∃ i ≥ k, (d i).val + 1 < q

-- 84:14-25 claim PrefixBound | (2.8) a lower approximation with strictly less than one unit of error.
theorem formula_2_8 {x : ℝ} (h : x ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    x ∈ Ico (formula_2_7 (Real.digits x q) n) (upperCode (Real.digits x q) n) := by
  refine ⟨Real.sum_ofDigitsTerm_digits_le h n,?_⟩
  have := NeZero.pos q
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (q : ℝ)^n by positivity)
  rw [upperCode,formula_2_7,mul_add,Real.ofDigits_digits_sum_eq h,
    mul_inv_cancel₀ (by positivity)]
  exact Nat.lt_floor_add_one _

-- 84:26-34 example RadixExamples | Two decimal positions of the point and the binary example.
theorem p084_l26 : (123.45 : ℝ) = 10^2+2*10+3+4/10+5/10^2 ∧
    (0.00123 : ℝ) = 1/10^3+2/10^4+3/10^5 ∧ (8.125 : ℝ) = 2^3+1/2^3 := by norm_num

lemma nextCode (d : ℕ → Fin q) (n : ℕ) :
    upperCode d n - upperCode d (n+1) = ((q : ℝ) - ((d n).val+1))/q^(n+1) := by
  have := NeZero.pos q
  simp only [upperCode,formula_2_7,Finset.sum_range_succ]
  generalize ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i = S
  simp only [Real.ofDigitsTerm,pow_succ]
  field_simp
  <;> ring

lemma upperAnti (d : ℕ → Fin q) : Antitone (upperCode d) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [← sub_nonneg, nextCode]
  exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.succ_le_of_lt (d n).isLt)) (by positivity)

-- 85:4-20 claim NinesTail | (2.9) consecutive maximal digits keep the upper endpoint fixed.
theorem formula_2_9 (d : ℕ → Fin q) (k n : ℕ) (h : k ≤ n)
    (m : ∀ i, k ≤ i → i < n → (d i).val + 1 = q) :
    formula_2_7 d n = upperCode d k - ((q : ℝ)^n)⁻¹ := by
  suffices upperCode d n = upperCode d k by rw [← this,upperCode,add_sub_cancel_right]
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have e : ((d n).val : ℝ)+1 = q := by exact_mod_cast m n h (by omega)
    have t := nextCode d n
    rw [e,sub_self,zero_div] at t
    exact (sub_eq_zero.mp t).symm.trans (ih fun i a b => m i a (by omega))

-- 85:28-41 claim StrictUpperDrop | (2.10) any smaller digit strictly decreases the upper approximation.
theorem formula_2_10 (d : ℕ → Fin q) {i k n : ℕ} (a : k ≤ i) (b : i < n)
    (h : (d i).val+1 < q) : upperCode d n < upperCode d k := by
  refine lt_of_le_of_lt (upperAnti d (show i+1 ≤ n from b))
    (lt_of_lt_of_le ?_ (upperAnti d a))
  rw [← sub_pos,nextCode]
  have := NeZero.pos q
  exact div_pos (sub_pos.mpr (by exact_mod_cast h)) (by positivity)

-- 85:42-61 theorem PrefixSqueeze | (2.11) extremal limits agree, with strict separation at every upper endpoint for regular codes.
theorem formula_2_11 (hq : 1 < q) (d : ℕ → Fin q) :
    Monotone (formula_2_7 d) ∧ Antitone (upperCode d) ∧
    IsLUB (range (formula_2_7 d)) (Real.ofDigits d) ∧
    IsGLB (range (upperCode d)) (Real.ofDigits d) ∧
    (regularCode d ↔ ∀ n, Real.ofDigits d < upperCode d n) := by
  have m : Monotone (formula_2_7 d) :=
    monotone_nat_of_le_succ fun n => by
      rw [formula_2_7,formula_2_7,Finset.sum_range_succ]
      exact le_add_of_nonneg_right Real.ofDigitsTerm_nonneg
  have l : Tendsto (formula_2_7 d) atTop (𝓝 (Real.ofDigits d)) :=
    Real.summable_ofDigitsTerm.hasSum.tendsto_sum_nat
  have u : Tendsto (upperCode d) atTop (𝓝 (Real.ofDigits d)) := by
    change Tendsto (fun n => formula_2_7 d n + _) _ _
    simpa [upperCode,one_div] using l.add (p083_l04 (show (1 : ℝ) < q by exact_mod_cast hq)).2.2
  refine ⟨m,upperAnti d,⟨forall_mem_range.mpr (m.ge_of_tendsto l),
    fun _ h => le_of_tendsto l (Eventually.of_forall fun i => h (mem_range_self i))⟩,
    ⟨forall_mem_range.mpr ((upperAnti d).le_of_tendsto u),
    fun _ h => ge_of_tendsto u (Eventually.of_forall fun i => h (mem_range_self i))⟩,?_⟩
  constructor
  · intro r k
    obtain ⟨i,h,e⟩ := r k
    exact ((upperAnti d).le_of_tendsto u (i+1)).trans_lt (formula_2_10 d h (by omega) e)
  · intro h k
    by_contra! z
    obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop k).and (u.eventually (Iio_mem_nhds (h k)))).exists
    change upperCode d n < upperCode d k at hn'
    have e := formula_2_9 d k n hn fun i a _ => le_antisymm (d i).isLt (z i a)
    exact hn'.ne (by rw [upperCode,e,sub_add_cancel])

-- 84:41-85:27 claim NoFinalNines | The greedy algorithm can never end in an infinite string of maximal digits.
theorem p084_l41 (hq : 1 < q) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    regularCode (Real.digits x q) := by
  apply (formula_2_11 hq _).2.2.2.2.mpr
  rw [Real.ofDigits_digits hq hx]
  exact fun n => (formula_2_8 hx n).2

-- 84:35-40 exercise UniquePrefixCode | Half-open inequalities determine every successive digit from the preceding prefix.
theorem p084_l35 (d e : ℕ → Fin q) (x : ℝ)
    (h : ∀ n, x ∈ Ico (formula_2_7 d n) (upperCode d n))
    (k : ∀ n, x ∈ Ico (formula_2_7 e n) (upperCode e n)) : d = e := by
  have := NeZero.pos q
  have step (n : ℕ) (a : formula_2_7 d n = formula_2_7 e n) : d n = e n := by
    have b := h (n+1)
    have c := k (n+1)
    simp only [upperCode,formula_2_7,Finset.sum_range_succ,Real.ofDigitsTerm,mem_Ico] at b c
    simp only [formula_2_7,Real.ofDigitsTerm] at a
    rw [a] at b
    have p : 0 < ((q : ℝ)^(n+1))⁻¹ := by positivity
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with l|l
    · have t : ((d n).val : ℝ)+1 ≤ (e n).val := by exact_mod_cast Nat.succ_le_of_lt l
      linarith [mul_le_mul_of_nonneg_right t p.le]
    · have t : ((e n).val : ℝ)+1 ≤ (d n).val := by exact_mod_cast Nat.succ_le_of_lt l
      linarith [mul_le_mul_of_nonneg_right t p.le]
  funext n
  apply step
  induction n with
  | zero => simp [formula_2_7]
  | succ n ih =>
    have eq := step n ih
    have succ (s : ℕ → Fin q) :
        formula_2_7 s (n+1) = formula_2_7 s n + Real.ofDigitsTerm s n :=
      Finset.sum_range_succ _ _
    rw [succ d,succ e,ih]
    simp [Real.ofDigitsTerm,eq]

-- 85:62-86:6 theorem RegularRadix | Normalized regular words correspond bijectively to the half-open unit interval.
theorem p085_l62 (hq : 1 < q) :
    BijOn Real.ofDigits {d : ℕ → Fin q | regularCode d} (Ico (0 : ℝ) 1) := by
  have cell (d : ℕ → Fin q) (h : regularCode d) (n : ℕ) :
      Real.ofDigits d ∈ Ico (formula_2_7 d n) (upperCode d n) :=
    ⟨(formula_2_11 hq d).2.2.1.1 (mem_range_self n),(formula_2_11 hq d).2.2.2.2.mp h n⟩
  refine ⟨fun d h => by simpa [formula_2_7,upperCode] using cell d h 0,?_,?_⟩
  · intro d hd e he t
    exact p084_l35 d e _ (cell d hd) (by rw [t]; exact cell e he)
  · exact fun x h => ⟨_,p084_l41 hq h,Real.ofDigits_digits hq h⟩

def validMantissa (d : ℕ → Fin q) := regularCode d ∧ 0 < (d 0).val

lemma codeOrder (hq : 1 < q) (d : ℕ → Fin q) (p : ℤ) (k : regularCode d) :
    definition_2_2_10 q ((q : ℝ)^(p+1)*Real.ofDigits d) p ↔ 0 < (d 0).val := by
  have pos : (0 : ℝ) < q := by positivity
  have low := (formula_2_11 hq d).2.2.1.1 (mem_range_self 1)
  have high := (formula_2_11 hq d).2.2.2.2.mp k 1
  simp only [formula_2_7,upperCode,Finset.range_one,Finset.sum_singleton,Real.ofDigitsTerm,
    zero_add,pow_one] at low high
  have u := ((p085_l62 hq).mapsTo k).2
  have l : (q : ℝ)^(p+1)*(q : ℝ)⁻¹ = (q : ℝ)^p := by
    rw [zpow_add₀ pos.ne',zpow_one,mul_assoc,mul_inv_cancel₀ pos.ne',mul_one]
  constructor
  · intro a
    by_contra! b
    rw [Nat.eq_zero_of_le_zero b,Nat.cast_zero,zero_mul,zero_add] at high
    exact a.1.not_gt ((mul_lt_mul_of_pos_left high (by positivity : 0 < (q : ℝ)^(p+1))).trans_eq l)
  · intro b
    have z : (1 : ℝ) ≤ (d 0).val := by exact_mod_cast b
    exact ⟨l.symm.trans_le (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left (by positivity) z).trans low) (by positivity)),
      mul_lt_of_lt_one_right (by positivity) u⟩

-- 85:62-86:11 theorem PositiveWords | Restore the integer order and require a nonzero first digit. Each positive input has exactly one such regular code.
theorem p085_l63 (hq : 1 < q) (x : ℝ) (hx : 0 < x) :
    ∃! z : ℤ × (ℕ → Fin q), validMantissa z.2 ∧ (q : ℝ)^(z.1+1)*Real.ofDigits z.2 = x := by
  obtain ⟨p,h,t⟩ := formula_2_4 (by exact_mod_cast hq : (1 : ℝ) < q) hx
  have pos : 0 < (q : ℝ)^(p+1) := by positivity
  have k : x/(q : ℝ)^(p+1) ∈ Ico (0 : ℝ) 1 := ⟨by positivity,(div_lt_one pos).mpr h.2⟩
  obtain ⟨d,r,e⟩ := (p085_l62 hq).surjOn k
  have v : (q : ℝ)^(p+1)*Real.ofDigits d = x := by rw [e]; field_simp
  refine ⟨(p,d),⟨⟨r,(codeOrder hq d p r).mp (by rw [v]; exact h)⟩,v⟩,?_⟩
  rintro ⟨m,w⟩ ⟨⟨a,b⟩,f⟩
  change (q : ℝ)^(m+1)*Real.ofDigits w = x at f
  have o := (codeOrder hq w m a).mpr b
  rw [f] at o
  have s := t m o
  subst m
  exact Prod.ext rfl ((p085_l62 hq).injOn a r (mul_left_cancel₀ pos.ne' (f.trans v.symm)))

-- 82:48-52 claim RationalPrefixLimit | Finite prefixes are rational and converge to the represented value.
theorem p082_l48 (d : ℕ → Fin q) :
    (∀ n, formula_2_7 d n ∈ range (Rat.cast : ℚ → ℝ)) ∧
    Tendsto (formula_2_7 d) atTop (𝓝 (Real.ofDigits d)) := by
  refine ⟨fun n => ?_,Real.summable_ofDigitsTerm.hasSum.tendsto_sum_nat⟩
  exact ⟨∑ i ∈ Finset.range n, ((d i).val : ℚ)*((q : ℚ)^(i+1))⁻¹,
    by simp [formula_2_7,Real.ofDigitsTerm]⟩

-- 86:7-11 claim SignedWords | Zero has the zero stream; nonzero reals have unique magnitude codes with their prescribed signs.
theorem p086_l08 (hq : 1 < q) (x : ℝ) :
    Real.ofDigits (fun _ => (0 : Fin q)) = 0 ∧
    (x ≠ 0 → ∃! z : ℤ × (ℕ → Fin q), validMantissa z.2 ∧
      (if x < 0 then -1 else 1 : ℝ) * ((q : ℝ)^(z.1+1)*Real.ofDigits z.2) = x) := by
  refine ⟨by simp [Real.ofDigits,Real.ofDigitsTerm],fun h => ?_⟩
  rcases lt_or_gt_of_ne h with e|e
  · simpa [e,abs_of_neg e,neg_eq_iff_eq_neg] using p085_l63 hq |x| (abs_pos.mpr h)
  · simpa [not_lt.mpr e.le,abs_of_pos e] using p085_l63 hq |x| (abs_pos.mpr h)

-- 86:7-22 claim SignedTruncation | Restoring the sign and scale gives an absolute error below one unit at the retained rank, including zero.
theorem p086_l07 (x t : ℝ) (ht : 0 < t) (hx : |x| < t) (n : ℕ) :
    let r := t * formula_2_7 (Real.digits (|x|/t) q) n
    |x - (if x < 0 then -r else r)| < t*((q : ℝ)^n)⁻¹ := by
  intro r
  have h := formula_2_8 (q := q) (show |x|/t ∈ Ico (0 : ℝ) 1 from
    ⟨by positivity,(div_lt_one ht).mpr hx⟩) n
  have a : r ≤ |x| := by unfold r; rw [mul_comm]; exact (le_div_iff₀ ht).mp h.1
  have b := (div_lt_iff₀ ht).mp h.2
  unfold upperCode at b
  unfold r at *
  split <;> rename_i c
  · rw [abs_of_neg c] at a b ⊢
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  · rw [abs_of_nonneg (not_lt.mp c)] at a b ⊢
    rw [abs_of_nonneg (by linarith)]
    nlinarith

-- 86:23-36 counterexample UnstableCarry | Complementary truncations of one third and two thirds add to just below one at every positive precision.
theorem p086_l29_obstruction (n : ℕ) :
    let t := ((10 : ℝ)^n)⁻¹
    (1-t)/3 + 2*(1-t)/3 = 1-t ∧ 1-t < 1 ∧
    |1/3-(1-t)/3| < t ∧ |2/3-2*(1-t)/3| < t := by
  intro t
  have p : 0 < t := by unfold t; positivity
  rw [abs_lt,abs_lt]
  exact ⟨by ring,by linarith,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

-- 86:29-36 claim ActualDecimalCarry | Decimal strings of threes and sixes give the two approximations by the finite geometric recurrence.
theorem p086_l31 (n : ℕ) :
    formula_2_7 (fun _ => (3 : Fin 10)) n = (1-((10 : ℝ)^n)⁻¹)/3 ∧
    formula_2_7 (fun _ => (6 : Fin 10)) n = 2*(1-((10 : ℝ)^n)⁻¹)/3 := by
  induction n with
  | zero => norm_num [formula_2_7]
  | succ n ih =>
    have step (d : ℕ → Fin 10) :
        formula_2_7 d (n+1) = formula_2_7 d n+(d n).val*((10 : ℝ)^(n+1))⁻¹ := by
      simp [formula_2_7,Real.ofDigitsTerm,Finset.sum_range_succ]
    rw [step,step (fun _ => (6 : Fin 10)),ih.1,ih.2,pow_succ]
    norm_num
    constructor <;> field_simp <;> ring

-- 86:29-36 counterexample ProductCarry | Multiplying the finite string of threes by three has the same unresolved units carry as adding the complementary prefixes.
theorem p086_l32 (n : ℕ) :
    let a := formula_2_7 (fun _ => (3 : Fin 10)) n
    let b := formula_2_7 (fun _ => (6 : Fin 10)) n
    3*a = a+b ∧ 3*a < 1 ∧ (3 : ℝ)*(1/3) = 1 ∧ (1/3 : ℝ)+2/3 = 1 := by
  dsimp only
  rw [(p086_l31 n).1,(p086_l31 n).2]
  have : 0 < ((10 : ℝ)^n)⁻¹ := by positivity
  exact ⟨by ring,by linarith,by norm_num,by norm_num⟩

-- 86:29-36 claim StableInteriorDigits | Convergent arithmetic stabilizes in each fixed place cell whose boundary misses the result.
theorem p086_l29_corrected (u v : ℕ → ℝ) (x y a b : ℝ) (h : Tendsto u atTop (𝓝 x))
    (k : Tendsto v atTop (𝓝 y)) :
    (x+y ∈ Ioo a b → ∀ᶠ n in atTop, u n+v n ∈ Ico a b) ∧
    (x*y ∈ Ioo a b → ∀ᶠ n in atTop, u n*v n ∈ Ico a b) :=
  ⟨fun t => (h.add k).eventually (Ico_mem_nhds t.1 t.2),
    fun t => (h.mul k).eventually (Ico_mem_nhds t.1 t.2)⟩

-- 86:37-43 counterexample DoubleCut | Both placements of zero satisfy the bare cut conditions but produce the same separator.
theorem p086_l39_obstruction : Iio (0 : ℚ) ≠ Iic 0 ∧
    (∀ a ∈ Iio (0 : ℚ), ∀ b ∈ Ici 0, a < b) ∧ (∀ a ∈ Iic (0 : ℚ), ∀ b ∈ Ioi 0, a < b) :=
  ⟨fun e => by have : (0 : ℚ) ∈ Iio 0 := e.symm ▸ self_mem_Iic; exact lt_irrefl (0 : ℚ) this,
    fun _ h _ k => lt_of_lt_of_le h k,fun _ h _ k => lt_of_le_of_lt h k⟩

-- 86:37-43 claim FixedCutConvention | Fixing equality on the left gives an injective representation by rational cuts.
theorem p086_l39_corrected : Function.Injective (fun x : ℝ => {q : ℚ | (q : ℝ) ≤ x}) := by
  intro x y e
  apply le_antisymm <;> by_contra! h
  · obtain ⟨q,a,b⟩ := exists_rat_btwn h
    exact a.not_ge ((Set.ext_iff.mp e q).mp b.le)
  · obtain ⟨q,a,b⟩ := exists_rat_btwn h
    exact a.not_ge ((Set.ext_iff.mp e q).mpr b.le)

-- 86:37-43 claim NormalizedCutRealization | Every proper lower class whose complement has no first member represents a unique real with equality assigned to the lower side.
theorem p086_l41 (A : Set ℚ) (lo : A.Nonempty) (hi : Aᶜ.Nonempty)
    (sep : ∀ a ∈ A, ∀ b ∉ A, a < b) (round : ∀ b ∉ A, ∃ c ∉ A, c < b) :
    ∃! x : ℝ, {q : ℚ | (q : ℝ) ≤ x} = A := by
  obtain ⟨a,ha⟩ := lo
  obtain ⟨b,hb⟩ := hi
  let S := (Rat.cast : ℚ → ℝ) '' A
  have nonempty : S.Nonempty := ⟨a,a,ha,rfl⟩
  have ub (c : ℚ) (hc : c ∉ A) : (c : ℝ) ∈ upperBounds S := by
    rintro _ ⟨u,hu,rfl⟩
    exact_mod_cast (sep u hu c hc).le
  have e : {u : ℚ | (u : ℝ) ≤ sSup S} = A := by
    ext u
    constructor
    · intro h
      by_contra k
      obtain ⟨c,hc,t⟩ := round u k
      exact (show (c : ℝ) < u by exact_mod_cast t).not_ge
        (le_trans h (csSup_le nonempty (ub c hc)))
    · intro h
      exact le_csSup (show BddAbove S from ⟨b,ub b hb⟩) ⟨u,h,rfl⟩
  exact ⟨sSup S,e,fun _ f => p086_l39_corrected (f.trans e.symm)⟩

abbrev GeometricGrowth := @p083_l04
abbrev PositionalOrder := @definition_2_2_10
abbrev UniqueOrder := @formula_2_4
abbrev GeometricCell := @lemma_2_2
abbrev RealBaseException := @p083_l38_obstruction
abbrev DigitStep := @formula_2_5_6
abbrev DigitPrefix := @formula_2_7
abbrev PrefixBound := @formula_2_8
abbrev RadixExamples := @p084_l26
abbrev NinesTail := @formula_2_9
abbrev StrictUpperDrop := @formula_2_10
abbrev PrefixSqueeze := @formula_2_11
abbrev NoFinalNines := @p084_l41
abbrev UniquePrefixCode := @p084_l35
abbrev RegularRadix := @p085_l62
abbrev PositiveWords := @p085_l63
abbrev RationalPrefixLimit := @p082_l48
abbrev SignedWords := @p086_l08
abbrev SignedTruncation := @p086_l07
abbrev UnstableCarry := @p086_l29_obstruction
abbrev ActualDecimalCarry := @p086_l31
abbrev ProductCarry := @p086_l32
abbrev StableInteriorDigits := @p086_l29_corrected
abbrev DoubleCut := @p086_l39_obstruction
abbrev FixedCutConvention := @p086_l39_corrected
abbrev NormalizedCutRealization := @p086_l41

end
end Zorich.MathematicalAnalysis1.Chapter02

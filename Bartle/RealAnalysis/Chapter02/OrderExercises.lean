import Bartle.RealAnalysis.Chapter02.Order

/-! §2.1. Sign tests, epsilon arguments and exponent comparisons. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section

theorem exercise_2_1_10_a (a b c d : ℝ) (h : a < b) (k : c ≤ d) : a+c < b+d := by linarith

theorem hint_2_1_10_a (a b c d : ℝ) (h : a < b) (k : c < d) :
    a+c < b+c ∧ b+c < b+d := by constructor <;> linarith

theorem exercise_2_1_10_b (a b c d : ℝ) (ha : 0 < a) (h : a < b) (hc : 0 ≤ c) (k : c ≤ d) :
    0 ≤ a*c ∧ a*c ≤ b*d := ⟨mul_nonneg ha.le hc,mul_le_mul h.le k hc (ha.trans h).le⟩

theorem exercise_2_1_11_a (a : ℝ) (h : 0 < a) : 0 < 1/a ∧ 1/(1/a) = a := by simp [h]

theorem exercise_2_1_11_b (a b : ℝ) (h : a < b) : a < (a+b)/2 ∧ (a+b)/2 < b := by
  constructor <;> linarith

theorem exercise_2_1_12 :
    (∃ a b c d : ℝ, 0 < a ∧ a < b ∧ c < d ∧ d < 0 ∧ a*c < b*d) ∧
    (∃ a b c d : ℝ, 0 < a ∧ a < b ∧ c < d ∧ d < 0 ∧ b*d < a*c) :=
  ⟨⟨1,2,-3,-1,by norm_num⟩,⟨1,3,-2,-1,by norm_num⟩⟩

theorem hint_2_1_13 (a b : ℝ) (h : a ≠ 0) : 0 < a^2+b^2 :=
  add_pos_of_pos_of_nonneg (theorem_2_1_8_a _ h) (sq_nonneg b)

theorem exercise_2_1_13 (a b : ℝ) : a^2+b^2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor <;> by_contra he
    · exact (hint_2_1_13 a b he).ne' h
    · exact (hint_2_1_13 b a he).ne' ((add_comm _ _).trans h)
  · rintro ⟨rfl,rfl⟩; norm_num

theorem exercise_2_1_14 (a b : ℝ) (ha : 0 ≤ a) (h : a < b) : a^2 ≤ a*b ∧ a*b < b^2 := by
  rw [sq,sq]
  exact ⟨mul_le_mul_of_nonneg_left h.le ha,mul_lt_mul_of_pos_right h (ha.trans_lt h)⟩

theorem exercise_2_1_14_counterexample :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ¬ (a^2 < a*b ∧ a*b < b^2) := ⟨0,1,by norm_num⟩

theorem hint_2_1_15_a (a b : ℝ) (ha : 0 < a) (h : a < b) :
    0 < a^2 ∧ a^2 < a*b ∧ a*b < b^2 :=
  ⟨pow_pos ha _,by rw [sq]; exact mul_lt_mul_of_pos_left h ha,(exercise_2_1_14 _ _ ha.le h).2⟩

theorem exercise_2_1_15_a (a b : ℝ) (ha : 0 < a) (h : a < b) :
    a < Real.sqrt (a*b) ∧ Real.sqrt (a*b) < b := by
  obtain ⟨hp,hl,hu⟩ := hint_2_1_15_a _ _ ha h
  simpa only [Real.sqrt_sq ha.le,Real.sqrt_sq (ha.trans h).le] using
    And.intro (Real.sqrt_lt_sqrt hp.le hl) (Real.sqrt_lt_sqrt (hp.trans hl).le hu)

theorem exercise_2_1_15_b (a b : ℝ) (ha : 0 < a) (h : a < b) : 1/b < 1/a :=
  one_div_lt_one_div_of_lt ha h

theorem exercise_2_1_16_a (x : ℝ) : 3*x+4 < x^2 ↔ 4 < x ∨ x < -1 := by
  rw [← sub_pos,show x^2-(3*x+4) = (x-4)*(x+1) by ring,mul_pos_iff]; grind

theorem exercise_2_1_16_b (x : ℝ) :
    1 < x^2 ∧ x^2 < 4 ↔ 1 < x ∧ x < 2 ∨ -2 < x ∧ x < -1 := by
  have e : x^2 < 4 ↔ 0 < 4-x^2 := sub_pos.symm
  rw [← sub_pos,e,show x^2-1 = (x-1)*(x+1) by ring,
    show 4-x^2 = (2-x)*(2+x) by ring,mul_pos_iff,mul_pos_iff]; grind

theorem exercise_2_1_16_c (x : ℝ) : x ≠ 0 ∧ 1/x < x ↔ -1 < x ∧ x < 0 ∨ 1 < x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [div_lt_iff_of_neg h,← sub_pos,show 1-x*x = (1-x)*(1+x) by ring,mul_pos_iff]; grind
  · subst x; norm_num
  · rw [div_lt_iff₀ h,← sub_pos,show x*x-1 = (x-1)*(x+1) by ring,mul_pos_iff]; grind

theorem exercise_2_1_16_d (x : ℝ) : x ≠ 0 ∧ 1/x < x^2 ↔ x < 0 ∨ 1 < x := by
  rcases lt_trichotomy x 0 with h|h|h
  · exact iff_of_true ⟨h.ne,(one_div_neg.mpr h).trans_le (sq_nonneg x)⟩ (.inl h)
  · subst x; norm_num
  · have hs : 0 < x^2+x+1 := by positivity
    rw [div_lt_iff₀ h,← sub_pos,show x^2*x-1 = (x-1)*(x^2+x+1) by ring,
      mul_pos_iff_of_pos_right hs]; grind

theorem exercise_2_1_17 (a : ℝ) (h : 0 ≤ a) (k : ∀ ε > 0, a ≤ ε) : a = 0 :=
  remark_2_1_9 a h k

theorem exercise_2_1_18 (a b : ℝ) (h : ∀ ε > 0, a ≤ b+ε) : a ≤ b := by
  by_contra! k
  linarith [h _ (half_pos (sub_pos.mpr k))]

theorem hint_2_1_19 (a b : ℝ) : (a^2+b^2)/2-((a+b)/2)^2 = (a-b)^2/4 := by ring

theorem exercise_2_1_19 (a b : ℝ) : ((a+b)/2)^2 ≤ (a^2+b^2)/2 ∧
    (((a+b)/2)^2 = (a^2+b^2)/2 ↔ a = b) := by
  have e := hint_2_1_19 a b
  refine ⟨by nlinarith [sq_nonneg (a-b)],⟨fun h => ?_,?_⟩⟩
  · by_contra k; linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr k)]
  · rintro rfl; ring

theorem exercise_2_1_20_a (c : ℝ) (h : 0 < c) (k : c < 1) :
    0 < c^2 ∧ c^2 < c ∧ c < 1 := ⟨pow_pos h _, by nlinarith, k⟩

theorem exercise_2_1_20_b (c : ℝ) (h : 1 < c) : 1 < c ∧ c < c^2 := ⟨h,by nlinarith⟩

theorem exercise_2_1_21_a : ¬ ∃ n : ℕ, 0 < (n : ℝ) ∧ (n : ℝ) < 1 := by
  intro h
  obtain ⟨hp,hl⟩ := Nat.find_spec h
  obtain ⟨hs,ht,_⟩ := exercise_2_1_20_a _ hp hl
  have hu : 0 < ((Nat.find h ^ 2 : ℕ) : ℝ) ∧ ((Nat.find h ^ 2 : ℕ) : ℝ) < 1 := by
    push_cast; exact ⟨hs,ht.trans hl⟩
  exact ht.not_ge (by exact_mod_cast Nat.find_min' h hu)

theorem exercise_2_1_21_b (n : ℕ) : ¬ (Even n ∧ Odd n) := by
  rw [Nat.even_iff,Nat.odd_iff]; omega

theorem exercise_2_1_22_a (c : ℝ) (hc : 1 < c) (n : ℕ) (hn : 1 ≤ n) :
    c ≤ c^n ∧ (1 < n → c < c^n) := by
  have h := example_2_1_13_c (c-1) (by linarith) n
  rw [show 1+(c-1) = c by ring] at h
  constructor
  · have h' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  · intro k
    have h' : (1 : ℝ) < n := by exact_mod_cast k
    nlinarith

theorem exercise_2_1_22_b (c : ℝ) (hc : 0 < c) (h : c < 1) (n : ℕ) (hn : 1 ≤ n) :
    c^n ≤ c ∧ (1 < n → c^n < c) := by
  simpa only [pow_one] using And.intro ((pow_le_pow_iff_right_of_lt_one₀ hc h).mpr hn)
    (fun k : 1 < n => (pow_lt_pow_iff_right_of_lt_one₀ hc h).mpr k)

theorem exercise_2_1_23 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) (hn : 0 < n) :
    a < b ↔ a^n < b^n := by
  have step (x y : ℝ) (hx : 0 < x) (h : x < y) : x^n < y^n := by
    change 1 ≤ n at hn
    induction n, hn using Nat.le_induction with
    | base => simpa using h
    | succ k _ ih =>
      rw [pow_succ,pow_succ]
      exact (mul_lt_mul_of_pos_right ih hx).trans (mul_lt_mul_of_pos_left h (pow_pos (hx.trans h) _))
  refine ⟨step a b ha,fun h => ?_⟩
  exact lt_of_not_ge fun k => k.eq_or_lt.elim (fun e => by subst b; exact lt_irrefl _ h)
    (fun e => h.not_gt (step b a hb e))

theorem hint_2_1_24_a (c : ℝ) (hc : 1 < c) (m n : ℕ) (h : n < m) :
    0 < m-n ∧ c ≤ c^(m-n) ∧ c^m = c^n*c^(m-n) :=
  ⟨by omega,(exercise_2_1_22_a _ hc _ (by omega)).1, by rw [← pow_add,Nat.add_sub_of_le h.le]⟩

theorem exercise_2_1_24_a (c : ℝ) (hc : 1 < c) (m n : ℕ) : c^n < c^m ↔ n < m :=
  pow_lt_pow_iff_right₀ hc

theorem exercise_2_1_24_b (c : ℝ) (hc : 0 < c) (h : c < 1) (m n : ℕ) : c^m < c^n ↔ n < m :=
  pow_lt_pow_iff_right_of_lt_one₀ hc h

theorem hint_2_1_25 (c : ℝ) (hc : 1 < c) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    let b := c ^ (1/((m : ℝ)*n))
    1 < b ∧ b^m = c^(1/(n : ℝ)) ∧ b^n = c^(1/(m : ℝ)) := by
  dsimp
  have h : 0 ≤ c := by linarith
  rw [← Real.rpow_mul_natCast h,← Real.rpow_mul_natCast h]
  refine ⟨Real.one_lt_rpow hc (by positivity),?_,?_⟩ <;> congr 1 <;> field_simp

theorem exercise_2_1_25 (c : ℝ) (hc : 1 < c) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    c^(1/(m : ℝ)) < c^(1/(n : ℝ)) ↔ n < m := by
  obtain ⟨hb,e,f⟩ := hint_2_1_25 c hc m n hm hn
  rw [← e,← f]
  exact exercise_2_1_24_a _ hb _ _

theorem exercise_2_1_26 (a : ℝ) (m n : ℕ) : a^(m+n) = a^m*a^n ∧ (a^m)^n = a^(m*n) := by
  have sum (k l : ℕ) : a^(k+l) = a^k*a^l := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.add_succ,pow_succ,ih,pow_succ,mul_assoc]
  refine ⟨sum m n,?_⟩
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,Nat.mul_succ,sum]

abbrev MixedAddition := @exercise_2_1_10_a
abbrev StrictAdditionChain := @hint_2_1_10_a
abbrev MixedProduct := @exercise_2_1_10_b
abbrev PositiveReciprocal := @exercise_2_1_11_a
abbrev StrictMidpoint := @exercise_2_1_11_b
abbrev MixedSigns := @exercise_2_1_12
abbrev PositiveSquareSum := @hint_2_1_13
abbrev VanishingSquareSum := @exercise_2_1_13
abbrev ProductSandwich := @exercise_2_1_14
abbrev ZeroFactorObstruction := @exercise_2_1_14_counterexample
abbrev StrictSquareChain := @hint_2_1_15_a
abbrev GeometricBetween := @exercise_2_1_15_a
abbrev ReciprocalOrder := @exercise_2_1_15_b
abbrev OutsideRoots := @exercise_2_1_16_a
abbrev TwoOpenBands := @exercise_2_1_16_b
abbrev ReciprocalBelowInput := @exercise_2_1_16_c
abbrev ReciprocalBelowSquare := @exercise_2_1_16_d
abbrev NonStrictInfinitesimal := @exercise_2_1_17
abbrev EpsilonOrder := @exercise_2_1_18
abbrev MeanSquareDifference := @hint_2_1_19
abbrev MeanSquareBound := @exercise_2_1_19
abbrev ContractingSquare := @exercise_2_1_20_a
abbrev ExpandingSquare := @exercise_2_1_20_b
abbrev NoNaturalInUnit := @exercise_2_1_21_a
abbrev DisjointParity := @exercise_2_1_21_b
abbrev GrowingPowers := @exercise_2_1_22_a
abbrev DecreasingPowers := @exercise_2_1_22_b
abbrev PositivePowerOrder := @exercise_2_1_23
abbrev PowerDifference := @hint_2_1_24_a
abbrev IncreasingExponent := @exercise_2_1_24_a
abbrev DecreasingExponent := @exercise_2_1_24_b
abbrev CommonRoot := @hint_2_1_25
abbrev CompareRoots := @exercise_2_1_25
abbrev ExponentLaws := @exercise_2_1_26

end

end Bartle.RealAnalysis.Chapter02

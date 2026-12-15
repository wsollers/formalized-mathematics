import Tao.Analysis1.Chapter05.Roots

/-! §5.6. Clear positive denominators using the root equation and integer powers.
The comparison with analytic powers is downstream of these proofs. -/

noncomputable section
namespace Tao.Analysis1.Chapter05

-- 141:15-16 Every rational has an integer numerator and a strictly positive natural denominator.
theorem p141_l15 (q : ℚ) : 0 < q.den ∧ (q.num:ℚ)/q.den = q :=
  ⟨q.den_pos,Rat.num_div_den q⟩

abbrev RationalPresentation := p141_l15

-- 141:17-20 The same half has several presentations.
theorem p141_l17 : (1:ℚ)/2 = 2/4 ∧ (1:ℚ)/2 = 3/6 := by norm_num

abbrev ThreeHalvesPresentations := p141_l17

-- 141:11-14 Formula attached to a fraction, allowing any integer numerator.
def definition_5_6_7_fraction (x : ℝ) (hx : 0<x) (a : ℤ) (b : ℕ) (hb : 0<b) :=
  (RootOf x hx.le b hb)^a

abbrev FractionPower := definition_5_6_7_fraction

-- 141:11-16 Use the canonical presentation to name a value for every rational exponent.
def definition_5_6_7 (x : ℝ) (hx : 0<x) (q : ℚ) :=
  FractionPower x hx q.num q.den (RationalPresentation q).1

abbrev RationalPower := definition_5_6_7

-- 141:24-28 Positive denominators make cross multiplication valid and preserve numerator signs.
theorem p141_l24 (a a' : ℤ) (b b' : ℕ) (hb : 0<b) (hb' : 0<b')
    (e : (a:ℚ)/b = (a':ℚ)/b') :
    a*(b':ℤ) = a'*(b:ℤ) ∧ (a=0 ↔ a'=0) ∧ (0<a ↔ 0<a') ∧ (a<0 ↔ a'<0) := by
  have h : a*(b':ℤ) = a'*(b:ℤ) := by
    exact_mod_cast (div_eq_div_iff (by positivity : (b:ℚ) ≠ 0)
      (by positivity : (b':ℚ) ≠ 0)).mp e
  have p : (0:ℤ)<b := by exact_mod_cast hb
  have k : (0:ℤ)<b' := by exact_mod_cast hb'
  refine ⟨h,?_,?_,?_⟩
  · simpa [p.ne',k.ne',hb.ne',hb'.ne'] using (show a*(b':ℤ)=0 ↔ a'*(b:ℤ)=0 by rw [h])
  · rw [← mul_pos_iff_of_pos_right k, h,mul_pos_iff_of_pos_right p]
  · constructor
    · intro t
      have u := mul_neg_of_neg_of_pos t k
      rw [h] at u
      exact lt_of_not_ge fun v => u.not_ge (mul_nonneg v p.le)
    · intro t
      have u := mul_neg_of_neg_of_pos t p
      rw [← h] at u
      exact lt_of_not_ge fun v => u.not_ge (mul_nonneg v k.le)

abbrev CrossAndSigns := p141_l24

-- 141:24-26 A zero numerator gives one in every presentation.
theorem p141_l25 (x : ℝ) (hx : 0<x) (b : ℕ) (hb : 0<b) :
    FractionPower x hx 0 b hb = 1 := zpow_zero _

abbrev ZeroFractionPower := p141_l25

-- 141:27-33 With positive numerators the two nested roots of cross degree coincide.
theorem p141_l27 (x : ℝ) (hx : 0<x) (a a' b b' : ℕ)
    (ha : 0<a) (ha' : 0<a') (hb : 0<b) (hb' : 0<b') (e : a*b'=a'*b) :
    ∃ y : ℝ, 0<y ∧ y^a = RootOf x hx.le b' hb' ∧ y^a' = RootOf x hx.le b hb ∧
      (y^a)^a' = (y^a')^a := by
  have k : b'*a = b*a' := by rw [Nat.mul_comm b',e,Nat.mul_comm]
  let y := RootOf x hx.le (b'*a) (Nat.mul_pos hb' ha)
  refine ⟨y,PositiveRoot _ hx _ _,?_,?_,by rw [← pow_mul,← pow_mul,Nat.mul_comm]⟩
  · unfold y
    rw [← RootIteration x hx.le b' a hb' ha,RootPowerIdentity]
  · have same (i j : ℕ) (pi : 0 < i) (pj : 0 < j) (e : i=j) :
        RootOf x hx.le i pi = RootOf x hx.le j pj := by subst j; rfl
    have H : y = RootOf x hx.le (b*a') (Nat.mul_pos hb ha') := same _ _ _ _ k
    rw [H,← RootIteration x hx.le b a' hb ha',RootPowerIdentity]

abbrev CommonCrossRoot := p141_l27

-- 141:34-36 The printed common denominator b fails for negative halves written as -1/2 and -2/4.
theorem p141_l34_counterexample :
    (-1:ℤ)<0 ∧ (-2:ℤ)<0 ∧ (0:ℕ)<2 ∧ (0:ℕ)<4 ∧ (-1:ℚ)/2 = (-2:ℚ)/4 ∧
    -(-1:ℚ)/2 ≠ -(-2:ℚ)/2 := by norm_num

abbrev IncorrectSecondDenominator := p141_l34_counterexample

-- 141:34-36 Negate each numerator retaining its own denominator, then invert the powers.
theorem p141_l34_corrected (a a' : ℤ) (b b' : ℕ) (hb : 0<b) (hb' : 0<b') (ha : a<0)
    (e : (a:ℚ)/b = (a':ℚ)/b') :
    0 < -a ∧ 0 < -a' ∧ (-(a:ℚ))/b = (-(a':ℚ))/b' ∧
    ∀ u v : ℝ, u^(-a) = v^(-a') → u^a = v^a' := by
  refine ⟨neg_pos.mpr ha,neg_pos.mpr ((CrossAndSigns _ _ _ _ hb hb' e).2.2.2.mp ha),
    by rw [neg_div,neg_div,e],fun u v k => ?_⟩
  rwa [zpow_neg,zpow_neg,inv_inj] at k

abbrev NegateNumerators := p141_l34_corrected

-- 141:21-33 Raising the proposed value to its denominator clears the root for every numerator sign.
theorem lemma_5_6_8_clear (x : ℝ) (hx : 0<x) (a : ℤ) (b : ℕ) (hb : 0<b) :
    (FractionPower x hx a b hb)^b = x^a := by
  unfold FractionPower definition_5_6_7_fraction
  rw [← zpow_natCast,zpow_comm,zpow_natCast,RootPowerIdentity]

abbrev ClearPowerDenominator := lemma_5_6_8_clear

-- 141:21-36 Clearing both denominators proves independence, including zero and negative exponents.
theorem lemma_5_6_8 (a a' : ℤ) (b b' : ℕ) (hb : 0<b) (hb' : 0<b')
    (e : (a:ℚ)/b = (a':ℚ)/b') (x : ℝ) (hx : 0<x) :
    FractionPower x hx a' b' hb' = FractionPower x hx a b hb := by
  have H := (CrossAndSigns a a' b b' hb hb' e).1
  apply CancelViaRoots _ _ (zpow_pos (PositiveRoot x hx b' hb') a').le
    (zpow_pos (PositiveRoot x hx b hb) a).le (b'*b) (Nat.mul_pos hb' hb)
  calc
    (FractionPower x hx a' b' hb')^(b'*b) = (x^a')^b := by rw [pow_mul,ClearPowerDenominator]
    _ = x^(a'*(b:ℤ)) := by rw [zpow_mul,zpow_natCast]
    _ = x^(a*(b':ℤ)) := by rw [H]
    _ = (x^a)^b' := by rw [zpow_mul,zpow_natCast]
    _ = (FractionPower x hx a b hb)^(b'*b) := by
      rw [Nat.mul_comm b',pow_mul,ClearPowerDenominator]

abbrev FractionPowerIndependent := lemma_5_6_8

-- 141:37-38 Any chosen presentation computes the canonical power.
theorem p141_l37 (x : ℝ) (hx : 0<x) (q : ℚ) (a : ℤ) (b : ℕ) (hb : 0<b)
    (e : (a:ℚ)/b=q) : RationalPower x hx q = FractionPower x hx a b hb :=
  FractionPowerIndependent a q.num b q.den hb q.den_pos
    (e.trans (RationalPresentation q).2.symm) x hx

abbrev EvaluateFraction := p141_l37

-- 141:38-39 Unit fractions recover the constructed roots.
theorem p141_l39 (x : ℝ) (hx : 0<x) (n : ℕ) (hn : 0<n) :
    RationalPower x hx (1/n) = RootOf x hx.le n hn := by
  rw [EvaluateFraction x hx (1/n) 1 n hn (by simp)]
  exact zpow_one _

abbrev UnitFractionRoot := p141_l39

-- 141:39-40 Integer and natural exponents recover their previous values.
theorem p141_l40 (x : ℝ) (hx : 0<x) (m : ℤ) (n : ℕ) :
    RationalPower x hx m = x^m ∧ RationalPower x hx n = x^n := by
  have H (a : ℤ) : RationalPower x hx a = x^a := by
    rw [EvaluateFraction x hx (a:ℚ) a 1 one_pos (by simp),FractionPower,
      definition_5_6_7_fraction,(FirstRoot x hx.le).1]
  exact ⟨H m, by simpa using H (n:ℤ)⟩

abbrev IntegralPowerAgreement := p141_l40

-- 142:25-26 Common positive denominators reduce rational identities to integer identities.
theorem exercise_5_6_2_common (q r : ℚ) :
    ∃ a c : ℤ, ∃ b : ℕ, 0<b ∧ (a:ℚ)/b=q ∧ (c:ℚ)/b=r := by
  have p := q.den_pos
  have u := r.den_pos
  refine ⟨q.num*r.den,r.num*q.den,q.den*r.den,Nat.mul_pos p u,?_,?_⟩
  · refine Eq.trans ?_ (Rat.num_div_den q)
    push_cast
    field_simp <;> ring
  · refine Eq.trans ?_ (Rat.num_div_den r)
    push_cast
    field_simp <;> ring

abbrev SharedDenominator := exercise_5_6_2_common

-- 142:5-6 All rational powers of a positive base are positive.
theorem lemma_5_6_9_a (x : ℝ) (hx : 0<x) (q : ℚ) : 0 < RationalPower x hx q :=
  zpow_pos (PositiveRoot x hx q.den q.den_pos) q.num

abbrev RationalPowerPositive := lemma_5_6_9_a

-- 142:7-7 Adding rational exponents multiplies the values.
theorem lemma_5_6_9_b_add (x : ℝ) (hx : 0<x) (q r : ℚ) :
    RationalPower x hx (q+r) = RationalPower x hx q * RationalPower x hx r := by
  obtain ⟨a,c,b,p,h,k⟩ := SharedDenominator q r
  have l : ((a+c:ℤ):ℚ)/b=q+r := by rw [Int.cast_add,add_div,h,k]
  rw [EvaluateFraction x hx _ _ _ p l,EvaluateFraction x hx _ _ _ p h,
    EvaluateFraction x hx _ _ _ p k]
  exact zpow_add₀ (PositiveRoot x hx b p).ne' a c

abbrev AddRationalExponents := lemma_5_6_9_b_add

theorem powerCleared (x : ℝ) (hx : 0<x) (q : ℚ) :
    (RationalPower x hx q)^q.den = x^q.num := ClearPowerDenominator x hx q.num _ q.den_pos

-- 142:7-7 Composition multiplies rational exponents, by clearing the product denominator.
theorem lemma_5_6_9_b_mul (x : ℝ) (hx : 0<x) (q r : ℚ) :
    RationalPower (RationalPower x hx q) (RationalPowerPositive x hx q) r =
      RationalPower x hx (q*r) := by
  have P := RationalPowerPositive x hx q
  have B := Nat.mul_pos r.den_pos q.den_pos
  have E : ((q.num*r.num:ℤ):ℚ)/(↑(r.den*q.den) : ℚ) = q*r := by
    rw [Int.cast_mul,Nat.cast_mul,mul_comm (r.den:ℚ),← div_mul_div_comm,
      Rat.num_div_den,Rat.num_div_den]
  apply CancelViaRoots _ _ (RationalPowerPositive _ P r).le
    (RationalPowerPositive x hx (q*r)).le _ B
  rw [EvaluateFraction x hx _ _ _ B E,ClearPowerDenominator,pow_mul,powerCleared,
    ← zpow_natCast,zpow_comm,zpow_natCast,powerCleared,zpow_mul]

abbrev MultiplyRationalExponents := lemma_5_6_9_b_mul

-- 142:8-8 Negating the exponent takes the reciprocal.
theorem lemma_5_6_9_c (x : ℝ) (hx : 0<x) (q : ℚ) :
    RationalPower x hx (-q) = 1/RationalPower x hx q := by
  rw [EvaluateFraction x hx (-q) (-q.num) q.den q.den_pos (by rw [Int.cast_neg,neg_div,Rat.num_div_den]),
    one_div]
  exact zpow_neg _ _

abbrev NegateRationalExponent := lemma_5_6_9_c

-- 142:9-9 Positive rational exponents preserve and reflect strict comparison of positive bases.
theorem lemma_5_6_9_d (x y : ℝ) (hx : 0<x) (hy : 0<y) (q : ℚ) (hq : 0<q) :
    x>y ↔ RationalPower x hx q > RationalPower y hy q := by
  have D : (0:ℚ) < q.den := by exact_mod_cast q.den_pos
  have u : 0 < (q.num:ℚ) / q.den := by rwa [Rat.num_div_den]
  have p : 0 < q.num := by exact_mod_cast (div_pos_iff_of_pos_right D).mp u
  change y < x ↔ (RootOf y hy.le q.den q.den_pos)^q.num < (RootOf x hx.le q.den q.den_pos)^q.num
  rw [zpow_lt_zpow_iff_left₀ (PositiveRoot y hy _ _).le (PositiveRoot x hx _ _).le p]
  exact RootOrder x y hx.le hy.le _ _

abbrev PositiveRationalExponentOrder := lemma_5_6_9_d

-- 142:10-11 For a base above one larger exponents give larger values.
theorem lemma_5_6_9_e_above (x : ℝ) (hx : 0<x) (q r : ℚ) (h : 1<x) :
    RationalPower x hx q > RationalPower x hx r ↔ q>r := by
  obtain ⟨a,c,b,p,k,l⟩ := SharedDenominator q r
  rw [EvaluateFraction x hx _ _ _ p k,EvaluateFraction x hx _ _ _ p l,← k,← l]
  exact (zpow_lt_zpow_iff_right₀ ((RootSideOfOne x hx.le b p).1 h)).trans
    (by rw [gt_iff_lt,div_lt_div_iff_of_pos_right (by positivity),Int.cast_lt])

abbrev RationalPowersAboveOne := lemma_5_6_9_e_above

-- 142:10-11 For a positive base below one the exponent comparison reverses.
theorem lemma_5_6_9_e_below (x : ℝ) (hx : 0<x) (q r : ℚ) (h : x<1) :
    RationalPower x hx q > RationalPower x hx r ↔ q<r := by
  obtain ⟨a,c,b,p,k,l⟩ := SharedDenominator q r
  rw [EvaluateFraction x hx _ _ _ p k,EvaluateFraction x hx _ _ _ p l,← k,← l]
  exact (zpow_lt_zpow_iff_right_of_lt_one₀ (PositiveRoot x hx b p)
    ((RootSideOfOne x hx.le b p).2 h)).trans
    (by rw [div_lt_div_iff_of_pos_right (by positivity),Int.cast_lt])

abbrev RationalPowersBelowOne := lemma_5_6_9_e_below

-- 142:25-26 Assemble all five rational power assertions from roots and algebra.
theorem exercise_5_6_2 (x y : ℝ) (hx : 0<x) (hy : 0<y) (q r : ℚ) :
    0 < RationalPower x hx q ∧
    (RationalPower x hx (q+r) = RationalPower x hx q * RationalPower x hx r ∧
     RationalPower (RationalPower x hx q) (RationalPowerPositive x hx q) r =
       RationalPower x hx (q*r)) ∧
    RationalPower x hx (-q) = 1/RationalPower x hx q ∧
    (0<q → (x>y ↔ RationalPower x hx q > RationalPower y hy q)) ∧
    (1<x → (RationalPower x hx q > RationalPower x hx r ↔ q>r)) ∧
    (x<1 → (RationalPower x hx q > RationalPower x hx r ↔ q<r)) :=
  ⟨RationalPowerPositive _ _ _,⟨AddRationalExponents _ _ _ _,MultiplyRationalExponents _ _ _ _⟩,
    NegateRationalExponent _ _ _,PositiveRationalExponentOrder _ _ _ _ _,
    RationalPowersAboveOne _ _ _ _,RationalPowersBelowOne _ _ _ _⟩

abbrev RationalExponentLaws := exercise_5_6_2

end Tao.Analysis1.Chapter05

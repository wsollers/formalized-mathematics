import Tao.Analysis1.Chapter05.Cuts
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Ring.Abs

/-! §5.6. Define the root from the grid construction. Its power identity uses only
an elementary bound for power differences and the order laws. -/

noncomputable section
namespace Tao.Analysis1.Chapter05

-- 139:6-9 Natural powers obey the zero and successor equations for every real base.
theorem definition_5_6_1 (x : ℝ) (n : ℕ) : x^0 = 1 ∧ x^(n+1) = x^n*x :=
  ⟨pow_zero x,pow_succ x n⟩

abbrev RealPowerRecursion := definition_5_6_1

-- 139:10-13 A negative exponent on a nonzero real takes the reciprocal of a natural power.
theorem definition_5_6_2 (x : ℝ) (_hx : x ≠ 0) (n : ℕ) (_hn : 0<n) :
    x^(-(n:ℤ)) = 1/x^n := by rw [zpow_neg,zpow_natCast,one_div]

abbrev NegativeRealExponent := definition_5_6_2

-- 138:37-139:15 The real powers extend the rational ones on both stated domains.
theorem p139_l14 (q : ℚ) (n : ℕ) (m : ℤ) :
    ((q^n:ℚ):ℝ) = (q:ℝ)^n ∧ (q ≠ 0 → ((q^m:ℚ):ℝ) = (q:ℝ)^m) :=
  ⟨Rat.cast_pow _ _,fun _ => Rat.cast_zpow _ _⟩

abbrev EmbeddedPowers := p139_l14

-- 139:16-29 Natural powers: addition, composition and products.
theorem proposition_5_6_3_nat_a (x y : ℝ) (n m : ℕ) :
    x^n*x^m = x^(n+m) ∧ (x^n)^m = x^(n*m) ∧ (x*y)^n = x^n*y^n :=
  ⟨(pow_add _ _ _).symm,(pow_mul _ _ _).symm,mul_pow _ _ _⟩

abbrev RealNaturalPowerArithmetic := proposition_5_6_3_nat_a

-- 139:16-29 A positive natural power vanishes exactly at zero.
theorem proposition_5_6_3_nat_b (x : ℝ) (n : ℕ) (hn : 0<n) :
    x^n=0 ↔ x=0 := ⟨fun h => Classical.byContradiction fun hx => pow_ne_zero n hx h,
    fun h => by rw [h,zero_pow hn.ne']⟩

abbrev RealPowerZero := proposition_5_6_3_nat_b

-- 139:16-29 Weak and strict comparisons on the nonnegative ray, with strictness only for n positive.
theorem proposition_5_6_3_nat_c (x y : ℝ) (n : ℕ) (hy : 0 ≤ y) :
    (y ≤ x → y^n ≤ x^n ∧ 0 ≤ y^n) ∧ (y<x → 0<n → y^n < x^n ∧ 0 ≤ y^n) :=
  ⟨fun h => ⟨pow_le_pow_left₀ hy h n,pow_nonneg hy n⟩,
    fun h hn => ⟨(pow_lt_pow_iff_left₀ hy (hy.trans h.le) hn.ne').mpr h,pow_nonneg hy n⟩⟩

abbrev RealNaturalPowerOrder := proposition_5_6_3_nat_c

-- 139:16-29 Absolute value commutes with natural powers.
theorem proposition_5_6_3_nat_d (x : ℝ) (n : ℕ) : |x^n| = |x|^n := abs_pow x n

abbrev RealNaturalPowerMagnitude := proposition_5_6_3_nat_d

-- 139:16-29 Integer powers on nonzero bases: addition, composition and products.
theorem proposition_5_6_3_int_a (x y : ℝ) (hx : x ≠ 0) (_hy : y ≠ 0) (m n : ℤ) :
    x^m*x^n = x^(m+n) ∧ (x^m)^n = x^(m*n) ∧ (x*y)^n = x^n*y^n :=
  ⟨(zpow_add₀ hx _ _).symm,(zpow_mul _ _ _).symm,mul_zpow _ _ _⟩

abbrev RealIntegerPowerArithmetic := proposition_5_6_3_int_a

-- 139:16-29 Positive integer exponents preserve positive order, negative ones reverse it.
theorem proposition_5_6_3_int_b (x y : ℝ) (n : ℤ) (hy : 0<y) (h : y ≤ x) :
    (0<n → y^n ≤ x^n ∧ 0 < y^n) ∧ (n<0 → 0 < x^n ∧ x^n ≤ y^n) := by
  refine ⟨fun hn => ⟨zpow_le_zpow_left₀ hn.le hy.le h,zpow_pos hy _⟩,
    fun hn => ⟨zpow_pos (hy.trans_le h) _,?_⟩⟩
  have u := zpow_le_zpow_left₀ (neg_nonneg.mpr hn.le) hy.le h
  rwa [zpow_neg,zpow_neg,inv_le_inv₀ (zpow_pos hy _) (zpow_pos (hy.trans_le h) _)] at u

abbrev RealIntegerPowerOrder := proposition_5_6_3_int_b

-- 139:16-29 Nonzero integer exponents cancel on positive bases.
theorem proposition_5_6_3_int_c (x y : ℝ) (n : ℤ) (hx : 0<x) (hy : 0<y) (hn : n ≠ 0)
    (h : x^n=y^n) : x=y := (zpow_left_inj₀ hx.le hy.le hn).mp h

abbrev RealIntegerPowerCancellation := proposition_5_6_3_int_c

-- 139:16-29 Integer powers commute with absolute value.
theorem proposition_5_6_3_int_d (x : ℝ) (_hx : x ≠ 0) (n : ℤ) : |x^n| = |x|^n :=
  abs_zpow x n

abbrev RealIntegerPowerMagnitude := proposition_5_6_3_int_d

-- 139:33-36 The admissible bases are nonnegative, with nth power at most the radicand.
def definition_5_6_4_set (x : ℝ) (n : ℕ) := {y : ℝ | 0 ≤ y ∧ y^n ≤ x}

abbrev RootCut := definition_5_6_4_set

-- 140:8-19 Above one, a positive integer power is at least its base.
theorem p140_l08 (y : ℝ) (h : 1<y) (n : ℕ) (p : 0<n) : 1 < y^n ∧ y ≤ y^n := by
  have u : y ≤ y^n := by simpa only [pow_one] using pow_le_pow_right₀ h.le (show 1 ≤ n from p)
  exact ⟨h.trans_le u,u⟩

abbrev PowersAboveOne := p140_l08

-- 140:4-19 Zero belongs; one bounds the cut when x is small and x bounds it otherwise.
theorem lemma_5_6_5 (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0<n) :
    0 ∈ RootCut x n ∧ (x ≤ 1 → Upper (RootCut x n) 1) ∧
    (1<x → Upper (RootCut x n) x) ∧ (RootCut x n).Nonempty ∧ BddAbove (RootCut x n) := by
  have z : (0:ℝ) ∈ RootCut x n := ⟨le_rfl,by rwa [zero_pow hn.ne']⟩
  have lo (p : x ≤ 1) : Upper (RootCut x n) 1 := by
    intro y h
    exact le_of_not_gt (fun t => (PowersAboveOne y t n hn).1.not_ge (h.2.trans p))
  have hi (p : 1<x) : Upper (RootCut x n) x := by
    intro y h
    exact le_of_not_gt (fun t => t.not_ge ((PowersAboveOne y (p.trans t) n hn).2.trans h.2))
  exact ⟨z,lo,hi,⟨0,z⟩,(le_or_gt x 1).elim (fun h => ⟨1,lo h⟩) (fun h => ⟨x,hi h⟩)⟩

abbrev RootCutBounds := lemma_5_6_5

-- 139:33-37 Take the unique least upper bound of the root cut, only for a positive degree.
def definition_5_6_4 (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0<n) : ℝ :=
  let B := (RootCutBounds x hx n hn).2.2.2
  (ConstructLeastUpper (RootCut x n) B.1 B.2).exists.choose

abbrev RootOf := definition_5_6_4

-- 140:4-7 The constructed value has the defining least-upper-bound property and is nonnegative.
theorem lemma_5_6_5_lub (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0<n) :
    IsLUB (RootCut x n) (RootOf x hx n hn) ∧ 0 ≤ RootOf x hx n hn := by
  have B := RootCutBounds x hx n hn
  have H := (ConstructLeastUpper (RootCut x n) B.2.2.2.1 B.2.2.2.2).exists.choose_spec
  exact ⟨H,H.1 B.1⟩

abbrev RootIsLeastUpper := lemma_5_6_5_lub

-- 142:19-22 The square-cut perturbation generalizes using a uniform bound on power differences.
theorem exercise_5_6_1_estimate (r : ℝ) (n : ℕ) (hn : 0<n) (e : ℝ) (p : 0<e) :
    ∃ d : ℝ, 0<d ∧ ∀ y : ℝ, |y-r| ≤ d → |y^n-r^n| < e := by
  let K := (n:ℝ) * (|r|+1)^(n-1)
  have k : 0 < K := by unfold K; positivity
  refine ⟨min 1 (e/2/K),lt_min zero_lt_one (div_pos (half_pos p) k),fun y h => ?_⟩
  obtain ⟨a,b⟩ := le_min_iff.mp h
  have u : max |y| |r| ≤ |r|+1 := by
    have t := abs_add_le (y-r) r
    rw [sub_add_cancel] at t
    exact max_le (by linarith) (by linarith)
  calc
    _ ≤ _ := abs_pow_sub_pow_le y r n
    _ ≤ |y-r| * n * (|r|+1)^(n-1) := by gcongr
    _ = |y-r| * K := mul_assoc _ _ _
    _ ≤ e/2 := (le_div_iff₀ k).mp b
    _ < e := half_lt_self p

abbrev PowerPerturbation := exercise_5_6_1_estimate

-- 142:19-22 Perturb up or down to exclude both strict inequalities at the supremum.
theorem exercise_5_6_1_a (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0<n) :
    (RootOf x hx n hn)^n = x := by
  let r := RootOf x hx n hn
  obtain ⟨H,p⟩ := RootIsLeastUpper x hx n hn
  change IsLUB (RootCut x n) r at H
  change 0 ≤ r at p
  change r^n = x
  rcases lt_trichotomy (r^n) x with l|l|l
  · obtain ⟨d,b,t⟩ := PowerPerturbation r n hn _ (sub_pos.mpr l)
    have k := (abs_lt.mp (t (r+d) (by rw [add_sub_cancel_left,abs_of_pos b]))).2
    have z : r+d ∈ RootCut x n := ⟨by linarith,by linarith⟩
    linarith [H.1 z]
  · exact l
  · have rp : 0 < r := p.lt_of_ne (by
      intro u
      rw [← u,zero_pow hn.ne'] at l
      exact hx.not_gt l)
    obtain ⟨d,b,t⟩ := PowerPerturbation r n hn _ (sub_pos.mpr l)
    let v := min r d
    have pv : 0 < v := lt_min rp b
    have z : 0 ≤ r-v := sub_nonneg.mpr (min_le_left _ _)
    have w : |r-v-r| ≤ d := by
      rw [show r-v-r = -v by ring,abs_neg,abs_of_pos pv]
      exact min_le_right _ _
    have k : x < (r-v)^n := by linarith [(abs_lt.mp (t (r-v) w)).1]
    have u : Upper (RootCut x n) (r-v) := by
      intro y hy
      exact (pow_le_pow_iff_left₀ hy.1 z hn.ne').mp (hy.2.trans k.le)
    linarith [H.2 u]

abbrev RootPowerIdentity := exercise_5_6_1_a

-- 140:21-23 A nonnegative y equal to the root satisfies the original equation.
theorem lemma_5_6_6_a (x y : ℝ) (hx : 0 ≤ x) (_hy : 0 ≤ y) (n : ℕ) (hn : 0<n)
    (h : y = RootOf x hx n hn) : y^n = x := by rw [h,RootPowerIdentity]

abbrev RootSolvesEquation := lemma_5_6_6_a

-- 142:19-23 A nonnegative solution equals the supremum by injectivity of positive powers.
theorem exercise_5_6_1_b (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) (hn : 0<n)
    (h : y^n=x) : y = RootOf x hx n hn :=
  (pow_left_inj₀ hy (RootIsLeastUpper x hx n hn).2 hn.ne').mp
    (h.trans (RootPowerIdentity x hx n hn).symm)

abbrev IdentifyRoot := exercise_5_6_1_b

-- 140:24-24 The converse for a nonnegative solution.
theorem lemma_5_6_6_b (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) (hn : 0<n) :
    y^n=x → y = RootOf x hx n hn := IdentifyRoot x y hx hy n hn

abbrev NonnegativeRootUniqueness := lemma_5_6_6_b

-- 140:25-25 At radicand zero every permitted root is zero, not strictly positive.
theorem lemma_5_6_6_c_counterexample (n : ℕ) (hn : 0<n) :
    RootOf 0 le_rfl n hn = 0 ∧ ¬ 0 < RootOf 0 le_rfl n hn := by
  rw [← NonnegativeRootUniqueness 0 0 le_rfl le_rfl n hn (zero_pow hn.ne')]
  simp

abbrev ZeroRootObstruction := lemma_5_6_6_c_counterexample

-- 142:19-23 Exact replacement for the positivity step of the exercise.
theorem exercise_5_6_1_c_corrected (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0<n) :
    0 < RootOf x hx n hn ↔ 0 < x := by
  have p := (RootIsLeastUpper x hx n hn).2
  constructor
  · intro k
    exact (pow_pos k n).trans_eq (RootPowerIdentity x hx n hn)
  · intro k
    refine p.lt_of_ne (fun h => ?_)
    have u := RootPowerIdentity x hx n hn
    rw [← h,zero_pow hn.ne'] at u
    exact k.ne u

abbrev RootPositiveExactly := exercise_5_6_1_c_corrected

-- 140:25-25 Strict positivity follows with a strictly positive radicand.
theorem lemma_5_6_6_c_corrected (x : ℝ) (hx : 0<x) (n : ℕ) (hn : 0<n) :
    0 < RootOf x hx.le n hn := (RootPositiveExactly x hx.le n hn).mpr hx

abbrev PositiveRoot := lemma_5_6_6_c_corrected

-- 142:19-23 Compare roots by raising both sides to the positive degree.
theorem exercise_5_6_1_d (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) (hn : 0<n) :
    RootOf y hy n hn < RootOf x hx n hn ↔ y<x := by
  rw [← pow_lt_pow_iff_left₀ (RootIsLeastUpper y hy n hn).2
    (RootIsLeastUpper x hx n hn).2 hn.ne',RootPowerIdentity,RootPowerIdentity]

abbrev CompareRootPowers := exercise_5_6_1_d

-- 140:26-26 Taking equal-degree roots preserves and reflects strict order.
theorem lemma_5_6_6_d (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) (hn : 0<n) :
    x>y ↔ RootOf x hx n hn > RootOf y hy n hn := (CompareRootPowers x y hx hy n hn).symm

abbrev RootOrder := lemma_5_6_6_d

-- 140:28-29 The root of one is one in every degree.
theorem lemma_5_6_6_e_one (n : ℕ) (hn : 0<n) : RootOf 1 zero_le_one n hn = 1 :=
  (IdentifyRoot 1 1 zero_le_one zero_le_one n hn (one_pow n)).symm

abbrev RootOfOne := lemma_5_6_6_e_one

-- 142:23-24 The root stays on the same side of one as its radicand.
theorem exercise_5_6_1_e_hint (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0<n) :
    (1<x → 1 < RootOf x hx n hn) ∧ (x<1 → RootOf x hx n hn < 1) := by
  have l := RootOrder x 1 hx zero_le_one n hn
  have u := RootOrder 1 x zero_le_one hx n hn
  rw [RootOfOne] at l u
  exact ⟨l.mp,u.mp⟩

abbrev RootSideOfOne := exercise_5_6_1_e_hint

-- 140:27-27 Above one, increasing the positive degree strictly decreases the root.
theorem lemma_5_6_6_e_above (x : ℝ) (hx : 1<x) (n m : ℕ) (hn : 0<n) (h : n<m) :
    RootOf x (by linarith) m (hn.trans h) < RootOf x (by linarith) n hn := by
  have p : 0 ≤ x := by linarith
  apply (pow_lt_pow_iff_left₀ (RootIsLeastUpper x p m (hn.trans h)).2
    (RootIsLeastUpper x p n hn).2 (hn.trans h).ne').mp
  rw [RootPowerIdentity]
  exact (RootPowerIdentity x p n hn).symm.trans_lt
    (pow_lt_pow_right₀ ((RootSideOfOne x p n hn).1 hx) h)

abbrev RootsDecreaseAboveOne := lemma_5_6_6_e_above

-- 140:27-29 Between zero and one, increasing the degree strictly increases the root.
theorem lemma_5_6_6_e_below (x : ℝ) (p : 0<x) (hx : x<1) (n m : ℕ) (hn : 0<n) (h : n<m) :
    RootOf x p.le n hn < RootOf x p.le m (hn.trans h) := by
  apply (pow_lt_pow_iff_left₀ (RootIsLeastUpper x p.le n hn).2
    (RootIsLeastUpper x p.le m (hn.trans h)).2 (hn.trans h).ne').mp
  rw [RootPowerIdentity]
  exact ((pow_lt_pow_iff_right_of_lt_one₀ (PositiveRoot x p n hn)
    ((RootSideOfOne x p.le n hn).2 hx)).mpr h).trans_eq (RootPowerIdentity x p.le n hn)

abbrev RootsIncreaseBelowOne := lemma_5_6_6_e_below

-- 140:27-29 At zero the first and second roots coincide, precluding a strict increase.
theorem lemma_5_6_6_e_counterexample :
    (0:ℝ) < 1 ∧ ¬ RootOf 0 le_rfl 1 (by decide) < RootOf 0 le_rfl 2 (by decide) := by
  rw [(ZeroRootObstruction 1 (by decide)).1,(ZeroRootObstruction 2 (by decide)).1]
  norm_num

abbrev ConstantZeroRoots := lemma_5_6_6_e_counterexample

-- 142:19-24 Weak increase holds throughout the full nonnegative range below one.
theorem exercise_5_6_1_e (x : ℝ) (p : 0 ≤ x) (hx : x<1) (n m : ℕ) (hn : 0<n) (h : n ≤ m) :
    RootOf x p n hn ≤ RootOf x p m (hn.trans_le h) := by
  rcases p.eq_or_lt with rfl|k
  · rw [(ZeroRootObstruction _ _).1,(ZeroRootObstruction _ _).1]
  rcases h.eq_or_lt with rfl|u
  · exact le_rfl
  exact (RootsIncreaseBelowOne x k hx n m hn u).le

abbrev WeakIncreaseBelowOne := exercise_5_6_1_e

-- 142:19-23 The product of two roots solves the product equation.
theorem exercise_5_6_1_f (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) (hn : 0<n) :
    (RootOf x hx n hn * RootOf y hy n hn)^n = x*y := by
  rw [mul_pow,RootPowerIdentity,RootPowerIdentity]

abbrev ProductRootEquation := exercise_5_6_1_f

-- 140:30-30 Roots of products factor, including zero factors.
theorem lemma_5_6_6_f (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) (hn : 0<n) :
    RootOf (x*y) (mul_nonneg hx hy) n hn = RootOf x hx n hn * RootOf y hy n hn :=
  (IdentifyRoot _ _ _ (mul_nonneg (RootIsLeastUpper x hx n hn).2
    (RootIsLeastUpper y hy n hn).2) n hn (ProductRootEquation x y hx hy n hn)).symm

abbrev RootProduct := lemma_5_6_6_f

-- 142:19-23 Iteration solves the equation of product degree.
theorem exercise_5_6_1_g (x : ℝ) (hx : 0 ≤ x) (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    (RootOf (RootOf x hx n hn) (RootIsLeastUpper x hx n hn).2 m hm)^(n*m) = x := by
  rw [Nat.mul_comm,pow_mul,RootPowerIdentity,RootPowerIdentity]

abbrev IteratedRootEquation := exercise_5_6_1_g

-- 140:31-31 Iterated roots multiply degrees.
theorem lemma_5_6_6_g (x : ℝ) (hx : 0 ≤ x) (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    RootOf (RootOf x hx n hn) (RootIsLeastUpper x hx n hn).2 m hm =
      RootOf x hx (n*m) (Nat.mul_pos hn hm) :=
  IdentifyRoot _ _ hx (RootIsLeastUpper _ _ m hm).2 _ _ (IteratedRootEquation x hx n m hn hm)

abbrev RootIteration := lemma_5_6_6_g

-- 140:33-35 First roots and first powers agree with the original nonnegative base.
theorem p140_l33 (x : ℝ) (hx : 0 ≤ x) : RootOf x hx 1 one_pos = x ∧ x = x^1 :=
  ⟨(IdentifyRoot x x hx hx 1 one_pos (pow_one x)).symm,(pow_one x).symm⟩

abbrev FirstRoot := p140_l33

-- 141:4-6 Nonnegative bases of equal positive powers coincide, in particular positive ones.
theorem p141_l04 (y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (n : ℕ) (hn : 0<n) (e : y^n=z^n) :
    y=z := (IdentifyRoot _ _ (pow_nonneg hz n) hy n hn e).trans
      (IdentifyRoot _ _ (pow_nonneg hz n) hz n hn rfl).symm

abbrev CancelViaRoots := p141_l04

-- 141:6-8 Strict positivity is not necessary: cancellation also holds at zero.
theorem p141_l06_counterexample (n : ℕ) (hn : 0<n) :
    ¬(0:ℝ)>0 ∧ ∀ z : ℝ, (0:ℝ)^n = z^n → (0:ℝ) = z := by
  refine ⟨lt_irrefl _,fun z h => ?_⟩
  rw [zero_pow hn.ne'] at h
  exact ((RealPowerZero z n hn).mp h.symm).symm

abbrev CancellationAtZero := p141_l06_counterexample

-- 141:6-8 Dropping sign control altogether fails for the two opposite threes.
theorem p141_l07 : (-3:ℝ)^2 = 3^2 ∧ (-3:ℝ) ≠ 3 := by norm_num

abbrev OppositeSquares := p141_l07

-- 142:27-27 The nonnegative square root of a real square is its absolute value.
theorem exercise_5_6_3 (x : ℝ) : |x| = RootOf (x^2) (sq_nonneg x) 2 (by decide) :=
  IdentifyRoot _ _ _ (abs_nonneg x) _ _ (sq_abs x)

abbrev RootOfSquare := exercise_5_6_3

end Tao.Analysis1.Chapter05

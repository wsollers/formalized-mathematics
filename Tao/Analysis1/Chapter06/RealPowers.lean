import Tao.Analysis1.Chapter06.StandardLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! §6.7. First construct the analytic limit. Only then identify it with real exponentiation. -/

noncomputable section
namespace Tao.Analysis1.Chapter06
open Chapter05 Filter
open scoped Topology

def embedded (q : StreamQ) : Stream := fun i => q i
def raised (x : ℝ) (hx : 0 < x) (q : StreamQ) : Stream := fun n => RationalPower x hx (q n)

theorem expMono (x : ℝ) (hx : 0 < x) (h : 1 < x) :
    Monotone (RationalPower x hx) := by
  intro a b p
  exact le_of_not_gt fun k => p.not_gt ((RationalPowersAboveOne _ hx _ _ h).mp k)

theorem factorPower (x : ℝ) (hx : 0 < x) (q r : ℚ) :
    RationalPower x hx q = RationalPower x hx r * RationalPower x hx (q-r) := by
  rw [← AddRationalExponents,show r + (q-r) = q by ring]

-- 169:53-54 A base of one gives one at every rational exponent.
theorem lemma_6_7_1_one (q : ℚ) : RationalPower 1 one_pos q = 1 := by
  rw [RationalPowerBridge,Real.one_rpow]
abbrev OneToRational := lemma_6_7_1_one

-- 170:8-15 Factor the distance first, then use a rational upper bound on the lesser exponent.
theorem p170_l08 (x : ℝ) (hx : 0 < x) (h : 1 < x) (q r M : ℚ) (p : r ≤ q) (b : r ≤ M) :
    |RationalPower x hx q - RationalPower x hx r| =
      RationalPower x hx r * (RationalPower x hx (q-r)-1) ∧
    |RationalPower x hx q - RationalPower x hx r| ≤
      RationalPower x hx M * (RationalPower x hx (q-r)-1) := by
  have m := expMono x hx h
  have z : RationalPower x hx 0 = 1 := by rw [RationalPowerBridge]; simp
  have u : 1 ≤ RationalPower x hx (q-r) := z.ge.trans (m (sub_nonneg.mpr p))
  rw [abs_of_nonneg (sub_nonneg.mpr (m p)),factorPower x hx q r,← mul_sub_one]
  exact ⟨rfl,mul_le_mul_of_nonneg_right (m b) (sub_nonneg.mpr u)⟩
abbrev RationalPowerDistance := p170_l08

-- 170:24-24 The upper estimate need not be an equality: take base two and exponents one, zero.
theorem p170_l24_counterexample :
    let f := RationalPower 2 (by norm_num)
    (1:ℚ) ≥ 0 ∧ (0:ℚ) ≤ 1 ∧ |f 1-f 0| = 1 ∧ f 1*(f (1-0)-1) = 2 ∧
      |f 1-f 0| ≠ f 1*(f (1-0)-1) := by
  norm_num [RationalPowerBridge]
abbrev StrictPowerEstimate := p170_l24_counterexample

def qMesh (i : ℕ) : ℚ := 1 / ((i+1:ℕ):ℚ)
theorem meshPositive (i) : 0 < qMesh i := by unfold qMesh; positivity

-- 170:16-25 The strict estimate occurs even on an eligible steady tail with the required root budget.
theorem p170_l24_witness :
    ∃ q : StreamQ, Approaches (embedded q) 0 ∧ (∀ i, |q i| ≤ 1) ∧
      (∀ i j, |q i-q j| ≤ qMesh 0) ∧ q 1 ≤ q 0 ∧
      let f := RationalPower 2 (by norm_num)
      |f (qMesh 0)-1| ≤ 2*f (-1) ∧ |f (q 0)-f (q 1)| ≠ f 1*(f (q 0-q 1)-1) := by
  let q : StreamQ := fun i => if i = 0 then 1 else 0
  refine ⟨q,(ShiftLimit _ _ 1).mpr ?_,?_,?_,by norm_num [q],?_,?_⟩
  · simpa [embedded,q] using ConstantLimit 0
  · intro i
    unfold q
    split <;> norm_num
  · intro i j
    unfold q
    split <;> split <;> norm_num [qMesh]
  · rw [NegateRationalExponent]
    norm_num [qMesh,RationalPowerBridge]
  · exact StrictPowerEstimate.2.2.2.2
abbrev StrictEstimateOnSteadyTail := p170_l24_witness

-- 170:16-19 For positive rational unit exponents use the root limit to choose a sufficiently fine step.
theorem p170_l16 (x : ℝ) (hx : 0 < x) : Approaches (raised x hx qMesh) 1 := by
  have e : raised x hx qMesh = roots x hx :=
    funext fun i => UnitFractionRoot x hx _ (Nat.succ_pos i)
  rw [e]
  exact RootLimit x hx
abbrev UnitExponentLimit := p170_l16

-- 170:20-26 The distance is bounded by, not necessarily equal to, the expression at M.
theorem p170_l24_corrected (x : ℝ) (hx : 0 < x) (h : 1 < x) (M q r : ℚ)
    (b : r ≤ M) (p : r ≤ q) (K : ℕ) (d : q-r ≤ qMesh K)
    (e : ℝ) (k : |RationalPower x hx (qMesh K)-1| ≤ e * RationalPower x hx (-M)) :
    |RationalPower x hx q - RationalPower x hx r| ≤
      RationalPower x hx M * (RationalPower x hx (q-r)-1) ∧
    RationalPower x hx M * (RationalPower x hx (q-r)-1) ≤ e := by
  have pos := RationalPowerPositive x hx M
  refine ⟨(RationalPowerDistance x hx h q r M p b).2,?_⟩
  calc
    _ ≤ RationalPower x hx M * (e * RationalPower x hx (-M)) :=
      mul_le_mul_of_nonneg_left ((sub_le_sub_right (expMono x hx h d) 1).trans
        ((le_abs_self _).trans k)) pos.le
    _ = e := by rw [NegateRationalExponent]; field_simp
abbrev CorrectPowerEstimate := p170_l24_corrected

-- 170:4-32 For base above one, use a common rational bound, a root mesh and symmetry.
theorem lemma_6_7_1_above (x : ℝ) (hx : 0 < x) (h : 1 < x) (q : StreamQ) (α : ℝ)
    (t : Approaches (embedded q) α) : RealCauchy (raised x hx q) := by
  have c := (RationalCauchyBridge q).mpr (ConvergentCauchy _ ⟨_,t⟩)
  obtain ⟨M,_,B⟩ := CauchyBound _ c
  apply (WeakPairCriterion _).mpr
  intro e he
  obtain ⟨K,H⟩ := (WeakLimitCriterion _ _).mp (UnitExponentLimit x hx) _
    (mul_pos he (RationalPowerPositive x hx (-M)))
  obtain ⟨N,U⟩ := (c _ (meshPositive K)).2
  have k (i j) (hi : N ≤ i) (hj : N ≤ j) (p : q j ≤ q i) :
      |raised x hx q i-raised x hx q j| ≤ e := by
    have v := CorrectPowerEstimate x hx h M (q i) (q j) ((le_abs_self _).trans (B j))
      p K (abs_le.mp (U i hi j hj)).2 e (H K le_rfl)
    exact v.1.trans v.2
  refine ⟨he,N,fun i hi j hj => ?_⟩
  rcases le_total (q j) (q i) with p|p
  · exact k i j hi hj p
  · rw [abs_sub_comm]; exact k j i hj hi p
abbrev PowersCauchyAbove := lemma_6_7_1_above

theorem reflectExponent (x : ℝ) (hx : 0 < x) (q : StreamQ) :
    raised x hx q = raised x⁻¹ (inv_pos.mpr hx) (fun i => -q i) := by
  funext i
  simp only [raised,RationalPowerBridge,Rat.cast_neg,Real.inv_rpow hx.le,Real.rpow_neg hx.le,inv_inv]

-- 169:55-56 Below one, invert the base and negate all exponents to reduce to the previous case.
theorem lemma_6_7_1_below (x : ℝ) (hx : 0 < x) (h : x < 1) (q : StreamQ) (α : ℝ)
    (t : Approaches (embedded q) α) : RealCauchy (raised x hx q) := by
  rw [reflectExponent]
  exact PowersCauchyAbove _ _ ((one_lt_inv₀ hx).mpr h) _ (-α)
    (by unfold embedded; simpa [embedded] using Tendsto.neg t)
abbrev PowersCauchyBelow := lemma_6_7_1_below

-- 169:35-40 Completeness supplies a limit for rational powers along any converging rational exponents.
theorem lemma_6_7_1_exists (x : ℝ) (hx : 0 < x) (q : StreamQ) (α : ℝ)
    (t : Approaches (embedded q) α) : Converges (raised x hx q) := by
  rcases lt_trichotomy x 1 with h|rfl|h
  · exact (RealCompleteness _).mp (PowersCauchyBelow _ _ h _ _ t)
  · exact ⟨1,by unfold raised; simpa [OneToRational] using ConstantLimit 1⟩
  · exact (RealCompleteness _).mp (PowersCauchyAbove _ _ h _ _ t)
abbrev PowerLimitExists := lemma_6_7_1_exists

-- 170:49-54 The negative unit-exponent powers also tend to one, with a common cutoff for both signs.
theorem p170_l49 (x : ℝ) (hx : 0 < x) (e : ℝ) (p : 0 < e) :
    ∃ K, ∀ i ≥ K, |RationalPower x hx (qMesh i)-1| ≤ e ∧
      |RationalPower x hx (-qMesh i)-1| ≤ e := by
  have t := UnitExponentLimit x hx
  have v := theorem_6_1_19_e t one_ne_zero (fun i => (RationalPowerPositive x hx (qMesh i)).ne')
  rw [inv_one] at v
  obtain ⟨N,H⟩ := (WeakLimitCriterion _ _).mp t _ p
  obtain ⟨M,U⟩ := (WeakLimitCriterion _ _).mp v _ p
  refine ⟨max N M,fun i hi => ⟨H i (le_of_max_le_left hi),?_⟩⟩
  rw [NegateRationalExponent,one_div]
  exact U i (le_of_max_le_right hi)
abbrev TwoRootBudgets := p170_l49

-- 170:42-59 Squeeze rational powers between opposite unit-exponent powers as the exponent tends to zero.
theorem p170_l42 (x : ℝ) (hx : 0 < x) (q : StreamQ)
    (t : Approaches (embedded q) 0) : Approaches (raised x hx q) 1 := by
  apply (WeakLimitCriterion _ _).mpr
  intro e p
  obtain ⟨K,H⟩ := TwoRootBudgets _ hx _ p
  obtain ⟨b,c⟩ := H K le_rfl
  obtain ⟨N,U⟩ := (WeakLimitCriterion _ _).mp t (qMesh K) (by exact_mod_cast meshPositive K)
  refine ⟨N,fun i hi => ?_⟩
  have d : |q i| ≤ qMesh K := by
    have k := U i hi
    rw [embedded,sub_zero] at k
    exact_mod_cast k
  obtain ⟨l,u⟩ := abs_le.mp d
  unfold raised
  rcases lt_trichotomy x 1 with h|rfl|h
  · have m : Antitone (RationalPower x hx) := by
      intro a b hab
      exact le_of_not_gt fun k => hab.not_gt ((RationalPowersBelowOne _ hx _ _ h).mp k)
    exact abs_le.mpr ⟨(abs_le.mp b).1.trans (sub_le_sub_right (m u) 1),
      (sub_le_sub_right (m l) 1).trans (abs_le.mp c).2⟩
  · simp [OneToRational,p.le]
  · have m := expMono x hx h
    exact abs_le.mpr ⟨(abs_le.mp c).1.trans (sub_le_sub_right (m l) 1),
      (sub_le_sub_right (m u) 1).trans (abs_le.mp b).2⟩
abbrev VanishingExponents := p170_l42

-- 170:33-45 Equal exponent limits imply a vanishing difference and a multiplicative correction tending to one.
theorem p170_l33 (x : ℝ) (hx : 0 < x) (q r : StreamQ) (α : ℝ)
    (t : Approaches (embedded q) α) (u : Approaches (embedded r) α) :
    Approaches (embedded (fun i => q i-r i)) 0 ∧ Approaches (raised x hx (fun i => q i-r i)) 1 := by
  have h : Approaches (embedded (fun i => q i-r i)) 0 := by
    unfold embedded; simpa [embedded] using theorem_6_1_19_d t u
  exact ⟨h,VanishingExponents x hx _ h⟩
abbrev ExponentDifferenceLimit := p170_l33

-- 169:41-52 Two rational approximations to the same exponent yield a common power limit.
theorem lemma_6_7_1 (x : ℝ) (hx : 0 < x) (q r : StreamQ) (α : ℝ)
    (t : Approaches (embedded q) α) (u : Approaches (embedded r) α) :
    ∃ L, Approaches (raised x hx q) L ∧ Approaches (raised x hx r) L := by
  obtain ⟨L,H⟩ := PowerLimitExists x hx r α u
  have h := theorem_6_1_19_b H (ExponentDifferenceLimit x hx q r α t u).2
  have e : raised x hx q = fun i => raised x hx r i * raised x hx (fun n => q n-r n) i :=
    funext fun i => factorPower x hx _ _
  rw [mul_one] at h
  exact ⟨L,by rw [e]; exact h,H⟩
abbrev PowerLimitIndependent := lemma_6_7_1

-- 171:10-14 Every real exponent has rational approximants from its formal representative.
theorem p171_l10 (α : ℝ) : ∃ q : StreamQ, Approaches (embedded q) α := by
  obtain ⟨q,rfl⟩ := RealRepresentative α
  exact ⟨q,ClassLimitByContradiction q⟩
abbrev RationalApproximants := p171_l10

-- 171:5-9 Choose such a stream and take the actual limit, with proof of existence.
def definition_6_7_2 (x : ℝ) (hx : 0 < x) (α : ℝ) : ℝ :=
  LimitOf _ (PowerLimitExists x hx _ α (RationalApproximants α).choose_spec)
abbrev RealPower := definition_6_7_2

-- 171:14-19 Every rational approximation computes the same value as the choice in the definition.
theorem definition_6_7_2_spec (x : ℝ) (hx : 0 < x) (α : ℝ) (q : StreamQ)
    (t : Approaches (embedded q) α) : Approaches (raised x hx q) (RealPower x hx α) := by
  obtain ⟨L,p,u⟩ := PowerLimitIndependent x hx _ q α (RationalApproximants α).choose_spec t
  have e : RealPower x hx α = L :=
    (LimitOfIff _ (PowerLimitExists _ hx _ α (RationalApproximants α).choose_spec) L).mpr p
  rw [e]
  exact u
abbrev RealPowerByAnyStream := definition_6_7_2_spec

-- 171:20-25 A constant rational approximant recovers the earlier power operation.
theorem p171_l20 (x : ℝ) (hx : 0 < x) (q : ℚ) :
    RealPower x hx q = RationalPower x hx q :=
  tendsto_nhds_unique (RealPowerByAnyStream x hx q (fun _ => q) (ConstantLimit q))
    (ConstantLimit (RationalPower x hx q))
abbrev RationalPowerAgreement := p171_l20

-- 171:5-19 Compare the sequence construction with real powers on the positive base domain.
theorem definition_6_7_2_rpow (x : ℝ) (hx : 0 < x) (α : ℝ) : RealPower x hx α = x^α := by
  obtain ⟨q,hq⟩ := RationalApproximants α
  have k := RealPowerByAnyStream _ hx _ q hq
  unfold raised at k
  simp only [RationalPowerBridge] at k
  exact tendsto_nhds_unique k (Tendsto.rpow (ConstantLimit x) hq (.inl hx.ne'))
abbrev AnalyticPowerBridge := definition_6_7_2_rpow

-- 171:28-50 Add rational approximants termwise and pass the rational power law to the limit.
theorem proposition_6_7_3_b_add (x : ℝ) (hx : 0 < x) (q r : ℝ) :
    RealPower x hx (q+r) = RealPower x hx q * RealPower x hx r := by
  obtain ⟨a,h⟩ := RationalApproximants q
  obtain ⟨b,k⟩ := RationalApproximants r
  have t := RealPowerByAnyStream x hx (q+r) (fun i => a i+b i)
    (by unfold embedded; simpa [embedded] using theorem_6_1_19_a h k)
  unfold raised at t
  simp only [AddRationalExponents] at t
  exact tendsto_nhds_unique t (theorem_6_1_19_b (RealPowerByAnyStream _ hx _ _ h)
    (RealPowerByAnyStream _ hx _ _ k))
abbrev AddRealExponents := proposition_6_7_3_b_add

-- 171:26-27 Positive bases have strictly positive real powers.
theorem proposition_6_7_3_a (x : ℝ) (hx : 0 < x) (q : ℝ) : 0 < RealPower x hx q := by
  rw [AnalyticPowerBridge]
  exact Real.rpow_pos_of_pos hx _
abbrev RealPowerPositive := proposition_6_7_3_a

-- 171:26-27 Iterated powers multiply the real exponents.
theorem proposition_6_7_3_b_mul (x : ℝ) (hx : 0 < x) (q r : ℝ) :
    RealPower (RealPower x hx q) (RealPowerPositive x hx q) r = RealPower x hx (q*r) := by
  rw [AnalyticPowerBridge,AnalyticPowerBridge,AnalyticPowerBridge,Real.rpow_mul hx.le]
abbrev MultiplyRealExponents := proposition_6_7_3_b_mul

-- 171:26-27 Negating the exponent reciprocates the value.
theorem proposition_6_7_3_c (x : ℝ) (hx : 0 < x) (q : ℝ) :
    RealPower x hx (-q) = 1/RealPower x hx q := by
  rw [AnalyticPowerBridge,AnalyticPowerBridge,Real.rpow_neg hx.le,one_div]
abbrev NegateRealExponent := proposition_6_7_3_c

-- 171:26-27 Positive exponents preserve and reflect strict comparison between positive bases.
theorem proposition_6_7_3_d (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (q : ℝ) (p : 0 < q) :
    x > y ↔ RealPower x hx q > RealPower y hy q := by
  rw [AnalyticPowerBridge,AnalyticPowerBridge]
  exact (Real.rpow_lt_rpow_iff hy.le hx.le p).symm
abbrev PositiveRealExponentOrder := proposition_6_7_3_d

-- 171:26-27 Above one, strict order on exponents agrees with that on powers.
theorem proposition_6_7_3_e_above (x : ℝ) (hx : 0 < x) (q r : ℝ) (h : 1 < x) :
    RealPower x hx q > RealPower x hx r ↔ q > r := by
  rw [AnalyticPowerBridge,AnalyticPowerBridge]
  exact Real.rpow_lt_rpow_left_iff h
abbrev RealPowersAboveOne := proposition_6_7_3_e_above

-- 171:26-27 Below one, strict exponent order reverses.
theorem proposition_6_7_3_e_below (x : ℝ) (hx : 0 < x) (q r : ℝ) (h : x < 1) :
    RealPower x hx q > RealPower x hx r ↔ q < r := by
  rw [AnalyticPowerBridge,AnalyticPowerBridge]
  exact Real.rpow_lt_rpow_left_iff_of_base_lt_one hx h
abbrev RealPowersBelowOne := proposition_6_7_3_e_below

-- 171:52-52 Assemble all parts not demonstrated by addition of exponents.
theorem exercise_6_7_1 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (q r : ℝ) :
    0 < RealPower x hx q ∧
    RealPower (RealPower x hx q) (RealPowerPositive x hx q) r = RealPower x hx (q*r) ∧
    RealPower x hx (-q) = 1/RealPower x hx q ∧
    (0 < q → (x > y ↔ RealPower x hx q > RealPower y hy q)) ∧
    (1 < x → (RealPower x hx q > RealPower x hx r ↔ q > r)) ∧
    (x < 1 → (RealPower x hx q > RealPower x hx r ↔ q < r)) :=
  ⟨RealPowerPositive _ _ _,MultiplyRealExponents _ _ _ _,NegateRealExponent _ _ _,
    PositiveRealExponentOrder _ _ _ _ _,RealPowersAboveOne _ _ _ _,RealPowersBelowOne _ _ _ _⟩
abbrev RemainingRealPowerRules := exercise_6_7_1

end Tao.Analysis1.Chapter06

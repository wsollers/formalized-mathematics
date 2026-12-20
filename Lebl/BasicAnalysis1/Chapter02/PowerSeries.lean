import Lebl.BasicAnalysis1.Chapter02.MoreSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Polynomial.Taylor

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology
variable {u v : Sequence} {x y a b r : ℝ}

-- The argument z is the displacement from the center, including at z = 0.
def p106_l65 (u : Sequence) (z : ℝ) : Sequence := fun n => u n*z^n
abbrev Power := p106_l65
def p106_l72 (u : Sequence) := ∃ z : ℝ, z ≠ 0 ∧ seriesConv (Power u z)
abbrev NontrivialPower := p106_l72
theorem p106_l73 (u : Sequence) : absolute (Power u 0) ∧ OrderedSum (Power u 0) (u 0) := by
  have h : HasSum (Power u 0) (u 0) := by
    simpa [Power,p106_l65] using (hasSum_single 0 (f := Power u 0)
      (by intro i hi; simp [Power,p106_l65,hi]))
  exact ⟨absoluteBridge.mpr h.summable,h.tendsto_sum_nat⟩
abbrev CenterValue := p106_l73
def p107_l49 (F : ℝ → Sequence) (r : ℝ) :=
  0 ≤ r ∧ (∀ z, |z| < r → absolute (F z)) ∧ (∀ z, r < |z| → ¬seriesConv (F z))
abbrev Radius := p107_l49
def entire (F : ℝ → Sequence) := ∀ z, absolute (F z)
def inside (u : Sequence) (r : ℝ) := ∀ z : ℝ, |z| < r → absolute (Power u z)
def rootRate (u : Sequence) := eHigh (roots (Tail u 1))

theorem p108_l03 (u : Sequence) (z : ℝ) :
    rootRate (Power u z) = (↑|z| : EReal)*rootRate u := by
  have e : liftSeq (roots (Tail (Power u z) 1)) =
      fun i => (↑|z| : EReal)*liftSeq (roots (Tail u 1)) i := by
    ext i
    have q : (|z|^(i+1)) ^ reciprocal i = |z| := by
      simpa [reciprocal,idx,one_div] using
        Real.pow_rpow_inv_natCast (abs_nonneg z) (Nat.succ_ne_zero i)
    simp only [liftSeq,roots,Tail,definition_2_1_14,Power,p106_l65,abs_mul,abs_pow,
      Real.mul_rpow (abs_nonneg _) (pow_nonneg (abs_nonneg _) _),q,EReal.coe_mul]
    rw [mul_comm]
  unfold rootRate eHigh
  rw [e,EReal.limsup_const_mul_of_nonneg_of_ne_top
    (by exact_mod_cast abs_nonneg z) (EReal.coe_ne_top _)]
abbrev RootRateUnderEvaluation := p108_l03
theorem powerCriterion (u : Sequence) (z : ℝ) :
    ((↑|z| : EReal)*rootRate u < 1 → absolute (Power u z)) ∧
    (1 < (↑|z| : EReal)*rootRate u → ¬seriesConv (Power u z)) := by
  rw [← p108_l03]
  refine ⟨fun e => ?_,fun e => mt (proposition_2_5_6 1).mp (proposition_2_6_1.2 e)⟩
  exact absoluteBridge.mpr ((summable_nat_add_iff 1).mp
    (absoluteBridge.mp (proposition_2_6_1.1 e)))
theorem proposition_2_6_11 (u : Sequence) :
    (rootRate u = ⊤ → Radius (Power u) 0) ∧ (rootRate u = 0 → entire (Power u)) ∧
    (∀ R : ℝ, 0 < R → rootRate u = R → Radius (Power u) (1/R)) := by
  refine ⟨fun h => ⟨le_rfl,fun z e => (e.not_ge (abs_nonneg _)).elim,fun z e => ?_⟩,
    fun h z => (powerCriterion u z).1 (by simp [h]),
    fun R p h => ⟨by positivity,fun z e => ?_,fun z e => ?_⟩⟩
  · apply (powerCriterion u z).2
    rw [h,EReal.coe_mul_top_of_pos e]; exact EReal.coe_lt_top 1
  · apply (powerCriterion u z).1; rw [h,← EReal.coe_mul]; exact_mod_cast (lt_div_iff₀ p).mp e
  · apply (powerCriterion u z).2; rw [h,← EReal.coe_mul]; exact_mod_cast (div_lt_iff₀ p).mp e
abbrev CauchyHadamard := proposition_2_6_11
theorem classifyPower (u : Sequence) : entire (Power u) ∨ ∃ r, Radius (Power u) r := by
  obtain ⟨t,z,f⟩ := proposition_2_6_11 u
  by_cases h : rootRate u = ⊤
  · exact .inr ⟨_,t h⟩
  have g : 0 ≤ rootRate u := rootsHigh _
  rcases g.eq_or_lt with e|e
  · exact .inl (z e.symm)
  have c := EReal.coe_toReal h (bot_lt_of_lt e).ne'
  exact .inr ⟨_,f (rootRate u).toReal (EReal.toReal_pos e h) c.symm⟩
theorem proposition_2_6_10 (h : NontrivialPower u) :
    entire (Power u) ∨ ∃ r, 0 < r ∧ Radius (Power u) r := by
  rcases classifyPower u with g|⟨r,g⟩
  · exact .inl g
  obtain ⟨z,n,t⟩ := h
  exact .inr ⟨r,(abs_pos.mpr n).trans_le (not_lt.mp (fun e => g.2.2 z e t)),g⟩
abbrev RadiusDichotomy := @proposition_2_6_10
theorem p107_l50 (u : Sequence) :
    (entire (Power u) ↔ ∀ z, seriesConv (Power u z)) ∧
    (Radius (Power u) 0 ↔ ¬NontrivialPower u) := by
  refine ⟨⟨fun h z => proposition_2_5_15 (h z),fun h => ?_⟩,
    ⟨fun h ⟨z,e,t⟩ => h.2.2 z (abs_pos.mpr e) t,
     fun h => ⟨le_rfl,fun _ e => (e.not_ge (abs_nonneg _)).elim,
      fun z e t => h ⟨z,abs_pos.mp e,t⟩⟩⟩⟩
  rcases classifyPower u with g|⟨r,g⟩
  · exact g
  exact (g.2.2 (r+1) ((lt_add_one _).trans_le (le_abs_self _)) (h _)).elim
abbrev ExceptionalRadii := p107_l50

theorem example_2_6_7 (z : ℝ) :
    absolute (fun n => z^n/(Nat.factorial n:ℝ)) ∧
    OrderedSum (fun n => z^n/(Nat.factorial n:ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact ⟨absoluteBridge.mpr (Real.summable_pow_div_factorial z),
    (NormedSpace.expSeries_div_hasSum_exp z).tendsto_sum_nat⟩
abbrev ExponentialExpansion := example_2_6_7
abbrev expTerm (x : ℝ) (i : ℕ) := x^i/(Nat.factorial i:ℝ)
theorem p106_l82_counterexample : ∀ i : ℕ, 0 < i →
    expTerm 0 i = 0 ∧ expTerm 0 (i+1) = 0 := by
  intro i hi; simp [expTerm,hi.ne']
abbrev ExponentialRatioUndefinedAtCenter := p106_l82_counterexample

theorem p106_l82_corrected (n : x ≠ 0) :
    Lim (fun i => expTerm x (i+1)/expTerm x i) 0 ∧ Lim (ratio (expTerm x)) 0 := by
  have t : Lim (fun i => x*reciprocal i) 0 := by simpa using example_2_1_4.const_mul x
  have h : Lim (fun i => expTerm x (i+1)/expTerm x i) 0 := by
    apply t.congr'; apply Eventually.of_forall; intro i
    simp only [expTerm,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,pow_succ,reciprocal,idx]
    have : 0 < (Nat.factorial i : ℝ) := by positivity
    field_simp
    <;> ring
  exact ⟨h,by unfold ratio; simpa only [abs_div,abs_zero] using h.abs⟩
abbrev ExponentialRatioLimit := @p106_l82_corrected
abbrev logPower (z : ℝ) (i : ℕ) := z^(i+1)/idx i
theorem p107_l03_counterexample (i : ℕ) : logPower 0 i = 0 ∧ logPower 0 (i+1) = 0 := by
  simp [logPower]
abbrev LogSeriesRatioUndefinedAtCenter := p107_l03_counterexample
theorem p107_l03_corrected (n : x ≠ 0) : Lim (ratio (logPower x)) |x| := by
  have t : Lim (fun i => |x| * (idx i/(idx i+1))) |x| := by
    simpa using exercise_2_1_5.const_mul |x|
  apply t.congr'; apply Eventually.of_forall; intro i
  simp only [ratio,logPower,abs_div,abs_pow,abs_of_pos (idxPos _),pow_succ,idx]
  push_cast; field_simp; simp only [abs_mul,abs_pow]; ring
abbrev LogSeriesRatio := @p107_l03_corrected
theorem example_2_6_8 : Radius logPower 1 ∧ Conditional (logPower (-1)) ∧
    ¬seriesConv (logPower 1) := by
  have n (z : ℝ) (e : z ≠ 0) (i : ℕ) : logPower z i ≠ 0 :=
    div_ne_zero (pow_ne_zero _ e) (idxPos _).ne'
  refine ⟨⟨zero_le_one,fun z h => ?_,fun z h => ?_⟩,?_,?_⟩
  · by_cases e : z = 0
    · subst z; apply absoluteBridge.mpr; unfold logPower; simp
    exact (proposition_2_5_19 (n z e) (p107_l03_corrected e)).1 h
  · have e := abs_pos.mp (zero_lt_one.trans h)
    exact (proposition_2_5_19 (n z e) (p107_l03_corrected e)).2 h
  · rw [show logPower (-1) = alternating reciprocal by funext i; simp [logPower,alternating,reciprocal,swing,div_eq_mul_inv]]
    exact p093_l34
  · rw [show logPower 1 = reciprocal by funext i; simp [logPower,reciprocal]]
    exact example_2_5_11.2
abbrev OneConditionalEndpoint := example_2_6_8
theorem example_2_6_9 (n : x ≠ 0) :
    let y := fun i => idx i^(i+1)*x^(i+1)
    eHigh (roots y) = ⊤ ∧ ¬seriesConv y := by
  intro y
  have e (i) : roots y i = idx i*|x| := by
    unfold roots y
    rw [abs_mul,abs_pow,abs_pow,abs_of_pos (idxPos i),← mul_pow]
    simpa [reciprocal,idx,one_div] using Real.pow_rpow_inv_natCast
      (mul_nonneg (idxPos i).le (abs_nonneg x)) (Nat.succ_ne_zero i)
  have g : Tendsto (roots y) atTop atTop := by
    simp_rw [funext e]; exact (tendsto_mul_const_atTop_of_pos (abs_pos.mpr n)).mpr idxTop
  have h : eHigh (roots y) = ⊤ := (EReal.tendsto_coe_nhds_top_iff.mpr g).limsup_eq
  exact ⟨h,proposition_2_6_1.2 (by rw [h]; exact EReal.coe_lt_top 1)⟩
abbrev SelfPowersZeroRadius := @example_2_6_9

theorem powerProduct (u v : Sequence) (z : ℝ) :
    Power (Convolution u v) z = Convolution (Power u z) (Power v z) := by
  ext n
  simp only [Power,p106_l65,Convolution,p104_l38,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h : z^i*z^(n-i) = z^n := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  conv_lhs => rw [← h]
  ring
theorem proposition_2_6_12 (hu : inside u r) (hv : inside v r) (z α : ℝ) (l : |z| < r)
    (s : OrderedSum (Power u z) a) (t : OrderedSum (Power v z) b) :
    OrderedSum (Power (fun i => u i+v i) z) (a+b) ∧
    OrderedSum (Power (fun i => α*u i) z) (α*a) ∧
    OrderedSum (Power (Convolution u v) z) (a*b) := by
  rw [powerProduct]
  exact ⟨by unfold Power p106_l65; simpa [Power,p106_l65,add_mul] using addOrdered s t,
    by unfold Power p106_l65; simpa [Power,p106_l65,mul_assoc] using scaleOrdered α s,
    theorem_2_6_5 s t (.inl (hu z l))⟩
abbrev PowerSeriesArithmetic := @proposition_2_6_12
theorem p109_l06 (hu : inside u r) (hv : inside v r) (α : ℝ) :
    inside (fun i => u i+v i) r ∧ inside (fun i => α*u i) r ∧ inside (Convolution u v) r := by
  refine ⟨fun z h => ?_,fun z h => ?_,fun z h => ?_⟩
  · apply absoluteBridge.mpr
    unfold Power p106_l65
    simpa [Power,p106_l65,Pi.add_def,add_mul] using
      (absoluteBridge.mp (hu z h)).add (absoluteBridge.mp (hv z h))
  · apply absoluteBridge.mpr
    unfold Power p106_l65
    simpa [Power,p106_l65,mul_assoc] using (absoluteBridge.mp (hu z h)).mul_left α
  · rw [powerProduct]; exact exercise_2_6_2 (hu z h) (hv z h)
abbrev ArithmeticPreservesDisk := @p109_l06

theorem p109_l09 (P : Polynomial ℝ) (a : ℝ) :
    ∃ u : Sequence, (∀ᶠ n in atTop, u n = 0) ∧
      ∀ z, OrderedSum (Power u (z-a)) (P.eval z) := by
  let Q := Polynomial.taylor a P
  refine ⟨Q.coeff,(eventually_gt_atTop Q.natDegree).mono
    (fun _ e => Polynomial.coeff_eq_zero_of_natDegree_lt e),fun z => ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop Q.natDegree] with n hn
  rw [← Polynomial.taylor_eval_sub a P z]
  exact Polynomial.eval_eq_sum_range' hn _
abbrev CenteredPolynomial := p109_l09
theorem p109_l12 (x : ℝ) : 2*x^2-3*x+4 = 3+(x-1)+2*(x-1)^2 := by ring
abbrev ShiftQuadratic := p109_l12
theorem p109_l27 (P Q : Polynomial ℝ) (h : Q.eval a ≠ 0) :
    ∃ u : Sequence, ∀ᶠ z in 𝓝 a, OrderedSum (Power u (z-a)) (P.eval z/Q.eval z) := by
  have f : AnalyticAt ℝ (fun z => P.eval z) a :=
    AnalyticOnNhd.eval_polynomial P a (mem_univ _)
  have g : AnalyticAt ℝ (fun z => Q.eval z) a :=
    AnalyticOnNhd.eval_polynomial Q a (mem_univ _)
  obtain ⟨s,t⟩ := f.div g h
  refine ⟨s.coeff,?_⟩
  filter_upwards [t.eventually_hasSum_sub] with z hz
  apply HasSum.tendsto_sum_nat
  unfold Power p106_l65
  simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,
    Pi.div_apply,Power,p106_l65,mul_comm] using hz
abbrev RationalLocalExpansion := @p109_l27
theorem p109_l17 : Radius (fun z n => z^n) 1 ∧
    ∀ z : ℝ, |z| < 1 → OrderedSum (fun i => z^i) (1/(1-z)) :=
  ⟨⟨zero_le_one,fun _ h => absoluteBridge.mpr (summable_geometric_of_abs_lt_one h),
    fun _ h => example_2_5_10 ((le_abs.mp h.le).imp_right (fun h => by linarith))⟩,
    fun _ h => proposition_2_5_5 (abs_lt.mp h).1 (abs_lt.mp h).2⟩
abbrev GeometricRationalDisk := p109_l17
theorem p109_l24 (h : 1 < |x|) : 1 - x ≠ 0 ∧ ¬seriesConv (fun n => x^n) := by
  refine ⟨sub_ne_zero.mpr ?_,p109_l17.1.2.2 x h⟩
  rintro rfl
  norm_num at h
abbrev RationalValueOutsideDisk := @p109_l24

abbrev rationalTerms (z : ℝ) (i : ℕ) := (-1:ℝ)^i * idx i * z^(i+1)
theorem example_2_6_13 : Radius rationalTerms 1 ∧
    ∀ z, |z| < 1 → OrderedSum (rationalTerms z) (z/(1+2*z+z^2)) := by
  let f (z : ℝ) (n : ℕ) := (-z)^n
  have c (z : ℝ) : rationalTerms z = fun i => z*Convolution (f z) (f z) i := by
    ext i
    have e : Convolution (f z) (f z) i = ∑ _k ∈ Finset.range (i+1), (-z)^i := by
      apply Finset.sum_congr rfl; intro k hk
      unfold f; rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    rw [e, Finset.sum_const, neg_pow z i]; simp only [rationalTerms,idx,pow_succ,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; ring
  have s (z : ℝ) (h : |z| < 1) : absolute (f z) :=
    absoluteBridge.mpr (summable_geometric_of_abs_lt_one (by rwa [abs_neg]))
  refine ⟨⟨zero_le_one,fun z h => ?_,fun z h g => ?_⟩,fun z h => ?_⟩
  · rw [c]
    exact absoluteBridge.mpr ((absoluteBridge.mp (exercise_2_6_2 (s z h) (s z h))).mul_left z)
  · obtain ⟨i,hi⟩ := ((proposition_2_5_9 g).abs.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))).exists
    simp only [rationalTerms,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_pos (idxPos _)] at hi
    exact hi.not_ge (one_le_mul_of_one_le_of_one_le (by simp [idx]) (one_le_pow₀ h.le))
  · have q := p109_l17.2 (-z) (by rwa [abs_neg])
    rw [c,show z/(1+2*z+z^2) = z*(1/(1- -z)*(1/(1- -z))) by
      rw [show 1+2*z+z^2 = (1- -z)*(1- -z) by ring,div_eq_mul_inv,mul_inv]; ring]
    exact scaleOrdered _ (theorem_2_6_5 q q (.inl (s z h)))
abbrev DoublePoleExpansion := example_2_6_13
theorem p110_l13 (h : |x| < 1) :
    OrderedSum (fun n => (-x)^n) (1/(1+x)) ∧ OrderedSum (fun n => x^n) (1/(1-x)) ∧
    (x^3+x)/(x^2-1) = x+1/(1+x)-1/(1-x) := by
  obtain ⟨u,v⟩ := abs_lt.mp h
  refine ⟨by simpa using p109_l17.2 (-x) (by rwa [abs_neg]),p109_l17.2 _ h,?_⟩
  have g : x^2-1 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr v) (show 0 < 1+x by linarith)]
  have : 0 < 1+x := by linarith
  have : 0 < 1-x := by linarith
  field_simp; ring
abbrev PartialFractionsAtZero := @p110_l13

end Lebl.BasicAnalysis1.Chapter02

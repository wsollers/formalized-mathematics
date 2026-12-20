import Lebl.BasicAnalysis1.Chapter02.Cauchy
import Lebl.BasicAnalysis1.Chapter02.InfiniteLimits
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology
variable {x y : Sequence} {a b r : ℝ}

abbrev prefixSum (x : Sequence) (k : ℕ) := ∑ i ∈ Finset.range k, x i
def definition_2_5_1 (x : Sequence) (a : ℝ) := Lim (prefixSum x) a
abbrev OrderedSum := definition_2_5_1
def seriesConv (x : Sequence) := ∃ a, OrderedSum x a

theorem p087_l38 : OrderedSum x a ↔ Lim (fun i => prefixSum x (i+1)) a :=
  (tendsto_add_atTop_iff_nat 1).symm
abbrev OmitEmptySum := @p087_l38
theorem remark_2_5_2 (r : ℝ) (k : ℕ) :
    prefixSum (fun i => r^i) k = ∑ i ∈ Finset.Ico 1 (k+1), r^(i-1) := by
  rw [Finset.sum_Ico_eq_sub _ (Nat.succ_pos k),Finset.sum_range_succ']
  simp [prefixSum]
abbrev InitialExponentShift := remark_2_5_2
theorem remark_2_5_3 (x : Sequence) (k : ℕ) :
    prefixSum x (k+1) = prefixSum x k + x k := Finset.sum_range_succ ..
abbrev AppendOneTerm := remark_2_5_3

theorem p088_l26 (k : ℕ) :
    prefixSum (fun i => 1 / (2:ℝ)^(i+1)) k + 1/2^k = 1 := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih =>
    rw [remark_2_5_3,pow_succ]
    convert ih using 1
    field_simp
    <;> ring
abbrev DyadicRemainder := p088_l26
theorem example_2_5_4 : OrderedSum (fun i => 1 / (2:ℝ)^(i+1)) 1 := by
  simpa [OrderedSum,definition_2_5_1,Lim,prefixSum,pow_succ',div_mul_eq_div_div] using
    (hasSum_geometric_two' 1).tendsto_sum_nat
abbrev HalvingSeries := example_2_5_4

theorem p089_l03 (h : r ≠ 1) (n : ℕ) :
    prefixSum (fun i => r^i) n = (1-r^n)/(1-r) := by
  rw [prefixSum,geom_sum_eq h,← neg_div_neg_eq (1-r^n) (1-r),neg_sub,neg_sub]
abbrev FiniteGeometricSeries := @p089_l03
theorem proposition_2_5_5 (h : -1 < r) (g : r < 1) :
    OrderedSum (fun i => r^i) (1/(1-r)) := by
  have t := (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.mpr ⟨h,g⟩))
  simpa only [OrderedSum,definition_2_5_1,Lim,sub_zero,← p089_l03 g.ne] using t.div_const (1-r)
abbrev GeometricSum := @proposition_2_5_5
abbrev exercise_2_5_2 := @proposition_2_5_5
abbrev GeometricLimitExercise := @exercise_2_5_2

theorem splitPrefix (x : Sequence) (n m : ℕ) :
    prefixSum x (n+m) = prefixSum x m + prefixSum (Tail x m) n := by
  rw [Nat.add_comm, prefixSum, Finset.sum_range_add]
  simp only [prefixSum,Tail,definition_2_1_14, Nat.add_comm m]
theorem p089_l24 (m : ℕ) :
    OrderedSum (Tail x m) a ↔ OrderedSum x (prefixSum x m + a) := by
  unfold OrderedSum definition_2_5_1 Lim
  rw [← tendsto_add_atTop_iff_nat m (f := prefixSum x)]
  simp only [splitPrefix x _ m]
  constructor
  · exact fun h => tendsto_const_nhds.add h
  · intro h
    simpa using h.sub_const (prefixSum x m)
abbrev RecoverInitialBlock := @p089_l24
theorem proposition_2_5_6 (m : ℕ) : seriesConv x ↔ seriesConv (Tail x m) := by
  constructor
  · rintro ⟨a,t⟩
    exact ⟨a-prefixSum x m,(p089_l24 m).mpr (by simpa using t)⟩
  · rintro ⟨a,t⟩
    exact ⟨_,(p089_l24 m).mp t⟩
abbrev SeriesTailCriterion := @proposition_2_5_6
def definition_2_5_7 (x : Sequence) := CauchySeq (prefixSum x)
abbrev CauchySeries := definition_2_5_7
theorem p089_l49 : CauchySeries x ↔ seriesConv x := theorem_2_4_5
abbrev SeriesCompleteness := @p089_l49
theorem p089_l51 (x : Sequence) :
    (CauchySeries x ↔ ∀ ε : ℝ, 0 < ε → ∃ M, ∀ n ≥ M, ∀ k ≥ M,
      |prefixSum x n - prefixSum x k| < ε) ∧
    ∀ n k : ℕ, n ≤ k →
      |prefixSum x n - prefixSum x k| = |∑ i ∈ Finset.Ico n k, x i| := by
  refine ⟨definition_2_4_1,fun n k h => ?_⟩
  rw [abs_sub_comm,Finset.sum_Ico_eq_sub _ h]
abbrev PrefixDifferenceCriterion := p089_l51

theorem proposition_2_5_8 : CauchySeries x ↔
    ∀ ε : ℝ, 0 < ε → ∃ M, ∀ n ≥ M, ∀ k > n, |∑ i ∈ Finset.Ico n k, x i| < ε := by
  rw [CauchySeries,definition_2_5_7,definition_2_4_1]
  constructor
  · intro h ε e
    obtain ⟨M,t⟩ := h ε e
    refine ⟨M, fun n hn k hk => ?_⟩
    rw [Finset.sum_Ico_eq_sub _ hk.le]
    exact t k (hn.trans hk.le) n hn
  · intro h ε e
    obtain ⟨M,t⟩ := h ε e
    refine ⟨M,fun i hi j hj => ?_⟩
    rcases lt_trichotomy i j with l|rfl|l
    · rw [abs_sub_comm]; simpa [Finset.sum_Ico_eq_sub _ l.le,prefixSum] using t i hi j l
    · simpa using e
    · simpa [Finset.sum_Ico_eq_sub _ l.le,prefixSum] using t j hj i l
abbrev FiniteTailTest := @proposition_2_5_8
theorem proposition_2_5_9 (h : seriesConv x) : Lim x 0 := by
  rcases h with ⟨a,t⟩
  have u := (p087_l38.mp t).sub (show Lim (prefixSum x) a from t)
  simpa only [remark_2_5_3,add_sub_cancel_left,sub_self] using u
abbrev TermTest := @proposition_2_5_9
theorem example_2_5_10 (h : 1 ≤ r ∨ r ≤ -1) : ¬seriesConv (fun i => r^i) := by
  intro c
  obtain ⟨n,hn⟩ := ((proposition_2_5_9 c).abs.eventually (gt_mem_nhds
    (show |(0:ℝ)| < 1 by norm_num))).exists
  rw [abs_pow] at hn
  exact hn.not_ge (one_le_pow₀ (le_abs.mpr (h.imp_right fun v => by linarith)))
abbrev GeometricDivergence := @example_2_5_10

theorem p090_l98 (k : ℕ) : 1 + k / (2:ℝ) ≤ prefixSum reciprocal (2^k) := by
  induction k with
  | zero => norm_num [prefixSum,reciprocal,idx]
  | succ k ih =>
    rw [pow_succ,mul_two,splitPrefix,Nat.cast_succ]
    have e : (1:ℝ)/2 ≤ prefixSum (Tail reciprocal (2^k)) (2^k) := by
      calc
        _ = ∑ _i ∈ Finset.range (2^k), (1:ℝ)/(2*(2:ℝ)^k) := by
          simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          apply one_div_le_one_div_of_le (idxPos (i+2^k))
          have t := Finset.mem_range.mp hi
          unfold idx
          exact_mod_cast (show i+2^k+1 ≤ 2*2^k by omega)
    linarith
abbrev DyadicHarmonicBound := p090_l98
theorem example_2_5_11 : Lim reciprocal 0 ∧ ¬seriesConv reciprocal :=
  ⟨example_2_1_4,fun ⟨_,h⟩ => example_2_1_12.2.2.2 ⟨_,p087_l38.mp h⟩⟩
abbrev HarmonicSeriesDiverges := example_2_5_11
theorem scaleOrdered (r : ℝ) (h : OrderedSum x a) :
    OrderedSum (fun i => r*x i) (r*a) := by
  exact ((show Lim (prefixSum x) a from h).const_mul r).congr'
    (Eventually.of_forall fun n => Finset.mul_sum ..)
theorem addOrdered (h : OrderedSum x a) (g : OrderedSum y b) :
    OrderedSum (fun i => x i+y i) (a+b) := by
  exact ((show Lim (prefixSum x) a from h).add (show Lim (prefixSum y) b from g)).congr'
    (Eventually.of_forall fun n => by simp [prefixSum, Finset.sum_add_distrib])
theorem proposition_2_5_12 (r : ℝ) (h : OrderedSum x a) (g : OrderedSum y b) :
    OrderedSum (fun i => r*x i) (r*a) ∧ OrderedSum (fun i => x i+y i) (a+b) :=
  ⟨scaleOrdered r h,addOrdered h g⟩
abbrev SeriesLinearity := @proposition_2_5_12
theorem p091_l100 (h : |r| < 1) (m : ℕ) :
    OrderedSum (fun i => r^(m+i)) (r^m/(1-r)) := by
  simpa [pow_add,div_eq_mul_inv] using
    scaleOrdered (r^m) (proposition_2_5_5 (abs_lt.mp h).1 (abs_lt.mp h).2)
abbrev GeometricTailValue := @p091_l100
theorem p092_l17 : ∃ a b c d : ℝ, (a+b)*(c+d) ≠ a*c+b*d :=
  ⟨1,1,1,1,by norm_num⟩
abbrev FiniteDiagonalProductFails := p092_l17

theorem nonnegBridge (h : ∀ i, 0 ≤ x i) : seriesConv x ↔ Summable x :=
  exists_congr fun a => (hasSum_iff_tendsto_nat_of_nonneg h a).symm
theorem summableOrdered (h : Summable x) : seriesConv x := ⟨_,h.hasSum.tendsto_sum_nat⟩
theorem proposition_2_5_13 (h : ∀ i, 0 ≤ x i) :
    seriesConv x ↔ BddAbove (range (prefixSum x)) := by
  refine ⟨fun c => (p051_l14.mp (proposition_2_1_7 c)).1,?_⟩
  rintro ⟨B,u⟩
  exact (nonnegBridge h).mpr (summable_of_sum_range_le h (fun n => u (mem_range_self n)))
abbrev BoundedPartialSums := @proposition_2_5_13
theorem p092_l30 (h : ∀ i, 0 ≤ x i) :
    Monotone (prefixSum x) ∧ (∀ a, OrderedSum x a → IsLUB (range (prefixSum x)) a) ∧
    (¬seriesConv x → Tendsto (prefixSum x) atTop atTop) := by
  have m : Monotone (prefixSum x) := monotone_nat_of_le_succ fun i => by
    rw [remark_2_5_3]; exact le_add_of_nonneg_right (h i)
  refine ⟨m,fun a t => ?_, fun c => ?_⟩
  · have b := (proposition_2_5_13 h).mp ⟨a,t⟩
    rw [tendsto_nhds_unique (show Lim (prefixSum x) a from t) (tendsto_atTop_ciSup m b)]
    exact isLUB_ciSup b
  · exact (tendsto_atTop_of_monotone m).resolve_right c
abbrev PositiveSeriesDichotomy := @p092_l30

def absolute (x : Sequence) := seriesConv (fun i => |x i|)
def definition_2_5_14 (x : Sequence) := seriesConv x ∧ ¬absolute x
abbrev Conditional := definition_2_5_14
theorem absoluteBridge : absolute x ↔ Summable x := by
  rw [absolute,nonnegBridge (fun i => abs_nonneg _)]
  simpa only [Real.norm_eq_abs] using
    (show Summable (fun i => ‖x i‖) ↔ Summable x from
      ⟨fun h => h.of_norm,fun h => h.norm⟩)
theorem proposition_2_5_15 (h : absolute x) : seriesConv x :=
  summableOrdered (absoluteBridge.mp h)
abbrev AbsoluteImpliesOrdered := @proposition_2_5_15
theorem p093_l03 : ∃ x : Sequence, OrderedSum x (-1) ∧ OrderedSum (fun i => |x i|) 1 := by
  refine ⟨fun i => if i = 0 then -1 else 0, ?_, ?_⟩ <;>
    apply p087_l38.mpr <;> simp [prefixSum,Lim,apply_ite abs,tendsto_const_nhds]
abbrev AbsoluteSumMayDiffer := p093_l03
theorem exercise_2_5_10 (t : OrderedSum x a) (s : OrderedSum (fun i => |x i|) b) :
    |a| ≤ b :=
  le_of_tendsto_of_tendsto (show Lim (prefixSum x) a from t).abs s
    (Eventually.of_forall fun _ => Finset.abs_sum_le_sum_abs ..)
abbrev InfiniteTriangleInequality := @exercise_2_5_10
theorem p093_l08 (h : absolute x) :
    ∃ s t, OrderedSum x s ∧ OrderedSum (fun i => |x i|) t ∧ |s| ≤ t := by
  obtain ⟨s,u⟩ := proposition_2_5_15 h
  obtain ⟨t,v⟩ := h
  exact ⟨s,t,u,v,exercise_2_5_10 u v⟩
abbrev AbsoluteConvergenceBoundsSum := @p093_l08

theorem proposition_2_5_16 (p : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) :
    (seriesConv y → seriesConv x) ∧ (¬seriesConv x → ¬seriesConv y) := by
  have t : seriesConv y → seriesConv x := fun g =>
    (nonnegBridge p).mpr (Summable.of_nonneg_of_le p h
      ((nonnegBridge (fun i => (p i).trans (h i))).mp g))
  exact ⟨t,mt t⟩
abbrev ComparePositiveSeries := @proposition_2_5_16
abbrev pTerm (p : ℝ) (i : ℕ) := 1 / idx i ^ p
theorem proposition_2_5_17 (p : ℝ) : seriesConv (pTerm p) ↔ 1 < p := by
  rw [nonnegBridge (fun i => by unfold pTerm idx; positivity)]
  unfold pTerm
  simpa [idx] using ((summable_nat_add_iff 1
    (f := fun n : ℕ => 1/(n:ℝ)^p)).trans Real.summable_one_div_nat_rpow)
abbrev PowerSeriesThreshold := proposition_2_5_17
theorem p094_l99 (h : 0 < a) (p : ℝ) : a^p = Real.exp (p * Real.log a) := by
  rw [Real.rpow_def_of_pos h,mul_comm]
abbrev LogarithmicExponent := @p094_l99

theorem p095_l20 (p : ℝ) (h : 1 < p) :
    let r := 1 / (2:ℝ)^(p-1)
    (∀ k : ℕ, 2 ≤ k → prefixSum (pTerm p) (2^k-1) < prefixSum (fun i => r^i) k) ∧
    ∀ n, prefixSum (pTerm p) n < 1/(1-r) := by
  intro r
  have hp : 0 < p := zero_lt_one.trans h
  have hr : r < 1 := by
    unfold r
    rw [one_div]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (sub_pos.mpr h))
  have pos : 0 < r := by unfold r; positivity
  have eq (k : ℕ) : (2:ℝ)^k * (1/((2:ℝ)^k)^p) = r^k := by
    unfold r
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one,one_div_div,div_pow,
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm p,
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_one_div]
  have block (k : ℕ) (l : 1 ≤ k) :
      prefixSum (Tail (pTerm p) (2^k-1)) (2^k) < r^k := by
    let c := 1/((2:ℝ)^k)^p
    have count : (∑ _i ∈ Finset.range (2^k), c) = r^k := by
      simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,
        Nat.cast_ofNat,c] using eq k
    have v (i : ℕ) : idx (i+(2^k-1)) = i+(2:ℝ)^k := by
      have : 0 < (2:ℕ)^k := by positivity
      unfold idx
      exact_mod_cast (show i+(2^k-1)+1 = i+2^k by omega)
    rw [← count]
    unfold prefixSum Tail definition_2_1_14 pTerm c
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨1,Finset.mem_range.mpr ?_,?_⟩
    · rw [v]
      exact one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left (by positivity)) hp.le)
    · exact one_lt_pow₀ (by decide) (by omega)
    · rw [v]
      exact one_div_lt_one_div_of_lt (by positivity)
        (Real.rpow_lt_rpow (by positivity) (lt_add_of_pos_left _ (by positivity)) hp)
  have step (k : ℕ) (l : 1 ≤ k)
      (ih : prefixSum (pTerm p) (2^k-1) ≤ prefixSum (fun i => r^i) k) :
      prefixSum (pTerm p) (2^(k+1)-1) < prefixSum (fun i => r^i) (k+1) := by
    have : 0 < (2:ℕ)^k := by positivity
    rw [show (2:ℕ)^(k+1)-1 = 2^k+(2^k-1) by rw [pow_succ]; omega,
      splitPrefix,remark_2_5_3]
    exact add_lt_add_of_le_of_lt ih (block k l)
  have finite (k : ℕ) (l : 2 ≤ k) :
      prefixSum (pTerm p) (2^k-1) < prefixSum (fun i => r^i) k := by
    induction k,l using Nat.le_induction with
    | base => exact step 1 le_rfl (by norm_num [prefixSum,pTerm,idx])
    | succ k l ih => exact step k (by omega) ih.le
  refine ⟨finite,fun n => ?_⟩
  have m := (p092_l30 (x := pTerm p) (fun i => by unfold pTerm idx; positivity)).1
  have large (i : ℕ) : i < 2^i := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ]; omega
  have j : n ≤ 2^(n+2)-1 := by have := large (n+2); omega
  have s := (p092_l30 (x := fun i => r^i) (fun i => by positivity)).2.1 (1/(1-r))
    (proposition_2_5_5 (by linarith) hr)
  exact ((m j).trans_lt (finite _ (by omega))).trans_le (s.1 (mem_range_self _))
abbrev DyadicPowerSumBound := p095_l20

theorem p095_l109 : OrderedSum (fun i => 1/idx i^2) (Real.pi^2/6) := by
  have t := (p089_l24 1 (x := fun n => 1/(n:ℝ)^2) (a := Real.pi^2/6)).mpr
    (by simpa [OrderedSum,definition_2_5_1,Lim,prefixSum] using hasSum_zeta_two.tendsto_sum_nat)
  unfold Tail definition_2_1_14 at t
  simpa [idx] using t
abbrev BaselSum := p095_l109
theorem p095_l110 (p : ℝ) (h : 1 < p) :
    ∃ s : ℝ, OrderedSum (pTerm p) s ∧ riemannZeta p = (s : ℂ) := by
  have t := (nonnegBridge (x := pTerm p) (fun i => by unfold pTerm idx; positivity)).mp
    ((proposition_2_5_17 p).mpr h)
  refine ⟨_,t.hasSum.tendsto_sum_nat,?_⟩
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using h),Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  rw [pTerm,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_cpow (idxPos i).le]
  simp [idx]
abbrev ZetaOnConvergenceHalfLine := p095_l110
theorem example_2_5_18 : seriesConv (fun i => 1/(idx i^2+1)) :=
  (proposition_2_5_16 (fun i => by positivity)
    (y := fun i => 1/idx i^2) (fun i => one_div_le_one_div_of_le
      (by have := idxPos i; positivity) (by linarith))).1 ⟨_,p095_l109⟩
abbrev ShiftedQuadraticSeries := example_2_5_18

theorem p096_l05 (h : 0 < r) (i : ℕ) : ratio (fun n => r^n) i = r := by
  simp [ratio,abs_of_pos h,pow_succ',h.ne']
abbrev ConstantGeometricRatio := @p096_l05
theorem exercise_2_5_6_a (nz : ∀ᶠ i in atTop, x i ≠ 0) (h : r < 1)
    (b : ∀ᶠ i in atTop, ratio x i < r) : absolute x :=
  absoluteBridge.mpr (ratioSummable nz h (b.mono fun _ t => t.le))
abbrev UniformRatioBound := @exercise_2_5_6_a
theorem p098_l33 : eHigh (ratio x) < 1 ↔
    ∃ r : ℝ, r < 1 ∧ ∀ᶠ i in atTop, ratio x i < r := by
  constructor
  · intro h; obtain ⟨r,u,v⟩ := EReal.exists_between_coe_real h
    exact ⟨r,by exact_mod_cast v,(eventually_lt_of_limsup_lt u).mono fun _ e =>
      EReal.coe_lt_coe_iff.mp e⟩
  · rintro ⟨r,h,t⟩
    exact lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault)
      (t.mono fun _ e => EReal.coe_le_coe e.le)) (by exact_mod_cast h)
abbrev LimsupRatioBound := @p098_l33
theorem exercise_2_5_6_b (nz : ∀ᶠ i in atTop, x i ≠ 0)
    (b : ∀ᶠ i in atTop, 1 ≤ ratio x i) : ¬seriesConv x := by
  obtain ⟨M,h⟩ := eventually_atTop.mp (nz.and b)
  have m (i : ℕ) (hi : M ≤ i) : |x M| ≤ |x i| := by
    induction i,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      exact ih.trans ((one_le_div (abs_pos.mpr (h i hi).1)).mp (h i hi).2)
  intro c
  have u := ge_of_tendsto (proposition_2_5_9 c).abs (eventually_atTop.mpr ⟨M,m⟩)
  exact (abs_pos.mpr (h M le_rfl).1).not_ge (by simpa using u)
abbrev NonshrinkingRatio := @exercise_2_5_6_b
theorem proposition_2_5_19 (nz : ∀ i, x i ≠ 0) (t : Lim (ratio x) a) :
    (a < 1 → absolute x) ∧ (1 < a → ¬seriesConv x) := by
  constructor
  · intro h; obtain ⟨r,u,v⟩ := exists_between h
    exact exercise_2_5_6_a (Eventually.of_forall nz) v (t.eventually (gt_mem_nhds u))
  · intro h
    exact exercise_2_5_6_b (Eventually.of_forall nz) (t.eventually_const_le h)
abbrev RatioTest := @proposition_2_5_19
theorem example_2_5_20 : absolute (facTerm 2) :=
  (proposition_2_5_19 (fun i => by unfold facTerm fac; positivity)
    example_2_2_13.1).1 zero_lt_one
abbrev FactorialSeries := example_2_5_20

end Lebl.BasicAnalysis1.Chapter02

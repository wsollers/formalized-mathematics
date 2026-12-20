import Lebl.BasicAnalysis1.Chapter02.Series
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology
variable {x y : Sequence} {a b : ℝ}

theorem exercise_2_5_1 (h : ∀ k : ℕ, prefixSum x (k+1) = idx k / (idx k+1)) :
    (∀ i, x i = 1/(idx i*(idx i+1))) ∧ OrderedSum x 1 := by
  have g (k : ℕ) : prefixSum x k = k / ((k:ℝ)+1) := by
    cases k with
    | zero => simp [prefixSum]
    | succ k => simpa [idx] using h k
  refine ⟨fun i => ?_,p087_l38.mpr (by simp only [h]; exact exercise_2_1_5)⟩
  have t := h i
  rw [remark_2_5_3,g] at t
  unfold idx at *
  field_simp at t ⊢
  nlinarith
abbrev RecoverTelescopingTerms := @exercise_2_5_1

theorem harmonicComparison (p : ∀ i, 0 ≤ x i) (c : ℝ)
    (h : ∀ i, reciprocal i ≤ c*x i) : ¬seriesConv x := by
  rintro ⟨a,t⟩
  exact example_2_5_11.2 ((proposition_2_5_16
    (fun i => by unfold reciprocal idx; positivity) h).1 ⟨_,scaleOrdered c t⟩)
theorem exercise_2_5_3_a : ¬seriesConv (fun i => 3/(9*idx i+1)) := by
  apply harmonicComparison (fun i => by unfold idx; positivity) 4
  intro i; unfold reciprocal idx; field_simp; linarith
abbrev LinearDenominatorDiverges := exercise_2_5_3_a
theorem exercise_2_5_3_b : ¬seriesConv (fun i => 1/(2*idx i-1)) := by
  have p (i : ℕ) : 0 < 2*idx i-1 := by unfold idx; linarith
  apply harmonicComparison (fun i => (one_div_pos.mpr (p i)).le) 2
  intro i
  rw [← mul_div_assoc, mul_one]
  exact (div_le_div_iff₀ (idxPos i) (p i)).mpr (by linarith)
abbrev OddHarmonicDiverges := exercise_2_5_3_b
theorem exercise_2_5_3_c : absolute (fun i => swing i/idx i^2) := by
  simp only [absolute,abs_div,swingAbs,abs_pow,abs_of_pos (idxPos _),abs_neg,abs_one,one_pow]
  exact ⟨_,p095_l109⟩
abbrev AlternatingSquaresAbsolute := exercise_2_5_3_c
theorem exercise_2_5_3_d : OrderedSum (fun i => 1/(idx i*(idx i+1))) 1 := by
  apply p087_l38.mpr
  have e (i : ℕ) : 1 / (idx i * (idx i+1)) = -reciprocal (i+1) - -reciprocal i := by
    unfold reciprocal idx; push_cast; field_simp; ring
  simp only [prefixSum,e,Finset.sum_range_sub (fun i => -reciprocal i)]
  have t := (example_2_1_4.comp (tendsto_add_atTop_nat 1)).neg.sub_const (-reciprocal 0)
  simpa [Function.comp_def,reciprocal,idx] using t
abbrev TelescopingUnitSum := exercise_2_5_3_d
theorem exercise_2_5_3_e : seriesConv (fun i => idx i * Real.exp (-(idx i)^2)) := by
  apply summableOrdered
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul 1 (r := 1) zero_lt_one)
  apply Summable.of_norm_bounded h
  intro i
  have p : 1 ≤ idx i := by simp [idx]
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  simp only [Nat.cast_add,Nat.cast_one,pow_one,neg_one_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (idxPos i).le
abbrev GaussianWeightConverges := exercise_2_5_3_e

def pairs (x : Sequence) : Sequence := fun i => x (2*i) + x (2*i+1)
theorem pairSum (x : Sequence) (k : ℕ) : prefixSum (pairs x) k = prefixSum x (2*k) := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih =>
    rw [remark_2_5_3,ih,Nat.mul_succ,remark_2_5_3,remark_2_5_3]
    exact (add_assoc ..).symm
theorem pairConv (c : seriesConv x) : seriesConv (pairs x) := by
  rcases c with ⟨a,t⟩
  exact ⟨a,((show Lim (prefixSum x) a from t).comp oddsStrict.tendsto_atTop).congr'
    (Eventually.of_forall fun k => (pairSum x k).symm)⟩
theorem exercise_2_5_4_a (h : seriesConv x) :
    seriesConv (fun i => x (2*i+1)+x (2*i+2)) :=
  pairConv ((proposition_2_5_6 1).mp h)
abbrev PairedTailConverges := @exercise_2_5_4_a
theorem exercise_2_5_4_b :
    seriesConv (fun i => swing (2*i+1)+swing (2*i+2)) ∧ ¬seriesConv swing := by
  have e (i : ℕ) : swing (2*i+1)+swing (2*i+2) = 0 := by
    rw [show 2*i+2 = odds (i+1) by unfold odds; omega,swingOdd,show 2*i+1 = evens i from rfl,
      swingEven]; norm_num
  simp only [e]
  exact ⟨summableOrdered summable_zero,fun c => example_2_1_5 ⟨_,proposition_2_5_9 c⟩⟩
abbrev PairingHidesDivergence := exercise_2_5_4_b

theorem exercise_2_5_5 {n : ℕ} (u : Fin n → Sequence) (s : Fin n → ℝ)
    (h : ∀ i, OrderedSum (u i) (s i)) :
    OrderedSum (fun k => ∑ i, u i k) (∑ i, s i) := by
  unfold OrderedSum definition_2_5_1 Lim
  have t := tendsto_finsetSum Finset.univ
    (fun i _ => (show Lim (prefixSum (u i)) (s i) from h i))
  exact t.congr' (Eventually.of_forall fun _ => Finset.sum_comm)
abbrev InterchangeFiniteOuterSum := @exercise_2_5_5
theorem exercise_2_5_7 (m : Antitone x) (h : seriesConv x) :
    Lim (fun i => idx i*x i) 0 := by
  have p (i : ℕ) : 0 ≤ x i := le_of_tendsto (proposition_2_5_9 h)
    ((eventually_ge_atTop i).mono fun _ e => m e)
  apply definition_2_1_2.mpr
  intro ε e
  obtain ⟨M,g⟩ := proposition_2_5_8.mp (p089_l49.mpr h) (ε/2) (by positivity)
  refine ⟨M+M,fun i hi => ?_⟩
  have u : (↑(i+1-M):ℝ)*x i ≤ ∑ k ∈ Finset.Ico M (i+1), x k := by
    calc
      _ = ∑ _k ∈ Finset.Ico M (i+1), x i := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk => m (Nat.le_of_lt_succ (Finset.mem_Ico.mp hk).2)
  have v : idx i ≤ 2*↑(i+1-M) := by
    unfold idx; exact_mod_cast (show i+1 ≤ 2*(i+1-M) by omega)
  have w := (le_abs_self _).trans_lt (g M le_rfl (i+1) (by omega))
  rw [sub_zero,abs_of_nonneg (mul_nonneg (idxPos i).le (p i))]
  nlinarith [mul_le_mul_of_nonneg_right v (p i)]
abbrev DecreasingTermsLittleO := @exercise_2_5_7

theorem exercise_2_5_13_a (m : ℕ) (p : 0 < m)
    (h : Lim (fun k => prefixSum x (m*(k+1))) a) (z : Lim x 0) : OrderedSum x a := by
  have t : Lim (fun k => prefixSum x (m*k)) a :=
    (tendsto_add_atTop_iff_nat 1 (f := fun k => prefixSum x (m*k))).mp h
  have d (j : ℕ) : Lim (fun k => prefixSum x (m*k+j)) a := by
    induction j with
    | zero => simpa using t
    | succ j ih =>
      have f : Tendsto (fun k : ℕ => m*k+j) atTop atTop :=
        (show StrictMono (fun k : ℕ => m*k+j) from fun _ _ e =>
          Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left e p) _).tendsto_atTop
      simpa only [Function.comp_def,← Nat.add_assoc,remark_2_5_3,add_zero] using ih.add (z.comp f)
  apply definition_2_1_2.mpr
  intro ε e
  choose N hN using fun j => definition_2_1_2.mp (d j) ε e
  let B := (Finset.range m).sup N
  refine ⟨m*B,fun i hi => ?_⟩
  have q : N (i%m) ≤ B := Finset.le_sup (f := N) (Finset.mem_range.mpr (Nat.mod_lt _ p))
  have g := hN (i%m) (i/m) (q.trans ((Nat.le_div_iff_mul_le p).mpr (by rwa [mul_comm])))
  rwa [Nat.div_add_mod] at g
abbrev FixedStrideAndNullIncrements := @exercise_2_5_13_a
theorem exercise_2_5_13_b_refutation (h : Lim (fun k => prefixSum x (2*(k+1))) a)
    (t : Lim x b) : b = 0 := by
  have d : OrderedSum (pairs x) a := p087_l38.mpr (by simpa only [pairSum] using h)
  have v : Lim (pairs x) (b+b) :=
    (t.comp oddsStrict.tendsto_atTop).add (t.comp evensStrict.tendsto_atTop)
  have e := tendsto_nhds_unique v (proposition_2_5_9 ⟨a,d⟩)
  linarith
abbrev EvenPrefixesForceZeroIfLimitExists := @exercise_2_5_13_b_refutation

theorem exercise_2_5_13_b_corrected : Lim (fun k => prefixSum swing (2*(k+1))) 0 ∧
    ¬Lim swing 0 ∧ ¬seriesConv swing := by
  have e : pairs swing = fun _ => 0 := by
    ext i; change swing (odds i)+swing (evens i) = 0; simp
  simp only [← pairSum,e,prefixSum,Finset.sum_const_zero]
  exact ⟨tendsto_const_nhds,fun t => example_2_1_5 ⟨_,t⟩,exercise_2_5_4_b.2⟩
abbrev EvenSumsInsufficient := exercise_2_5_13_b_corrected

def alternating (x : Sequence) : Sequence := fun i => swing i*x i
theorem p098_l50 (i : ℕ) : pairs (alternating reciprocal) i =
    -(1/(idx (2*i)*(idx (2*i)+1))) := by
  change swing (odds i)*reciprocal (2*i) + swing (evens i)*reciprocal (2*i+1) = _
  rw [swingOdd,swingEven]
  unfold reciprocal idx; push_cast; field_simp; ring
abbrev PairHarmonicTerms := p098_l50
theorem exercise_2_5_8 : seriesConv (alternating reciprocal) := by
  have g : Summable (fun i => 1/(idx i*(idx i+1))) :=
    (nonnegBridge (fun i => by unfold idx; positivity)).mp ⟨_,exercise_2_5_3_d⟩
  have d : Summable (pairs (alternating reciprocal)) := by
    simpa only [funext p098_l50,Function.comp_def,odds] using
      (g.comp_injective oddsStrict.injective).neg
  refine ⟨∑' i, pairs (alternating reciprocal) i,exercise_2_5_13_a 2 (by decide) ?_ ?_⟩
  · simpa only [← pairSum] using p087_l38.mp (show OrderedSum _ _ from d.hasSum.tendsto_sum_nat)
  · exact exercise_2_2_12_a p054_l24.1 example_2_1_4
abbrev AlternatingHarmonicPairs := exercise_2_5_8
theorem p093_l34 : Conditional (alternating reciprocal) := by
  refine ⟨exercise_2_5_8,?_⟩
  have e (i : ℕ) : |reciprocal i| = reciprocal i := abs_of_pos (one_div_pos.mpr (idxPos i))
  simpa only [absolute,alternating,abs_mul,swingAbs,one_mul,e] using example_2_5_11.2
abbrev HarmonicConditional := p093_l34

theorem boundedProduct (h : bounded x) (g : absolute y) :
    absolute (fun i => x i * y i) := by
  obtain ⟨B,t⟩ := h
  apply absoluteBridge.mpr
  apply Summable.of_norm_bounded ((absoluteBridge.mp g).norm.mul_left B)
  intro i
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (t i) (norm_nonneg _)
theorem exercise_2_5_9_a (h : absolute x) (g : absolute y) :
    absolute (fun i => x i * y i) :=
  boundedProduct (proposition_2_1_7 ⟨_,proposition_2_5_9 (proposition_2_5_15 h)⟩) g
abbrev AbsoluteDiagonalProduct := @exercise_2_5_9_a
theorem exercise_2_5_9_b : ∃ x y : Sequence, absolute (fun i => x i*y i) ∧
    ¬absolute x ∧ ¬absolute y := by
  refine ⟨reciprocal,reciprocal,?_,mt proposition_2_5_15 example_2_5_11.2,
    mt proposition_2_5_15 example_2_5_11.2⟩
  have e (i : ℕ) : |reciprocal i * reciprocal i| = 1/idx i^2 := by
    rw [abs_of_nonneg (mul_self_nonneg _),reciprocal,← sq,div_pow,one_pow]
  simp only [absolute,e]; exact ⟨_,p095_l109⟩
abbrev ReciprocalProductConverse := exercise_2_5_9_b
theorem exercise_2_5_9_c : ∃ x y : Sequence, (∀ i, x i*y i ≠ 0) ∧
    absolute x ∧ absolute y ∧ absolute (fun i => x i*y i) ∧
    ∃ a b c, OrderedSum x a ∧ OrderedSum y b ∧ OrderedSum (fun i => x i*y i) c ∧ a*b ≠ c := by
  let z : Sequence := fun i => ((1:ℝ)/2)^i
  have p : absolute z := absoluteBridge.mpr hasSum_geometric_two.summable
  have t : OrderedSum z 2 := hasSum_geometric_two.tendsto_sum_nat
  refine ⟨z,z,fun i => by unfold z; positivity,p,p,exercise_2_5_9_a p p,2,2,
    1/(1-(1/2)^2),t,t,?_,by norm_num⟩
  have e (i : ℕ) : z i*z i = (((1:ℝ)/2)^2) ^ i := by
    unfold z; rw [← sq,← pow_mul,Nat.mul_comm,pow_mul]
  simp only [e]; exact proposition_2_5_5 (by norm_num) (by norm_num)
abbrev InfiniteDiagonalProductFails := exercise_2_5_9_c
theorem exercise_2_5_11 (p : ∀ i, 0 < x i) (q : ∀ i, 0 < y i)
    (h : Lim (fun i => x i/y i) a) (u : 0 < a) : seriesConv x ↔ seriesConv y := by
  rw [nonnegBridge (fun i => (p i).le),nonnegBridge (fun i => (q i).le)]
  constructor
  · intro t
    apply Summable.of_norm_bounded_eventually (t.mul_left (a/2)⁻¹)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h.eventually_const_le (show a/2 < a by linarith)] with i e
    rw [Real.norm_eq_abs,abs_of_pos (q i),le_inv_mul_iff₀ (by positivity)]
    exact (le_div_iff₀ (q i)).mp e
  · intro t
    apply Summable.of_norm_bounded_eventually (t.mul_left (a+1))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h.eventually_le_const (show a < a+1 by linarith)] with i e
    rw [Real.norm_eq_abs,abs_of_pos (p i)]
    exact (div_le_iff₀ (q i)).mp e
abbrev LimitComparison := @exercise_2_5_11
abbrev exercise_2_5_12 := p085_l59
abbrev HarmonicFixedDifferences := exercise_2_5_12
theorem exercise_2_5_14 (p : ∀ i, 0 ≤ x i) (h : seriesConv x) :
    seriesConv (fun i => x i^2) := by
  have g := absoluteBridge.mpr ((nonnegBridge p).mp h)
  simpa only [sq] using proposition_2_5_15 (exercise_2_5_9_a g g)
abbrev PositiveSquareSeries := @exercise_2_5_14

theorem exercise_2_5_17 (b : bounded (prefixSum x)) (t : Lim y 0)
    (v : absolute (fun i => y (i+1)-y i)) : seriesConv (fun i => y i*x i) := by
  let u : Sequence := fun i => prefixSum x (i+1) * (y (i+1)-y i)
  have h : bounded (fun i => prefixSum x (i+1)) := by
    obtain ⟨B,g⟩ := b; exact ⟨B,fun i => g _⟩
  obtain ⟨a,s⟩ := proposition_2_5_15 (boundedProduct h v)
  have e (n : ℕ) : prefixSum (fun i => y i*x i) n =
      prefixSum x n * y n - prefixSum u n := by
    induction n with
    | zero => simp [prefixSum]
    | succ n ih =>
      rw [remark_2_5_3,ih,remark_2_5_3 x,remark_2_5_3 u]
      unfold u; rw [remark_2_5_3 x]; ring
  exact ⟨0-a,((exercise_2_2_12_a b t).sub (show Lim (prefixSum u) a from s)).congr'
    (Eventually.of_forall fun i => (e i).symm)⟩
abbrev AbelBoundedVariation := @exercise_2_5_17

end Lebl.BasicAnalysis1.Chapter02

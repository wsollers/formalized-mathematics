import Lebl.BasicAnalysis1.Chapter02.SequenceExercises
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology
variable {x y z : Sequence} {a b r : ℝ}

theorem lemma_2_2_1 (u : Lim x a) (v : Lim y a) (l : ∀ i, x i ≤ z i) (h : ∀ i, z i ≤ y i) :
    Lim z a := tendsto_of_tendsto_of_tendsto_of_le_of_le u v l h
abbrev Squeeze := @lemma_2_2_1

theorem example_2_2_2 : Lim (fun i => 1 / (idx i * √(idx i))) 0 := by
  apply lemma_2_2_1 tendsto_const_nhds example_2_1_4
  · intro i; unfold idx; positivity
  · intro i
    exact one_div_le_one_div_of_le (idxPos i) (le_mul_of_one_le_right (idxPos i).le
      (by simpa using Real.sqrt_le_sqrt (show 1 ≤ idx i by unfold idx; simp)))
abbrev ReciprocalThreeHalves := example_2_2_2

theorem lemma_2_2_3 (u : Lim x a) (v : Lim y b) (h : ∀ i, x i ≤ y i) : a ≤ b :=
  le_of_tendsto_of_tendsto u v (Eventually.of_forall h)
abbrev OrderAtLimit := @lemma_2_2_3

theorem corollary_2_2_4 (u : Lim x a) :
    ((∀ i, 0 ≤ x i) → 0 ≤ a) ∧ ∀ l h, (∀ i, x i ∈ Icc l h) → a ∈ Icc l h :=
  ⟨lemma_2_2_3 tendsto_const_nhds u,fun _ _ b =>
    ⟨lemma_2_2_3 tendsto_const_nhds u (fun i => (b i).1),
     lemma_2_2_3 u tendsto_const_nhds (fun i => (b i).2)⟩⟩
abbrev ClosedBoundsPassToLimit := @corollary_2_2_4

theorem p062_l48 : (∀ i, -reciprocal i < 0 ∧ 0 < reciprocal i) ∧
    Lim (fun i => -reciprocal i) 0 ∧ Lim reciprocal 0 :=
  ⟨fun i => let h := one_div_pos.mpr (idxPos i); ⟨neg_neg_of_pos h,h⟩,
   by simpa using example_2_1_4.neg,example_2_1_4⟩
abbrev StrictOrderCanCollapse := p062_l48

theorem proposition_2_2_5 (u : Lim x a) (v : Lim y b) :
    Lim (fun i => x i + y i) (a+b) ∧ Lim (fun i => x i - y i) (a-b) ∧
    Lim (fun i => x i * y i) (a*b) ∧
    (b ≠ 0 → (∀ i, y i ≠ 0) → Lim (fun i => x i / y i) (a/b)) :=
  ⟨u.add v,u.sub v,u.mul v,fun h _ => u.div v h⟩
abbrev AlgebraOfLimits := @proposition_2_2_5

theorem p064_l60 (u : Lim x a) (h : a ≠ 0) :
    Lim (fun i => 1/x i) (1/a) ∧ ∀ᶠ i in atTop, |a|/2 < |x i| :=
  ⟨tendsto_const_nhds.div u h, u.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr h)))⟩
abbrev ReciprocalAndSeparation := @p064_l60

theorem p065_l03 (u : Lim x a) (c : ℝ) :
    Lim (fun i => c*x i) (c*a) ∧ Lim (fun i => c+x i) (c+a) ∧
    Lim (fun i => c-x i) (c-a) ∧ (a ≠ 0 → Lim (fun i => c/x i) (c/a)) ∧
    Lim (fun i => x i - c) (a-c) ∧ Lim (fun i => x i/c) (a/c) :=
  ⟨u.const_mul _,u.const_add _,tendsto_const_nhds.sub u,fun h => tendsto_const_nhds.div u h,
   u.sub_const _,u.div_const _⟩
abbrev ConstantOperations := @p065_l03

theorem exercise_2_2_3 (u : Lim x a) (k : ℕ) : Lim (fun i => x i ^ k) (a^k) := by
  induction k with
  | zero => simpa only [pow_zero] using example_2_1_3
  | succ k ih => simpa only [pow_succ] using ih.mul u
abbrev PowersByInduction := @exercise_2_2_3

theorem proposition_2_2_6 (u : Lim x a) (h : ∀ i, 0 ≤ x i) :
    0 ≤ a ∧ Lim (fun i => √(x i)) (√a) := ⟨(corollary_2_2_4 u).1 h,u.sqrt⟩
abbrev LimitSquareRoot := @proposition_2_2_6

theorem proposition_2_2_7 (u : Lim x a) : Lim (fun i => |x i|) |a| := u.abs
abbrev LimitAbsoluteValue := @proposition_2_2_7

theorem p066_l19 : Lim (fun i => |√(1+reciprocal i) - 100/idx i^2|) 1 := by
  have t := ((example_2_1_4.const_add 1).sqrt.sub ((example_2_1_4.pow 2).const_mul 100)).abs
  norm_num at t
  exact t.congr' (Eventually.of_forall fun i => by unfold reciprocal; ring_nf)
abbrev CompositeAbsoluteLimit := p066_l19

theorem p066_l63 :
    let r := fun i => idx i^2/(idx i+1)
    Lim (fun i => r i - idx i) (-1) ∧ ¬conv r ∧ ¬conv idx := by
  intro r
  have t : Lim (fun i => r i - idx i) (-1) := by
    refine exercise_2_1_5.neg.congr' (Eventually.of_forall fun i => ?_)
    have := idxPos i; unfold r; field_simp; ring
  refine ⟨t,?_,exercise_2_1_2⟩
  rintro ⟨a,h⟩
  exact exercise_2_1_2 ⟨_,(h.sub t).congr' (Eventually.of_forall fun i => by ring)⟩
abbrev DivergentOperandsCancel := p066_l63

theorem p067_l70 : Lim x a ↔ Lim (fun i => |x i-a|) 0 := by
  simp only [definition_2_1_2,sub_zero,abs_abs]
abbrev AbsoluteErrorCriterion := @p067_l70
theorem proposition_2_2_10 (v : Lim y 0) (h : ∀ i, |x i-a| ≤ y i) : Lim x a :=
  p067_l70.mpr (lemma_2_2_1 tendsto_const_nhds v (fun i => abs_nonneg _) h)
abbrev NullMajorant := @proposition_2_2_10

theorem unboundedTop (u : Tendsto x atTop atTop) : ¬bounded x := by
  rintro ⟨B,h⟩
  obtain ⟨n,hn⟩ := (u.eventually (eventually_gt_atTop B)).exists
  exact (not_lt_of_ge ((le_abs_self _).trans (h n))) hn

theorem proposition_2_2_11 (p : 0 < r) :
    (r < 1 → Lim (fun i => r^(i+1)) 0) ∧ (1 < r → ¬bounded (fun i => r^(i+1))) :=
  ⟨fun h => (tendsto_pow_atTop_nhds_zero_of_lt_one p.le h).comp (tendsto_add_atTop_nat 1),
   fun h => unboundedTop ((tendsto_pow_atTop_atTop_of_one_lt h).comp (tendsto_add_atTop_nat 1))⟩
abbrev GeometricGrowthDichotomy := @proposition_2_2_11

def ratio (x : Sequence) : Sequence := fun i => |x (i+1)| / |x i|
theorem p068_l55 (h : 0 < r) (i : ℕ) : ratio (fun n => r^(n+1)) i = r := by
  rw [ratio,abs_of_pos (pow_pos h _),abs_of_pos (pow_pos h _),pow_succ' r (i+1)]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ h.ne')
abbrev PositivePowerQuotient := @p068_l55

theorem p069_l21 (t : Lim (ratio x) a) : 0 ≤ a :=
  (corollary_2_2_4 t).1 fun _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
abbrev RatioLimitNonnegative := @p069_l21

theorem ratioBlock (nz : ∀ i, x i ≠ 0) (m k : ℕ) :
    |x (m+k)| = |x m| * ∏ i ∈ Finset.range k, ratio x (m+i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ,← mul_assoc,← ih,ratio,← Nat.add_assoc,
      mul_div_cancel₀ _ (abs_ne_zero.mpr (nz _))]

theorem p069_l55 (nz : ∀ i, x i ≠ 0) (m : ℕ) (h : ∀ i ≥ m, ratio x i < r)
    (k : ℕ) (p : 0 < k) :
    |x (m+k)| = |x m| * ∏ i ∈ Finset.range k, ratio x (m+i) ∧
    |x (m+k)| < |x m| * r^k := by
  refine ⟨ratioBlock nz m k,?_⟩
  have hr : 0 < r := lt_of_le_of_lt (div_nonneg (abs_nonneg _) (abs_nonneg _)) (h m le_rfl)
  have step (i : ℕ) : |x (m+i+1)| < r * |x (m+i)| :=
    (div_lt_iff₀ (abs_pos.mpr (nz _))).mp (h _ (Nat.le_add_right m i))
  induction k,p using Nat.le_induction with
  | base => simpa [mul_comm] using step 0
  | succ k _ ih =>
    rw [← Nat.add_assoc,pow_succ,← mul_assoc,mul_comm _ r]
    exact (step k).trans (mul_lt_mul_of_pos_left ih hr)
abbrev GeometricUpperComparison := @p069_l55

theorem p070_l03 (nz : ∀ i, x i ≠ 0) (m : ℕ) (hr : 1 < r)
    (h : ∀ i ≥ m, r < ratio x i) (k : ℕ) (p : 0 < k) :
    |x m| * r^k < |x (m+k)| := by
  have step (i : ℕ) : r * |x (m+i)| < |x (m+i+1)| :=
    (lt_div_iff₀ (abs_pos.mpr (nz _))).mp (h _ (Nat.le_add_right m i))
  induction k,p using Nat.le_induction with
  | base => simpa [mul_comm] using step 0
  | succ k _ ih =>
    rw [← Nat.add_assoc,pow_succ,← mul_assoc,mul_comm _ r]
    exact (mul_lt_mul_of_pos_left ih (zero_lt_one.trans hr)).trans (step k)
abbrev GeometricLowerComparison := @p070_l03

theorem ratioSummable (nz : ∀ᶠ i in atTop, x i ≠ 0) (h : r < 1)
    (b : ∀ᶠ i in atTop, ratio x i ≤ r) : Summable x := by
  apply summable_of_ratio_norm_eventually_le h
  filter_upwards [nz,b] with i hi hb
  simpa only [Real.norm_eq_abs] using (div_le_iff₀ (abs_pos.mpr hi)).mp hb

theorem exercise_2_2_13_a (nz : ∀ i, x i ≠ 0) (h : r < 1)
    (b : ∀ᶠ i in atTop, ratio x i ≤ r) : Lim x 0 :=
  (ratioSummable (Eventually.of_forall nz) h b).tendsto_atTop_zero
abbrev EventualRatioDecay := @exercise_2_2_13_a

theorem exercise_2_2_13_b (nz : ∀ i, x i ≠ 0) (h : 1 < r)
    (b : ∀ᶠ i in atTop, r ≤ ratio x i) : ¬bounded x := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp b
  have t (i : ℕ) : r^i * |x M| ≤ |x (M+i)| := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc,← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans
        ((le_div_iff₀ (abs_pos.mpr (nz _))).mp (hM _ (Nat.le_add_right M i)))
  rintro ⟨B,hB⟩
  obtain ⟨i,hi⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h).eventually
    (eventually_gt_atTop (B / |x M|))).exists
  exact (not_lt_of_ge ((t i).trans (hB _))) ((div_lt_iff₀ (abs_pos.mpr (nz M))).mp hi)
abbrev EventualRatioGrowth := @exercise_2_2_13_b

theorem lemma_2_2_12 (nz : ∀ i, x i ≠ 0) (t : Lim (ratio x) a) :
    (a < 1 → Lim x 0) ∧ (1 < a → ¬bounded x ∧ ¬conv x) := by
  constructor
  · intro h; obtain ⟨r,u,v⟩ := exists_between h
    exact exercise_2_2_13_a nz v (t.eventually_le_const u)
  · intro h; obtain ⟨r,u,v⟩ := exists_between h
    have d := exercise_2_2_13_b nz u (t.eventually_const_le v)
    exact ⟨d,mt proposition_2_1_7 d⟩
abbrev SequenceRatioTest := @lemma_2_2_12

theorem p069_l08 : Lim (ratio reciprocal) 1 ∧ Lim (ratio (fun _ => 1)) 1 ∧
    Lim (ratio swing) 1 ∧ Lim (ratio idx) 1 := by
  have s (i : ℕ) : idx (i+1) = idx i+1 := by simp [idx]
  refine ⟨exercise_2_1_5.congr' (Eventually.of_forall fun i => ?_),
    example_2_1_3.congr' (Eventually.of_forall fun i => by simp [ratio]),
    example_2_1_3.congr' (Eventually.of_forall fun i => by simp [ratio,swingAbs]),
    exercise_2_1_10.2.2.congr' (Eventually.of_forall fun i => ?_)⟩
  · rw [ratio,reciprocal,reciprocal,s,abs_of_pos (by have := idxPos i; positivity),
      abs_of_pos (one_div_pos.mpr (idxPos i))]
    simp [div_eq_mul_inv,mul_comm]
  · rw [ratio,abs_of_pos (idxPos _),abs_of_pos (idxPos _),s]
abbrev UnitRatioExamples := p069_l08

theorem p069_l26_counterexample :
    ∃ u : Sequence, (∀ i, u i ≠ 0) ∧ Lim (ratio u) (1/2) ∧ ∀ i, ratio u i < 1/2 := by
  let u : Sequence := fun i => ((1:ℝ)/2)^i / idx i
  have pos (i) : 0 < u i := div_pos (by positivity) (idxPos i)
  have e (i) : ratio u i = (idx i / (idx i+1))/2 := by
    rw [ratio,abs_of_pos (pos _),abs_of_pos (pos _)]
    unfold u idx
    rw [pow_succ]
    push_cast
    field_simp
    <;> ring
  refine ⟨u,fun i => (pos i).ne',?_,fun i => ?_⟩
  · exact (exercise_2_1_5.div_const 2).congr' (Eventually.of_forall fun i => (e i).symm)
  · rw [e]
    exact div_lt_div_of_pos_right
      ((div_lt_one (add_pos (idxPos i) zero_lt_one)).mpr (lt_add_one _)) (by norm_num)
abbrev RatiosCanApproachFromBelow := p069_l26_counterexample

theorem p069_l26_corrected (t : Lim (ratio x) a) (u : a < r) :
    ∀ᶠ i in atTop, ratio x i < r := t.eventually (gt_mem_nhds u)
abbrev StrictRatioCeiling := @p069_l26_corrected

abbrev fac (i : ℕ) : ℝ := Nat.factorial (i+1)
abbrev facTerm (c : ℝ) (i : ℕ) : ℝ := c^(i+1) / fac i
theorem facRatio (p : 0 < a) (i : ℕ) : ratio (facTerm a) i = a * reciprocal (i+1) := by
  have hf : 0 < fac i := by unfold fac; positivity
  have e : fac (i+1) = idx (i+1)*fac i := by
    simp only [fac,idx,Nat.factorial_succ (i+1),Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have := idxPos (i+1)
  unfold ratio facTerm reciprocal
  rw [e,abs_of_pos (by positivity),abs_of_pos (by positivity),pow_succ a (i+1)]
  field_simp

theorem example_2_2_13 : Lim (ratio (facTerm 2)) 0 ∧ Lim (facTerm 2) 0 := by
  have t : Lim (ratio (facTerm 2)) 0 := by
    simpa only [Function.comp_def,funext (facRatio (a := 2) (by norm_num)),mul_zero] using
      (example_2_1_4.comp (tendsto_add_atTop_nat 1)).const_mul 2
  exact ⟨t,(lemma_2_2_12 (fun i => by unfold facTerm fac; positivity) t).1 zero_lt_one⟩
abbrev FactorialRatioExample := example_2_2_13

theorem example_2_2_14 : Lim (fun i => idx i ^ reciprocal i) 1 :=
  tendsto_rpow_div.comp idxTop
abbrev SelfRootLimit := example_2_2_14
theorem p070_l42 (ε : ℝ) (h : 0 < ε) :
    Lim (fun i => idx i / (1+ε)^(i+1)) 0 ∧ ∀ᶠ i in atTop, idx i < (1+ε)^(i+1) := by
  have t : Lim (fun i => idx i / (1+ε)^(i+1)) 0 := by
    simpa [idx,Function.comp_def] using (tendsto_pow_const_div_const_pow_of_one_lt 1
      (show 1 < 1+ε by linarith)).comp (tendsto_add_atTop_nat 1)
  refine ⟨t,?_⟩
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with i hi
  exact (div_lt_one (by positivity)).mp hi
abbrev ExponentialBeatsLinear := p070_l42

abbrev exercise_2_2_1 := @corollary_2_2_4
abbrev CompareWithConstants := @exercise_2_2_1
theorem exercise_2_2_2 (u : Lim x a) (v : Lim y b) : Lim (fun i => x i-y i) (a-b) :=
  (proposition_2_2_5 u v).2.1
abbrev DifferenceLimit := @exercise_2_2_2

theorem exercise_2_2_5 : Lim (fun i => (idx i - Real.cos (idx i))/idx i) 1 := by
  have l : Lim (fun i => 1 - reciprocal i) 1 := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub example_2_1_4
  have u : Lim (fun i => 1 + reciprocal i) 1 := by simpa using example_2_1_4.const_add 1
  apply lemma_2_2_1 l u <;> intro i <;> have := idxPos i <;> unfold reciprocal <;>
    field_simp <;> linarith [Real.cos_le_one (idx i),Real.neg_one_le_cos (idx i)]
abbrev CosineSqueeze := exercise_2_2_5

theorem exercise_2_2_6 :
    let u := fun i => 1/idx i^2
    Lim u 0 ∧ Lim reciprocal 0 ∧ Lim (fun i => u i/reciprocal i) 0 ∧
    ¬conv (fun i => reciprocal i/u i) := by
  intro u
  have e : (fun i => reciprocal i/u i) = idx := by
    ext i; have := idxPos i; unfold u reciprocal; field_simp
  rw [e]
  exact ⟨by simpa [u,reciprocal,div_pow] using example_2_1_4.pow 2,
    example_2_1_4,example_2_1_4.congr' (Eventually.of_forall fun i => by
      have := idxPos i; unfold u reciprocal; field_simp),exercise_2_1_2⟩
abbrev BothDenominatorsVanish := exercise_2_2_6

theorem exercise_2_2_7 : ∃ x : Sequence, conv (fun i => x i^2) ∧ ¬conv x := by
  refine ⟨swing,⟨1,example_2_1_3.congr' (Eventually.of_forall fun i => ?_)⟩,example_2_1_5⟩
  dsimp only; rw [← sq_abs,swingAbs,one_pow]
abbrev SquaresMaskSigns := exercise_2_2_7

theorem exercise_2_2_8 : Lim (fun i => idx i ^ 2 / 2^(i+1)) 0 := by
  simpa [Function.comp_def,idx] using (tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
abbrev ExponentialBeatsSquare := exercise_2_2_8

theorem exercise_2_2_9 (n : ∀ i, x i ≠ a) (t : Lim (ratio (fun i => x i-a)) b)
    (h : b < 1) : Lim x a :=
  p067_l70.mpr (exercise_2_1_7_a.mp ((lemma_2_2_12 (fun i => sub_ne_zero.mpr (n i)) t).1 h))
abbrev RatioOfErrors := @exercise_2_2_9

theorem exercise_2_2_10 (t : Lim x a) (h : ∀ i, 0 ≤ x i) {k : ℕ} (p : 0 < k) :
    0 ≤ a ∧ Lim (fun i => x i ^ (1/(k:ℝ))) (a ^ (1/(k:ℝ))) :=
  ⟨(corollary_2_2_4 t).1 h,t.rpow_const (.inr (by positivity))⟩
abbrev PositiveDegreeRootLimit := @exercise_2_2_10

theorem p071_l53 (u : 0 ≤ a) (v : 0 ≤ b) (h : a ≠ b) {k : ℕ} (p : k ≠ 0) :
    let s := a ^ ((k : ℝ)⁻¹)
    let t := b ^ ((k : ℝ)⁻¹)
    let q := ∑ i ∈ Finset.range k, s^i*t^(k-1-i)
    q ≠ 0 ∧ (s-t)/(a-b) = 1/q := by
  intro s t q
  have e : q*(s-t) = a-b := (geom_sum₂_mul s t k).trans (by
    rw [show s^k = a from Real.rpow_inv_natCast_pow u p,
        show t^k = b from Real.rpow_inv_natCast_pow v p])
  have ne : q ≠ 0 := fun z => sub_ne_zero.mpr h (by rw [← e,z,zero_mul])
  exact ⟨ne,(div_eq_div_iff (sub_ne_zero.mpr h) ne).mpr (by rw [mul_comm,e,one_mul])⟩
abbrev RootDifferenceFactor := @p071_l53

theorem exercise_2_2_12_a (h : bounded x) (t : Lim y 0) : Lim (fun i => x i*y i) 0 := by
  obtain ⟨B,hB⟩ := h
  apply proposition_2_2_10 (y := fun i => B*|y i|) (by simpa using t.abs.const_mul B)
  intro i; rw [sub_zero,abs_mul]; exact mul_le_mul_of_nonneg_right (hB i) (abs_nonneg _)
abbrev BoundedTimesNull := @exercise_2_2_12_a

theorem exercise_2_2_12_b : ∃ x y : Sequence, ¬bounded x ∧ Lim y 0 ∧ ¬conv (fun i => x i*y i) := by
  have e : (fun i => idx i ^ 2 * reciprocal i) = idx := by
    ext i; have := idxPos i; unfold reciprocal; field_simp
  exact ⟨fun i => idx i^2,reciprocal,unboundedTop (by
    apply tendsto_atTop_mono _ idxTop
    intro i; have : 1 ≤ idx i := by unfold idx; simp
    nlinarith),example_2_1_4,by rw [e]; exact exercise_2_1_2⟩
abbrev UnboundedTimesNull := exercise_2_2_12_b

theorem exercise_2_2_12_c :
    ∃ x y : Sequence, bounded x ∧ Lim y 1 ∧ ¬conv (fun i => x i*y i) :=
  ⟨swing,_,p054_l24.1,example_2_1_3,by simpa using example_2_1_5⟩
abbrev NonzeroMultiplierFails := exercise_2_2_12_c

theorem exercise_2_2_15 : Lim (fun i => (idx i^2+1) ^ reciprocal i) 1 := by
  have h : Lim (fun i => idx i ^ reciprocal i) 1 := example_2_2_14
  have g : Lim (fun i => (2:ℝ) ^ reciprocal i) 1 := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).rpow example_2_1_4 (.inl (by norm_num))
  have u : Lim (fun i => 2 ^ reciprocal i * (idx i ^ reciprocal i)^2) 1 := by
    simpa using g.mul (h.pow 2)
  apply lemma_2_2_1 example_2_1_3 u
  · intro i; exact Real.one_le_rpow (by nlinarith [sq_nonneg (idx i)]) (one_div_pos.mpr (idxPos i)).le
  · intro i
    have k : 1 ≤ idx i := by unfold idx; simp
    rw [← Real.rpow_mul_natCast (idxPos i).le, mul_comm (reciprocal i),
      Real.rpow_natCast_mul (idxPos i).le,← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (one_div_pos.mpr (idxPos i)).le
abbrev QuadraticRootLimit := exercise_2_2_15

theorem p072_l12 (c : ℝ) : Lim (facTerm c) 0 :=
  (FloorSemiring.tendsto_pow_div_factorial_atTop c).comp (tendsto_add_atTop_nat 1)
abbrev FactorialDominatesFixedBase := p072_l12

theorem exercise_2_2_16 : ¬bounded (fun i => fac i ^ reciprocal i) := by
  rintro ⟨B,hB⟩
  let C := |B| + 1
  have p : 0 < C := by unfold C; positivity
  obtain ⟨i,hi⟩ := ((p072_l12 C).eventually (gt_mem_nhds zero_lt_one)).exists
  have f : 0 < fac i := by unfold fac; positivity
  have g := Real.rpow_lt_rpow (pow_nonneg p.le (i+1)) ((div_lt_one f).mp hi)
    (one_div_pos.mpr (idxPos i))
  have e : reciprocal i = ((↑(i+1 : ℕ) : ℝ)⁻¹) := by simp [reciprocal,idx,one_div]
  change (C^(i+1)) ^ reciprocal i < fac i ^ reciprocal i at g
  rw [e,Real.pow_rpow_inv_natCast p.le (Nat.succ_ne_zero i),← e] at g
  have := (le_abs_self _).trans (hB i)
  unfold C at g; linarith [le_abs_self B]
abbrev FactorialRootsUnbounded := exercise_2_2_16

end Lebl.BasicAnalysis1.Chapter02

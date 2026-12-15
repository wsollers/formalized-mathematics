import Bridger.RealAnalysisConstructive.Chapter03.Sequences
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Real
open scoped Topology
variable {a b : SeqR} {x y : ℝ} {N M : ℝ → ℕ}

def Gap (a b : SeqR) (N M : ℝ → ℕ) :=
  ∃ e d : ℚ, 0 < e ∧ 0 < d ∧ ∀ i ≥ N e, ∀ j ≥ M d, a i + e + d < b j
def Cross (a b : SeqR) (N M : ℝ → ℕ) :=
  ∀ e d : ℚ, 0 < e → 0 < d → ∀ i ≥ N e, ∀ j ≥ M d, a i - b j ≤ (e:ℝ) + d
def Weak (a b : SeqR) :=
  ∀ e : ℚ, 0 < e → ∃ K, ∀ i ≥ K, ∀ j ≥ K, a i ≤ b j + e

theorem proposition_3_1_16 (h : Mod a x N) (k : Mod b y M) : Gap a b N M ↔ x < y := by
  constructor
  · rintro ⟨e,d,p,q,t⟩
    linarith [(abs_le.mp (h e (by exact_mod_cast p) _ le_rfl)).1,
      (abs_le.mp (k d (by exact_mod_cast q) _ le_rfl)).2,t _ le_rfl _ le_rfl]
  · intro t
    obtain ⟨e,p,q⟩ := exists_rat_btwn (show 0 < (y-x)/4 by linarith)
    have r : 0 < e := by exact_mod_cast p
    exact ⟨e,e,r,r,fun i l j m => by
      linarith [(abs_le.mp (h e p i l)).2,(abs_le.mp (k e p j m)).1]⟩

theorem p122_l04 (h : Mod a x N) (k : Mod b y M) :
    (∃ e d : ℚ, 0 < e ∧ 0 < d ∧ ∀ i ≥ N e, ∀ j ≥ M d, a j + e + d < b j) → x < y := by
  rintro ⟨e,d,p,q,t⟩
  let j := max (N e) (M d)
  linarith [(abs_le.mp (h e (by exact_mod_cast p) j (le_max_left _ _))).1,
    (abs_le.mp (k d (by exact_mod_cast q) j (le_max_right _ _))).2,
    t _ le_rfl j (le_max_right _ _)]

theorem proposition_3_1_16_counterexample :
    ∃ a b : SeqR, ∃ N M, PairMod a N ∧ PairMod b M ∧ Mod a 0 N ∧ Mod b 1 M ∧
      ¬ ∃ e d : ℚ, 0 < e ∧ 0 < d ∧ ∀ i ≥ N e, ∀ j ≥ M d, a j + e + d < b j := by
  refine ⟨fun n => if n = 1 then 2 else 0,fun _ => 1,fun _ => 2,fun _ => 1,?_,?_,?_,?_,?_⟩
  · intro e p; refine ⟨by norm_num,fun i l j m => ?_⟩
    change 2 ≤ i at l
    change 2 ≤ j at m
    simp [show i ≠ 1 by omega,show j ≠ 1 by omega,p.le]
  · intro e p; simp [p.le]
  · intro e p i l; change 2 ≤ i at l; simp [show i ≠ 1 by omega,p.le]
  · intro e p i l; simp [p.le]
  · rintro ⟨e,d,p,q,t⟩
    have v := t 2 le_rfl 1 le_rfl
    simp only [if_true] at v
    linarith [show (0:ℝ) < e by exact_mod_cast p,show (0:ℝ) < d by exact_mod_cast q]

theorem proposition_3_1_17 (h : Mod a x N) (k : Mod b y M) :
    (Cross a b N M ↔ x ≤ y) ∧ (Weak a b ↔ x ≤ y) ∧
    ((∀ e : ℚ, 0 < e → ∃ K, ∀ i ≥ K, a i ≤ b i + e) ↔ x ≤ y) := by
  have first : Cross a b N M ↔ x ≤ y := by
    constructor
    · intro u; by_contra! t
      obtain ⟨e,d,p,q,w⟩ := (proposition_3_1_16 k h).mpr t
      linarith [w _ le_rfl _ le_rfl,u d e q p _ le_rfl _ le_rfl]
    · intro t e d p q i l j m
      linarith [(abs_le.mp (h e (by exact_mod_cast p) i l)).2,
        (abs_le.mp (k d (by exact_mod_cast q) j m)).1]
  have weak : x ≤ y → Weak a b := by
    intro t e p
    have v : (0:ℝ) < e := by exact_mod_cast p
    refine ⟨max (N (e/2)) (M (e/2)),fun i l j m => ?_⟩
    linarith [(abs_le.mp (h _ (half_pos v) i (le_of_max_le_left l))).2,
      (abs_le.mp (k _ (half_pos v) j (le_of_max_le_right m))).1]
  have diag : ∀ (_ : Weak a b) (e : ℚ), 0 < e → ∃ K, ∀ i ≥ K, a i ≤ b i + e := by
    intro u e p; obtain ⟨K,v⟩ := u e p; exact ⟨K,fun i l => v i l i l⟩
  have back : (∀ e : ℚ, 0 < e → ∃ K, ∀ i ≥ K, a i ≤ b i + e) → x ≤ y := by
    intro u; by_contra! t
    obtain ⟨e,p,q⟩ := exists_rat_btwn (show 0 < x-y by linarith)
    have z := proposition_3_1_10 (mod_iff.mp ⟨N,h⟩)
      ((mod_iff.mp ⟨M,k⟩).add_const (e:ℝ)) (eventually_atTop.mpr (u e (by exact_mod_cast p)))
    linarith
  exact ⟨first,⟨back ∘ diag,weak⟩,back,diag ∘ weak⟩

theorem exercise_3_1_1_a : Lim (fun n => 1/(n:ℝ)) 0 := tendsto_one_div_atTop_nhds_zero_nat
theorem exercise_3_1_1_b : Lim (fun n => ((n:ℝ)+1)/n) 1 := by
  have h : Lim (fun n => 1 + 1/(n:ℝ)) 1 := by simpa using exercise_3_1_1_a.const_add 1
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n p
  rw [add_div,div_self (by positivity : (n:ℝ) ≠ 0)]
theorem exercise_3_1_1_c : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
theorem exercise_3_1_1_d : ¬ ∃ z, Lim (fun n => sin (n*π/10)) z := by
  apply incompatible (show (1:ℝ) ≠ -1 by norm_num)
  · intro n
    refine ⟨20*n+5,by omega,?_⟩
    push_cast
    rw [show (20*(n:ℝ)+5)*π/10 = π/2+n*(2*π) by ring,sin_add_nat_mul_two_pi,sin_pi_div_two]
  · intro n
    refine ⟨20*n+15,by omega,?_⟩
    push_cast
    rw [show (20*(n:ℝ)+15)*π/10 = π/2+π+n*(2*π) by ring,
      sin_add_nat_mul_two_pi,sin_add_pi,sin_pi_div_two]

theorem exercise_3_1_2 (P Q : Polynomial ℝ) (h : P.degree < Q.degree) :
    Lim (fun n => P.eval (n : ℝ) / Q.eval (n : ℝ)) 0 ∧
    (P ≠ 0 → Tendsto (fun n : ℕ => |Q.eval (n : ℝ) / P.eval (n : ℝ)|) atTop atTop) ∧
    (0 < Q.leadingCoeff/P.leadingCoeff →
      Tendsto (fun n : ℕ => Q.eval (n : ℝ) / P.eval (n : ℝ)) atTop atTop) ∧
    (Q.leadingCoeff/P.leadingCoeff < 0 →
      Tendsto (fun n : ℕ => Q.eval (n : ℝ) / P.eval (n : ℝ)) atTop atBot) :=
  ⟨(P.div_tendsto_atTop_zero_of_degree_lt Q h).comp tendsto_natCast_atTop_atTop,
    fun t => (Q.abs_div_tendsto_atTop_atTop_of_degree_gt P h t).comp tendsto_natCast_atTop_atTop,
    fun t => (Q.div_tendsto_atTop_of_degree_gt' P h t).comp tendsto_natCast_atTop_atTop,
    fun t => (Q.div_tendsto_atBot_of_degree_gt' P h t).comp tendsto_natCast_atTop_atTop⟩

theorem exercise_3_1_3 (p : 0 < x) : Lim (fun n => x ^ (n⁻¹ : ℝ)) 1 := by
  simpa [one_div] using (tendsto_const_nhds (x := x)).rpow exercise_3_1_1_a (.inl p.ne')

theorem exercise_3_1_3_hint (p : 1 < x) {n : ℕ} (q : 0 < n) :
    1 < x ^ (n⁻¹ : ℝ) ∧ 1+n*(x ^ (n⁻¹ : ℝ)-1) ≤ x ∧ 1/(1/x) = x := by
  have t := Real.one_lt_rpow p (by positivity : (0:ℝ) < (n:ℝ)⁻¹)
  refine ⟨t,?_,by simp⟩
  have u := one_add_mul_le_pow (show (-2:ℝ) ≤ x ^ (n⁻¹ : ℝ)-1 by linarith) n
  rwa [show 1+(x ^ (n⁻¹ : ℝ)-1) = x ^ (n⁻¹ : ℝ) by ring,
    Real.rpow_inv_natCast_pow (by linarith) q.ne'] at u

theorem exercise_3_1_4 : Lim (fun n => a (n+1000)) x ↔ Lim a x := tendsto_add_atTop_iff_nat _
abbrev exercise_3_1_5 (a : SeqR) (r : ℕ → ℕ) := a ∘ r
theorem p123_l07 (k : ℕ) :
    (2*(k+1)-1 = 2*k+1) ∧ k+1+5 = k+6 := by omega

theorem exercise_3_1_5_a_counterexample :
    ∃ s : SeqR, ∃ r : ℕ → ℕ, Monotone r ∧ Lim s 0 ∧ Lim (s ∘ r) 1 ∧ ¬ Lim (s ∘ r) 0 := by
  refine ⟨fun n => 1/((n:ℝ)+1),fun _ => 0,monotone_const,
    tendsto_one_div_add_atTop_nhds_zero_nat,?_,?_⟩
  · simpa [Function.comp_def] using (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (1:ℝ)))
  · intro t
    have h : Lim (fun _ => 1) 0 := by simpa [Function.comp_def] using t
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

theorem exercise_3_1_5_a_corrected {r : ℕ → ℕ} (t : Tendsto r atTop atTop) :
    (Lim a x → Lim (a ∘ r) x) ∧ ((∃ y, Lim a y) → Lim (a ∘ r) x → Lim a x) := by
  refine ⟨fun k => k.comp t,?_⟩
  rintro ⟨y,h⟩ k
  rwa [← tendsto_nhds_unique (h.comp t) k]

theorem exercise_3_1_5_b : StrictMono (fun n : ℕ => 2*n) ∧
    Lim (fun n => (-1:ℝ)^(2*n)) 1 ∧ ¬ ∃ z, Lim (fun n => (-1:ℝ)^n) z :=
  ⟨fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide),by simp [pow_mul,Lim],example_3_1_6⟩

theorem exercise_3_1_5_c (h : Lim a x) (t : {i | a i ≠ b i}.Finite) : Lim b x := by
  obtain ⟨K,k⟩ := t.bddAbove
  exact h.congr' ((eventually_gt_atTop K).mono fun i l => Classical.byContradiction fun r => l.not_ge (k r))

theorem exercise_3_1_5_d (h : Lim a x) (p : 0 < x) :
    ∃ K, (∀ n ≥ K, 0 < a n) ∧ Lim (fun n => a (n+K)) x := by
  obtain ⟨K,k⟩ := eventually_atTop.mp (h.eventually (lt_mem_nhds p))
  exact ⟨K,k,(tendsto_add_atTop_iff_nat K).mpr h⟩

theorem exercise_3_1_6 (h : Lim a 0) (k : ℕ) :
    Lim (fun n => a n ^ k) (if k = 0 then 1 else 0) := by
  by_cases t : k = 0
  · simp [t,Lim]
  · simpa [t,zero_pow t] using h.pow k

theorem p123_l25 (h : Lim a 0) : Lim (fun n => a n ^ n) 0 := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  filter_upwards [h.norm.eventually_le_const (by norm_num : ‖(0:ℝ)‖ < 1/2)] with n t
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) t _

abbrev exercise_3_1_7 := @proposition_3_1_9
theorem p123_l33_counterexample :
    (∀ i, (fun _ : ℕ => (0:ℝ)) i ∈ Set.Icc (-1) 1) ∧ Lim (fun _ => 0) 0 ∧
      (0:ℝ) ∉ Set.Icc 2 3 := by norm_num [Lim]
theorem exercise_3_1_8_a {s t : ℝ} (h : Lim a x) (k : ∀ i, a i ∈ Set.Icc s t) :
    x ∈ Set.Icc s t := isClosed_Icc.mem_of_tendsto h (Eventually.of_forall k)
theorem exercise_3_1_8_b (h : Lim a x) (k : Lim b y) (u : ∀ i, a i ≤ b i) :
    x ≤ y := proposition_3_1_10 h k (Eventually.of_forall u)
abbrev exercise_3_1_8_c := @proposition_3_1_9
theorem exercise_3_1_8_c_div (h : Lim a x) (k : Lim b y) (p : y ≠ 0) :
    ∃ K, (∀ n : ℕ, b (n+K) ≠ 0) ∧ Lim (fun n => a (n+K)/b (n+K)) (x/y) := by
  obtain ⟨K,u⟩ := eventually_atTop.mp (k.eventually_ne p)
  exact ⟨K,fun n => u _ (Nat.le_add_left _ _),
    (tendsto_add_atTop_iff_nat (f := fun i => a i/b i) K).mpr (h.div k p)⟩
theorem p121_l51 : Lim (fun n => -1/(n:ℝ)) 0 ∧ Lim (fun n => 1/(n:ℝ)) 0 ∧
    ∀ n : ℕ, 0 < n → -1/(n:ℝ) < 1/n :=
  ⟨by simpa [neg_div] using exercise_3_1_1_a.neg,exercise_3_1_1_a,
    fun n p => div_lt_div_of_pos_right (by norm_num) (by positivity)⟩
theorem p123_l45 : ∃ a b : SeqR, (∀ i, a i < b i) ∧ Lim a 0 ∧ Lim b 0 :=
  ⟨fun _ => 0,fun n => 1/((n:ℝ)+1),fun n => by positivity,
    tendsto_const_nhds,tendsto_one_div_add_atTop_nhds_zero_nat⟩
theorem exercise_3_1_9 (h : Lim a x) (p : ∀ i, 0 < a i) :
    0 ≤ x ∧ Lim (fun i => √(a i)) (√x) ∧
    ∀ t : ℝ, 0 < t → Lim (fun i => a i ^ t) (x ^ t) :=
  ⟨ge_of_tendsto h (Eventually.of_forall fun i => (p i).le),h.sqrt,
    fun t q => h.rpow_const (.inr q.le)⟩

abbrev OrderNotReflected := @p121_l51
abbrev StrictTailCriterion := @proposition_3_1_16
abbrev DiagonalSuffices := @p122_l04
abbrev EarlyOutlier := @proposition_3_1_16_counterexample
abbrev WeakTailCriteria := @proposition_3_1_17
abbrev ReciprocalLimit := @exercise_3_1_1_a
abbrev SuccessorRatio := @exercise_3_1_1_b
abbrev TwiceIndex := @exercise_3_1_1_c
abbrev SineOscillation := @exercise_3_1_1_d
abbrev PolynomialRatios := @exercise_3_1_2
abbrev ConstantRoots := @exercise_3_1_3
abbrev RootExcess := @exercise_3_1_3_hint
abbrev DropThousand := @exercise_3_1_4
abbrev ReindexSequence := @exercise_3_1_5
abbrev OddAndShifted := @p123_l07
abbrev ConstantIndex := @exercise_3_1_5_a_counterexample
abbrev CofinalSelection := @exercise_3_1_5_a_corrected
abbrev EvenSigns := @exercise_3_1_5_b
abbrev FiniteChanges := @exercise_3_1_5_c
abbrev PositiveShift := @exercise_3_1_5_d
abbrev FixedPowersAtZero := @exercise_3_1_6
abbrev RemainingAlgebra := @exercise_3_1_7
abbrev ClosedBounds := @exercise_3_1_8_a
abbrev PointwiseComparison := @exercise_3_1_8_b
abbrev ArithmeticLimits := @exercise_3_1_8_c
abbrev DefinedQuotients := @exercise_3_1_8_c_div
abbrev StrictOrderLoss := @p123_l45
abbrev ContinuousRoots := @exercise_3_1_9

abbrev NullDiagonalPower := @p123_l25
abbrev UnrelatedBounds := @p123_l33_counterexample

end
end Bridger.RealAnalysisConstructive.Chapter03

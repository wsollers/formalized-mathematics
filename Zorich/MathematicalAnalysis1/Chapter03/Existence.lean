import Zorich.MathematicalAnalysis1.Chapter03.Sequences
import Zorich.MathematicalAnalysis1.Chapter02.Positional
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set
variable {x : ℕ → ℝ}

-- 106:32-34 definition FundamentalSequence | Shift the cutoff once for strict inequalities.
theorem definition_3_1_7 : CauchySeq x ↔
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m > N, ∀ n > N, |x m-x n| < ε := by
  rw [Metric.cauchySeq_iff]
  simp only [Real.dist_eq]
  constructor
  · intro h ε p
    obtain ⟨N,t⟩ := h ε p
    exact ⟨N,fun m u n v => t m u.le n v.le⟩
  · intro h ε p
    obtain ⟨N,t⟩ := h ε p
    exact ⟨N+1,t⟩

-- 106:35-107:49 theorem CauchyCriterion | Real completeness and the converse in any metric space.
theorem theorem_3_1_4 : definition_3_1_3 x ↔ CauchySeq x :=
  ⟨fun ⟨_,h⟩ => h.cauchySeq, cauchySeq_tendsto_of_complete⟩

-- 107:10-19 claim CauchyWindow | (3.1) A one-third window and a global bound.
theorem formula_3_1 (h : CauchySeq x) {ε : ℝ} (he : 0 < ε) :
    definition_3_1_5 x ∧ ∃ N, ∀ k ≥ N, x k ∈ Set.Ioo (x N-ε/3) (x N+ε/3) := by
  obtain ⟨N,t⟩ := Metric.cauchySeq_iff'.mp h (ε/3) (by positivity)
  refine ⟨theorem_3_1_1_d (theorem_3_1_4.mpr h),N,fun k hk => ?_⟩
  have u := t k hk
  rw [Real.dist_eq,abs_lt] at u
  constructor <;> linarith

def tailSet (u : ℕ → ℝ) (n : ℕ) := u '' Set.Ici n
abbrev low (u : ℕ → ℝ) (n : ℕ) := sInf (tailSet u n)
abbrev high (u : ℕ → ℝ) (n : ℕ) := sSup (tailSet u n)

lemma tailBounds (h : definition_3_1_5 x) (n : ℕ) :
    BddBelow (tailSet x n) ∧ BddAbove (tailSet x n) := by
  obtain ⟨M,k⟩ := h
  exact ⟨⟨-M,by rintro _ ⟨i,_,rfl⟩; exact (abs_lt.mp (k i)).1.le⟩,
    ⟨M,by rintro _ ⟨i,_,rfl⟩; exact (abs_lt.mp (k i)).2.le⟩⟩

lemma tailMem (h : definition_3_1_5 x) {n k : ℕ} (hk : n ≤ k) :
    x k ∈ Set.Icc (low x n) (high x n) :=
  ⟨csInf_le (tailBounds h n).1 ⟨k,hk,rfl⟩,le_csSup (tailBounds h n).2 ⟨k,hk,rfl⟩⟩

-- 107:20-27 claim TailNesting | The closed hulls of the tails are nested and contain the limit.
theorem p107_l20 (h : CauchySeq x) :
    Monotone (low x) ∧ Antitone (high x) ∧ ∃ A, ∀ n, A ∈ Set.Icc (low x n) (high x n) := by
  obtain ⟨A,t⟩ := theorem_3_1_4.mpr h
  have b := theorem_3_1_1_d (x := x) ⟨A,t⟩
  have k (n) : (tailSet x n).Nonempty := ⟨x n,n,self_mem_Ici,rfl⟩
  refine ⟨fun m n mn => le_csInf (k n) ?_, fun m n mn => csSup_le (k n) ?_,
    A,fun n => isClosed_Icc.mem_of_tendsto t ((eventually_ge_atTop n).mono fun _ => tailMem b)⟩
  · rintro _ ⟨i,hi,rfl⟩; exact (tailMem b (mn.trans hi)).1
  · rintro _ ⟨i,hi,rfl⟩; exact (tailMem b (mn.trans hi)).2

-- 107:28-32 counterexample TailIndexMismatch | A later tail may lose the earlier maximum.
theorem p107_l31_obstruction : high (fun i => if i = 0 then 1 else 0) 0 ≠
    high (fun i => if i = 0 then 1 else 0) 1 := by
  let f : ℕ → ℝ := fun i => if i = 0 then 1 else 0
  have b : definition_3_1_5 f := ⟨2,by intro i; unfold f; split <;> norm_num⟩
  have u : high f 1 ≤ 0 := by
    apply csSup_le (s := tailSet f 1) ⟨f 1,1,self_mem_Ici,rfl⟩
    rintro _ ⟨i,hi,rfl⟩
    simp [f,show i ≠ 0 from Nat.ne_of_gt hi]
  exact ne_of_gt (lt_of_le_of_lt u (lt_of_lt_of_le (by norm_num [f] : 0 < f 0)
    (tailMem b (le_refl 0)).2))

-- 107:28-34 correction TailError | (3.2) Use the same tail index for both endpoints.
theorem formula_3_2 (h : definition_3_1_5 x) {n k : ℕ} (hk : n ≤ k) {A : ℝ}
    (ha : A ∈ Set.Icc (low x n) (high x n)) : |A-x k| ≤ high x n-low x n := by
  have t := tailMem h hk
  exact abs_le.mpr ⟨by linarith [ha.1,t.2],by linarith [ha.2,t.1]⟩

-- 107:35-49 claim TailWidth | (3.3) Every sufficiently late width is at most two thirds of the tolerance.
theorem formula_3_3 (h : CauchySeq x) {ε : ℝ} (e : 0 < ε) :
    ∃ N, ∀ n > N, high x n-low x n ≤ 2*ε/3 ∧ 2*ε/3 < ε := by
  obtain ⟨_,N,t⟩ := formula_3_1 h e
  refine ⟨N,fun n hn => ?_⟩
  have p : (tailSet x n).Nonempty := ⟨x n,n,self_mem_Ici,rfl⟩
  have u : high x n ≤ x N+ε/3 := csSup_le p (by
    rintro _ ⟨k,hk,rfl⟩; exact (t k (hn.le.trans hk)).2.le)
  have l : x N-ε/3 ≤ low x n := le_csInf p (by
    rintro _ ⟨k,hk,rfl⟩; exact (t k (hn.le.trans hk)).1.le)
  constructor <;> linarith

-- 107:52-108:5 claim NegateCauchy | A single positive separation recurs beyond every cutoff.
theorem p107_l52 : ¬ CauchySeq x ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ N, ∃ m > N, ∃ n > N, ε ≤ |x m-x n| := by
  rw [definition_3_1_7]; push Not; rfl

-- 107:50-108:7 example SignSeparation | Consecutive opposite signs are distance two apart.
theorem example_3_1_8 : ¬ CauchySeq (fun n => (-1:ℝ)^(n+1)) := by
  refine p107_l52.mpr ⟨1,one_pos,fun N => ⟨N+1,by omega,N+2,by omega,?_⟩⟩
  rw [show N+2+1 = N+1+1+1 by omega,pow_succ _ (N+1+1),
    show (-1:ℝ)^(N+1+1)-(-1)^(N+1+1)*(-1) = 2*(-1)^(N+1+1) by ring]
  norm_num [abs_mul,abs_pow]

-- 108:8-41 example BinaryPrefixes | Prefixes converge even for nonregular binary expansions.
theorem example_3_1_9 (d : ℕ → Fin 2) :
    Tendsto (fun n => Chapter02.formula_2_7 d (n+1)) atTop (𝓝 (Real.ofDigits d)) ∧
    CauchySeq (fun n => Chapter02.formula_2_7 d (n+1)) := by
  have h : Tendsto (Chapter02.formula_2_7 d) atTop (𝓝 (Real.ofDigits d)) :=
    Real.summable_ofDigitsTerm.hasSum.tendsto_sum_nat
  exact ⟨h.comp (tendsto_add_atTop_nat 1),(h.comp (tendsto_add_atTop_nat 1)).cauchySeq⟩

def H (n : ℕ) := ∑ i ∈ Finset.range n, 1/rank i

-- 108:47-55 counterexample FirstHarmonicBlock | Doubling one gives exactly a half.
theorem p108_l47_obstruction : H 2-H 1 = 1/2 := by norm_num [H,Finset.sum_range_succ,rank]

-- 108:47-55 correction HarmonicBlock | The non-strict half bound holds starting at one.
theorem p108_l47_corrected {n : ℕ} (hn : 0 < n) : 1/2 ≤ H (2*n)-H n := by
  rw [two_mul,H,H,Finset.sum_range_add,add_sub_cancel_left]
  calc
    (1:ℝ)/2 = ∑ _i ∈ Finset.range n, 1/(2*(n:ℝ)) := by
      simp [nsmul_eq_mul]; field_simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => one_div_le_one_div_of_le (rank_pos _) (by
      unfold rank; exact_mod_cast (show n+i+1 ≤ 2*n by have := Finset.mem_range.mp hi; omega))

-- 108:42-55 example HarmonicDivergence | Use pairs of partial sums arbitrarily late.
theorem example_3_1_10 : ¬ definition_3_1_3 (fun n => H (n+1)) := by
  rw [theorem_3_1_4]
  refine p107_l52.mpr ⟨1/2,by norm_num,fun N => ⟨2*(N+2)-1,by omega,N+1,by omega,?_⟩⟩
  rw [show 2*(N+2)-1+1 = 2*(N+2) by omega]
  exact (p108_l47_corrected (by omega : 0 < N+2)).trans (le_abs_self _)

-- 108:57-60 definition FourMonotonicities | Consecutive tests for both strict and both weak directions.
theorem definition_3_1_8 :
    (StrictMono x ↔ ∀ n, x n < x (n+1)) ∧ (Monotone x ↔ ∀ n, x n ≤ x (n+1)) ∧
    (Antitone x ↔ ∀ n, x (n+1) ≤ x n) ∧ (StrictAnti x ↔ ∀ n, x (n+1) < x n) :=
  ⟨⟨fun h n => h (Nat.lt_succ_self n),strictMono_nat_of_lt_succ⟩,
    ⟨fun h n => h (Nat.le_succ n),monotone_nat_of_le_succ⟩,
    ⟨fun h n => h (Nat.le_succ n),antitone_nat_of_succ_le⟩,
    ⟨fun h n => h (Nat.lt_succ_self n),strictAnti_nat_of_succ_lt⟩⟩

-- 108:61-62 definition StrictUpperBound | The strict and weak boundedness tests are equivalent.
theorem definition_3_1_9 : BddAbove (Set.range x) ↔ ∃ M, ∀ n, x n < M := by
  constructor
  · rintro ⟨M,h⟩; exact ⟨M+1,fun n => (h (mem_range_self n)).trans_lt (lt_add_one _)⟩
  · rintro ⟨M,h⟩; exact ⟨M,by rintro _ ⟨n,rfl⟩; exact (h n).le⟩

-- 109:4-15 theorem Weierstrass | Convergence is equivalent to an upper bound; the limit is the supremum.
theorem theorem_3_1_5 (h : Monotone x) : (definition_3_1_3 x ↔ BddAbove (Set.range x)) ∧
    (BddAbove (Set.range x) → Tendsto x atTop (𝓝 (⨆ i, x i))) :=
  ⟨⟨fun ⟨_,t⟩ => t.bddAbove_range,fun b => ⟨_,tendsto_atTop_ciSup h b⟩⟩,tendsto_atTop_ciSup h⟩

-- 109:16-17 claim WeierstrassDual | Decreasing in the weak sense, with an infimum limit.
theorem p109_l16 (h : Antitone x) : (definition_3_1_3 x ↔ BddBelow (Set.range x)) ∧
    (BddBelow (Set.range x) → Tendsto x atTop (𝓝 (⨅ i, x i))) :=
  ⟨⟨fun ⟨_,t⟩ => t.bddBelow_range,fun b => ⟨_,tendsto_atTop_ciInf h b⟩⟩,tendsto_atTop_ciInf h⟩

-- 109:18-19 claim OneSidedBound | Monotonicity supplies the missing bound.
theorem p109_l18 : (Monotone x → (BddAbove (Set.range x) ↔ definition_3_1_5 x)) ∧
    (Antitone x → (BddBelow (Set.range x) ↔ definition_3_1_5 x)) := by
  refine ⟨fun h => ⟨fun b => theorem_3_1_1_d ((theorem_3_1_5 h).1.mpr b),?_⟩,
    fun h => ⟨fun b => theorem_3_1_1_d ((p109_l16 h).1.mpr b),?_⟩⟩
  · rintro ⟨M,k⟩; exact definition_3_1_9.mpr ⟨M,fun n => (abs_lt.mp (k n)).2⟩
  · rintro ⟨M,k⟩; exact ⟨-M,by rintro _ ⟨n,rfl⟩; exact (abs_lt.mp (k n)).1.le⟩

-- 109:37-40 claim FiniteChanges | Equality on a tail preserves the exact limit in both directions.
theorem p109_l37 {y : ℕ → ℝ} (h : x =ᶠ[atTop] y) (a : ℝ) :
    Tendsto x atTop (𝓝 a) ↔ Tendsto y atTop (𝓝 a) := tendsto_congr' h

lemma rankTop : Tendsto rank atTop atTop :=
  tendsto_atTop_mono (fun n => show (n:ℝ) ≤ rank n by unfold rank; linarith) tendsto_natCast_atTop_atTop

-- 109:21-62 example ExponentialDominance | Linear numerator against a larger-than-one geometric base.
theorem example_3_1_11 {q : ℝ} (h : 1 < q) :
    Tendsto (fun n => rank n/q^(n+1)) atTop (𝓝 0) := by
  simpa [Function.comp_def,rank] using
    (tendsto_pow_const_div_const_pow_of_one_lt 1 h).comp (tendsto_add_atTop_nat 1)

-- 109:63-72 corollary SelfRoot | The nth root of its own rank tends to one.
theorem corollary_3_1_1 : Tendsto (fun n => rank n ^ (1/rank n)) atTop (𝓝 1) :=
  tendsto_rpow_div.comp rankTop

-- 110:4-31 corollary FixedRoot | Real powers include positive bases smaller than one.
theorem corollary_3_1_2 {a : ℝ} (h : 0 < a) :
    Tendsto (fun n => a ^ (1/rank n)) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := a)).rpow example_3_1_1.1 (Or.inl h.ne')

-- 110:32-56 example FactorialDominance | Every real base, including zero and negative bases.
theorem example_3_1_12 (q : ℝ) :
    Tendsto (fun n => q^(n+1)/(Nat.factorial (n+1) : ℝ)) atTop (𝓝 0) :=
  (Real.summable_pow_div_factorial q).tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)

-- 110:63-111:7 claim BernoulliStrict | The last quadratic remainder forces strictness beyond degree one.
theorem p110_l63 {a : ℝ} (h : -1 < a) (n : ℕ) :
    1+n*a ≤ (1+a)^n ∧ (a ≠ 0 → 1 < n → 1+n*a < (1+a)^n) := by
  refine ⟨one_add_mul_le_pow (by linarith : -2 ≤ a) n,fun ha hn => ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ,Nat.cast_succ]
    have p : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    nlinarith [mul_pos p (sq_pos_of_ne_zero ha),
      mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith : -2 ≤ a) n)
        (show 0 ≤ 1+a by linarith)]

def eLow (n : ℕ) := (1+1/rank n)^(n+1)
def eHigh (n : ℕ) := (1+1/rank n)^(n+2)

-- 111:8-46 claim EulerUpperDecrease | Compare successive powers by Bernoulli applied to their base ratio.
theorem p111_l08 : StrictAnti eHigh := by
  apply strictAnti_nat_of_succ_lt
  intro n
  let r := rank n
  have p : 0 < r := rank_pos n
  have k : rank (n+1) = r+1 := by unfold r rank; push_cast; ring
  have b := (p110_l63 (a := 1/(r*(r+2))) (by exact lt_trans (by norm_num : (-1:ℝ) < 0) (by positivity))
    (n+2)).1
  rw [show ((n+2:ℕ):ℝ) = r+1 by unfold r rank; push_cast; ring] at b
  have d : 1+1/(r+1) < 1+(r+1)*(1/(r*(r+2))) := by field_simp; nlinarith
  have m : (1+1/r)/(1+1/(r+1)) = 1+1/(r*(r+2)) := by field_simp; ring
  rw [← m,div_pow] at b
  have t := (lt_div_iff₀ (by positivity)).mp (d.trans_le b)
  unfold eHigh
  rw [k,show n+1+2 = n+2+1 by omega,pow_succ _ (n+2),mul_comm]
  exact t

-- 110:58-111:89 example EulerSequences | Both the defining approximants and the upper sequence tend to exp one.
theorem example_3_1_13 : Tendsto eLow atTop (𝓝 (Real.exp 1)) ∧
    Tendsto eHigh atTop (𝓝 (Real.exp 1)) := by
  have l : Tendsto eLow atTop (𝓝 (Real.exp 1)) := by
    change Tendsto (fun n => (1+1/rank n)^(n+1)) _ _
    simpa [eLow,rank,Function.comp_def] using
      (Real.tendsto_one_add_div_pow_exp 1).comp (tendsto_add_atTop_nat 1)
  refine ⟨l,?_⟩
  change Tendsto (fun n => (1+1/rank n)^(n+2)) _ _
  simpa [eLow,eHigh,pow_succ] using l.mul (example_3_1_1.1.const_add 1)

-- 111:90-99 definition EulerNumber | The unique limit in Definition 10.
theorem definition_3_1_10 (a : ℝ) : Tendsto eLow atTop (𝓝 a) ↔ a = Real.exp 1 :=
  ⟨fun t => tendsto_nhds_unique t example_3_1_13.1,fun h => h.symm ▸ example_3_1_13.1⟩

abbrev FundamentalSequence := @definition_3_1_7
abbrev CauchyCriterion := @theorem_3_1_4
abbrev CauchyWindow := @formula_3_1
abbrev TailNesting := @p107_l20
abbrev TailIndexMismatch := @p107_l31_obstruction
abbrev TailError := @formula_3_2
abbrev TailWidth := @formula_3_3
abbrev NegateCauchy := @p107_l52
abbrev SignSeparation := @example_3_1_8
abbrev BinaryPrefixes := @example_3_1_9
abbrev FirstHarmonicBlock := @p108_l47_obstruction
abbrev HarmonicBlock := @p108_l47_corrected
abbrev HarmonicDivergence := @example_3_1_10
abbrev FourMonotonicities := @definition_3_1_8
abbrev StrictUpperBound := @definition_3_1_9
abbrev Weierstrass := @theorem_3_1_5
abbrev WeierstrassDual := @p109_l16
abbrev OneSidedBound := @p109_l18
abbrev FiniteChanges := @p109_l37
abbrev ExponentialDominance := @example_3_1_11
abbrev SelfRoot := @corollary_3_1_1
abbrev FixedRoot := @corollary_3_1_2
abbrev FactorialDominance := @example_3_1_12
abbrev BernoulliStrict := @p110_l63
abbrev EulerUpperDecrease := @p111_l08
abbrev EulerSequences := @example_3_1_13
abbrev EulerNumber := @definition_3_1_10

end
end Zorich.MathematicalAnalysis1.Chapter03

import Bartle.RealAnalysis.Chapter03.InfinityExercises
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Bartle.RealAnalysis.Chapter03
noncomputable section
open Filter Topology Finset
variable {x y : SeqR} {r a b : ℝ}

-- 101:23-36 PartialSums
def definition_3_7_1 (x : SeqR) (n : ℕ) := ∑ i ∈ range n, x (i+1)
abbrev ps := definition_3_7_1
-- 101:26-36 PartialSumRecursion
theorem p101_l26 (x : SeqR) : ps x 1 = x 1 ∧ ∀ n, ps x (n+1) = ps x n+x (n+1) :=
  ⟨by simp [ps,definition_3_7_1],fun _ => sum_range_succ _ _⟩
-- 101:36-39 OrderedConvergence
abbrev p101_l36 (x : SeqR) := p066_l31 (ps x)
abbrev ordered := p101_l36
-- 101:37-51 SeriesValue
abbrev p101_l37 (x : SeqR) (a : ℝ) := Lim (ps x) a
abbrev sumsTo := p101_l37
-- 101:38-39 SeriesDivergence
abbrev p101_l38 (x : SeqR) := ¬ ordered x
abbrev divergent := p101_l38
-- 101:53-62 ArbitraryStart
def p101_l53 (k : ℕ) (x : SeqR) (n : ℕ) := ∑ i ∈ Ico k (n+1), x i
-- 101:61-62 InitialPartialSum
theorem p101_l61 (k : ℕ) (x : SeqR) : p101_l53 k x k = x k := by simp [p101_l53]
-- 101:64-102:4 TermsVersusSums
theorem p101_l64 : ps (fun _ => 1) ≠ (fun _ => 1) := by
  intro e
  have h := congrFun e 2
  norm_num [ps,definition_3_7_1] at h

theorem orderedOfSummable (s : Summable x) : ordered x :=
  ⟨_,((summable_nat_add_iff 1).mpr s).hasSum.tendsto_sum_nat⟩
theorem orderedNonneg (p : ∀ n ≥ 1, 0 ≤ x n) : ordered x ↔ Summable x := by
  refine ⟨fun ⟨_,h⟩ => ?_,orderedOfSummable⟩
  obtain ⟨M,q,t⟩ := theorem_3_2_2 h
  apply (summable_nat_add_iff 1).mp
  apply summable_of_sum_range_le (c := M) (fun n => p _ (by omega))
  intro n
  cases n with
  | zero => simpa using q.le
  | succ n => exact (abs_le.mp (t _ (by omega))).2

theorem initialZero (x : SeqR) (n : ℕ) : p101_l53 0 x n = ∑ i ∈ range (n+1), x i := by
  simp only [p101_l53, ← range_eq_Ico]
-- 102:6-41 GeometricSum
theorem example_3_7_2_a (p : |r| < 1) :
    Lim (p101_l53 0 (fun n => r^n)) (1/(1-r)) ∧
    ∀ n, p101_l53 0 (fun k => r^k) n*(1-r) = 1-r^(n+1) ∧
    |p101_l53 0 (fun k => r^k) n-1/(1-r)| = |r|^(n+1)/|1-r| := by
  have q : r ≠ 1 := ne_of_lt (lt_of_le_of_lt (le_abs_self r) p)
  have t := (hasSum_geometric_of_norm_lt_one (by simpa using p : ‖r‖ < 1)).tendsto_sum_nat
  refine ⟨by
    change Tendsto (fun n => p101_l53 0 (fun n => r^n) n) atTop _
    simpa only [initialZero,one_div] using (tendsto_add_atTop_iff_nat 1).mpr t,fun n => ?_⟩
  rw [initialZero]
  have e : (∑ i ∈ range (n+1), r^i)*(1-r) = 1-r^(n+1) := by
    linarith [geom_sum_mul r (n+1)]
  have h : 1-r ≠ 0 := sub_ne_zero.mpr q.symm
  refine ⟨e,?_⟩
  rw [show (∑ i ∈ range (n+1), r^i)-1/(1-r) = -(r^(n+1)/(1-r)) by
    field_simp; linarith,abs_neg,abs_div,abs_pow]
-- 102:42-48 OscillatingSeries
theorem example_3_7_2_b :
    let s := p101_l53 0 (fun n => (-1:ℝ)^n)
    (∀ n, s (2*n) = 1 ∧ s (2*n+1) = 0) ∧ p066_l32 s := by
  intro s
  have t (n : ℕ) : s (2*n) = 1 ∧ s (2*n+1) = 0 := by
    unfold s; rw [initialZero,initialZero]
    have u := geom_sum_mul (-1:ℝ) (2*n+1)
    have v := geom_sum_mul (-1:ℝ) (2*n+1+1)
    have powEven : (-1:ℝ)^(2*n) = 1 := by rw [pow_mul]; norm_num
    rw [pow_succ, powEven] at u
    rw [pow_succ, pow_succ, powEven] at v
    constructor <;> linarith
  refine ⟨t,fun ⟨_,h⟩ => ?_⟩
  obtain ⟨k,g⟩ := definition_3_5_1.mp h.cauchySeq 1 one_pos
  have e := g (2*k) (by omega) (2*k+1) (by omega)
  norm_num [(t k).1,(t k).2] at e

theorem telescoping (x : SeqR) (n : ℕ) :
    ps (fun i => x i-x (i+1)) n = x 1-x (n+1) := by
  induction n with
  | zero => simp [ps,definition_3_7_1]
  | succ n ih => rw [(p101_l26 _).2,ih]; ring
-- 102:50-67 TelescopingReciprocals
theorem example_3_7_2_c :
    let x : SeqR := fun n => 1/((n:ℝ)*(n+1))
    (∀ k ≥ 1, x k = 1/(k:ℝ)-1/(k+1)) ∧ (∀ n, ps x n = 1-1/((n:ℝ)+1)) ∧ sumsTo x 1 := by
  intro x
  have p (k : ℕ) (hk : 1 ≤ k) : x k = 1/(k:ℝ)-1/(k+1) := by unfold x; field_simp; ring
  have t (n : ℕ) : ps x n = 1-1/((n:ℝ)+1) := by
    induction n with
    | zero => norm_num [ps,definition_3_7_1]
    | succ n ih => rw [(p101_l26 _).2,ih,p _ (by omega)]; push_cast; ring
  refine ⟨p,t,?_⟩
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun n => (t n).symm)

-- 103:3-6 TermTest
theorem theorem_3_7_3 (h : ordered x) : Lim x 0 := by
  obtain ⟨a,t⟩ := h
  have g := ((theorem_3_1_9 1).mpr t).sub t
  rw [sub_self] at g
  apply (theorem_3_1_9 1).mp
  apply g.congr'
  filter_upwards with n
  simp [definition_3_1_8,(p101_l26 x).2]
-- 103:11-16 SeriesTailIdentity
theorem p103_l11 (x : SeqR) (n k : ℕ) :
    ps x (n+k)-ps x n = ∑ i ∈ range k, x (n+i+1) := by
  simp [ps,definition_3_7_1,sum_range_add]
-- 103:11-16 SeriesCauchyCriterion
theorem theorem_3_7_4 : ordered x ↔ ∀ ε : ℝ, 0 < ε → ∃ N,
    ∀ n ≥ N, ∀ k : ℕ, 0 < k → |∑ i ∈ range k, x (n+i+1)| < ε := by
  simp only [ordered,p101_l36,theorem_3_5_5,definition_3_5_1,← p103_l11]
  constructor
  · intro h ε he
    obtain ⟨N,g⟩ := h _ he
    exact ⟨N,fun n hn k _ => g _ (by omega) _ hn⟩
  intro h ε he
  obtain ⟨N,g⟩ := h _ he
  refine ⟨N,fun m hm n hn => ?_⟩
  rcases lt_trichotomy n m with l|l|l
  · simpa [Nat.add_sub_of_le l.le] using g _ hn (m-n) (by omega)
  · simp [l,he]
  · rw [abs_sub_comm]
    simpa [Nat.add_sub_of_le l.le] using g _ hm (n-m) (by omega)
-- 103:20-34 NonnegativeSeries
theorem theorem_3_7_5 (p : ∀ n ≥ 1, 0 ≤ x n) :
    Monotone (ps x) ∧ (ordered x ↔ definition_3_2_1 (ps x)) ∧
    (ordered x → sumsTo x (sSup (ps x '' Set.Ici 1))) := by
  have m : Monotone (ps x) := monotone_nat_of_le_succ fun i => by
    rw [(p101_l26 _).2]; exact le_add_of_nonneg_right (p _ (by omega))
  exact ⟨m,theorem_3_3_2 (.inl (m.monotoneOn _)),fun ⟨_,g⟩ =>
    theorem_3_3_2_a (m.monotoneOn _) (theorem_3_2_2 g)⟩

-- 103:36-37 GeometricDivergence
theorem example_3_7_6_a (p : 1 ≤ |r|) : ¬ Lim (fun n => r^n) 0 ∧
    p066_l32 (p101_l53 0 (fun n => r^n)) := by
  have t : ¬ Lim (fun n => r^n) 0 := by
    intro h
    have g := theorem_3_2_5 (tendsto_const_nhds (x := (1:ℝ))) h.abs
      (fun n _ => by rw [abs_pow]; exact one_le_pow₀ p)
    norm_num at g
  refine ⟨t,fun ⟨a,h⟩ => t (theorem_3_7_3 ⟨a-1,?_⟩)⟩
  apply (h.sub_const 1).congr'
  filter_upwards with n
  rw [initialZero,sum_range_succ']
  simp [ps,definition_3_7_1]
-- 103:41-48 HarmonicSeries
theorem example_3_7_6_b : Lim (fun n => 1/(n:ℝ)) 0 ∧ divergent (fun n => 1/(n:ℝ)) := by
  refine ⟨example_3_1_6_a,?_⟩
  have e : ps (fun n => 1/(n:ℝ)) = p082_l26 := by
    funext n; simp [ps,definition_3_7_1,p082_l26,harmonic,one_div]
  rw [divergent,p101_l38,ordered,p101_l36,e]
  exact example_3_3_3_b.2.2

abbrev PartialSums := @definition_3_7_1
abbrev PartialSumRecursion := @p101_l26
abbrev OrderedConvergence := @p101_l36
abbrev SeriesValue := @p101_l37
abbrev SeriesDivergence := @p101_l38
abbrev ArbitraryStart := @p101_l53
abbrev InitialPartialSum := @p101_l61
abbrev TermsVersusSums := @p101_l64
abbrev GeometricSum := @example_3_7_2_a
abbrev OscillatingSeries := @example_3_7_2_b
abbrev TelescopingReciprocals := @example_3_7_2_c
abbrev TermTest := @theorem_3_7_3
abbrev SeriesTailIdentity := @p103_l11
abbrev SeriesCauchyCriterion := @theorem_3_7_4
abbrev NonnegativeSeries := @theorem_3_7_5
abbrev GeometricDivergence := @example_3_7_6_a
abbrev HarmonicSeries := @example_3_7_6_b

end
end Bartle.RealAnalysis.Chapter03

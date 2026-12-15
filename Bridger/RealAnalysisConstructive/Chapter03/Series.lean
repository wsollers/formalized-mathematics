import Bridger.RealAnalysisConstructive.Chapter03.Means
import Bridger.RealAnalysisConstructive.Chapter03.Growth
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Finset Real
open scoped Topology

def pref (s : SeqR) (n : ℕ) := ∑ i ∈ range n, s i
def definition_3_3_1 (s : SeqR) (n : ℕ) := pref s (n+1)
abbrev SumTo (s : SeqR) (x : ℝ) := Lim (pref s) x
def Conv (s : SeqR) := ∃ x, SumTo s x
def Escapes (s : SeqR) := Tendsto (pref s) atTop atTop ∨ Tendsto (pref s) atTop atBot
def definition_3_3_2 (s : SeqR) (x : ℝ) := Lim (definition_3_3_1 s) x
def definition_3_3_26 (s : SeqR) := Conv (fun i => |s i|)
abbrev Absolute := definition_3_3_26
def Conditional (s : SeqR) := Conv s ∧ ¬Absolute s
variable {s t : SeqR} {x y r : ℝ}

@[simp] lemma pref_zero_sequence : pref (fun _ => 0) = fun _ => 0 := by
  funext n
  simp [pref]

@[simp] lemma pref_zero (s : SeqR) : pref s 0 = 0 := by simp [pref]
lemma step (s : SeqR) (n : ℕ) : pref s (n+1) = pref s n+s n := sum_range_succ _ _
theorem p130_l03 (s : SeqR) : definition_3_3_1 s 0 = s 0 ∧
    ∀ n, definition_3_3_1 s (n+1) = definition_3_3_1 s n+s (n+1) :=
  ⟨by simp [definition_3_3_1,step],fun n => step _ _⟩
lemma ordered : definition_3_3_2 s x ↔ SumTo s x := tendsto_add_atTop_iff_nat 1
lemma ofSum (h : HasSum s x) : SumTo s x := h.tendsto_sum_nat
lemma positiveSum (p : ∀ i, 0 ≤ s i) : Conv s ↔ Summable s := by
  constructor
  · rintro ⟨z,h⟩; exact ((hasSum_iff_tendsto_nat_of_nonneg p z).mpr h).summable
  · exact fun h => ⟨_,ofSum h.hasSum⟩
lemma absolute_iff : Absolute s ↔ Summable s := by
  rw [Absolute,definition_3_3_26,positiveSum (fun i => abs_nonneg _),summable_abs_iff]
lemma escapesUp (p : ∀ i, 0 ≤ s i) :
    ¬ Conv s ↔ Tendsto (pref s) atTop atTop := by
  rw [positiveSum p]; exact not_summable_iff_tendsto_nat_atTop_of_nonneg p
abbrev PositiveSeriesDichotomy := @escapesUp
lemma SumTo.scale (h : SumTo s x) (c : ℝ) : SumTo (fun n => c*s n) (c*x) := by
  unfold SumTo Lim
  unfold pref
  simpa [pref,mul_sum] using h.const_mul c
theorem proposition_3_3_3 (h : SumTo s x) (k : SumTo t y) (c d : ℝ) :
    SumTo (fun n => c*s n+d*t n) (c*x+d*y) := by
  unfold SumTo Lim
  unfold pref
  simpa [pref,sum_add_distrib,mul_sum] using (h.const_mul c).add (k.const_mul d)

lemma bothSides (h : ∀ n, ∃ i ≥ n, s i ≤ 0) (k : ∀ n, ∃ i ≥ n, 1 ≤ s i) :
    ¬(∃ x, Lim s x) ∧ ¬(Tendsto s atTop atTop ∨ Tendsto s atTop atBot) := by
  constructor
  · rintro ⟨x,t⟩
    obtain ⟨N,u⟩ := Metric.cauchySeq_iff.mp t.cauchySeq 1 one_pos
    obtain ⟨i,l,p⟩ := h N
    obtain ⟨j,m,q⟩ := k N
    have v := u j m i l; rw [Real.dist_eq,abs_lt] at v; linarith
  · rintro (u|u)
    · obtain ⟨N,v⟩ := eventually_atTop.mp (u.eventually (eventually_gt_atTop 0))
      obtain ⟨i,l,p⟩ := h N; exact p.not_gt (v i l)
    · obtain ⟨N,v⟩ := eventually_atTop.mp (u.eventually (eventually_lt_atBot 1))
      obtain ⟨i,l,p⟩ := k N; exact p.not_gt (v i l)

theorem p130_l36 : let s : SeqR := fun n => (-1)^n;
    (∀ n, pref s (2*n) = 0 ∧ pref s (2*n+1) = 1) ∧ ¬Conv s ∧ ¬Escapes s := by
  intro s
  have v (n : ℕ) : pref s (2*n) = 0 ∧ pref s (2*n+1) = 1 := by
    induction n with
    | zero => simp [step,s]
    | succ n ih =>
      rw [Nat.mul_succ,step s (2*n+2),step s (2*n+1),ih.2]
      simp [s,pow_add,pow_mul,pow_succ]
  exact ⟨v,bothSides (fun n => ⟨2*n,by omega,(v n).1.le⟩)
    (fun n => ⟨2*n+1,by omega,(v n).2.ge⟩)⟩

theorem example_3_3_4_counterexample : (-1:ℝ)^1*1 ≠ 1 := by norm_num
theorem example_3_3_4_corrected : let s : SeqR := fun n => (-1)^n*(n+1);
    (∀ n, pref s (2*n) = -(n:ℝ) ∧ pref s (2*n+1) = (n:ℝ)+1) ∧ ¬Conv s ∧ ¬Escapes s := by
  intro s
  have v (n : ℕ) : pref s (2*n) = -(n:ℝ) ∧ pref s (2*n+1) = (n:ℝ)+1 := by
    induction n with
    | zero => simp [step,s]
    | succ n ih =>
      rw [Nat.mul_succ,step s (2*n+2),step s (2*n+1),ih.2]
      simp [s,pow_add,pow_mul,pow_succ] <;> constructor <;> ring
  exact ⟨v,bothSides (fun n => ⟨2*n,by omega,by rw [(v n).1]; simp⟩)
    (fun n => ⟨2*n+1,by omega,by rw [(v n).2]; simp⟩)⟩

theorem example_3_3_5 :
    Tendsto (pref (fun n => (n:ℝ)+1)) atTop atTop ∧
    Tendsto (pref (fun n => log (1/(exp 1)^(n+1)))) atTop atBot := by
  have u : Tendsto (pref (fun n => (n:ℝ)+1)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    simpa [pref] using sum_le_sum (s := range n)
      (fun i _ => show (1:ℝ) ≤ (i:ℝ)+1 by simp)
  refine ⟨u, (tendsto_neg_atTop_atBot.comp u).congr fun n => ?_⟩
  simp [Function.comp_def,pref,log_div,log_pow,one_div,Finset.sum_neg_distrib,neg_add_rev]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

def zenoList (i : ℕ) := (1:ℝ)/2^(i+1)
theorem p131_l18 (n : ℕ) :
    pref (fun i => (1:ℝ)/2^(i+1)) n = 1-(1/2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step,ih,div_pow,div_pow,pow_succ (2:ℝ) n]
    simp only [one_pow]
    field_simp; ring
theorem example_3_3_6 : SumTo zenoList 1 := by
  have h := (exercise_3_2_8 (by norm_num : |(1/2:ℝ)| < 1)).const_sub 1
  rw [sub_zero] at h
  exact h.congr fun i => (p131_l18 i).symm

def telescoper (n : ℕ) := 1/(((n:ℝ)+1)*(n+2))
theorem p131_l35 (n : ℕ) : pref telescoper n = 1-1/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step,ih,telescoper,Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring]
    field_simp; ring
theorem example_3_3_7 : SumTo telescoper 1 := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  rw [sub_zero] at h
  exact h.congr fun i => (p131_l35 i).symm

theorem proposition_3_3_8_counterexample : pref (fun i => (1:ℝ)*1^i) 1 ≠ 1*(1-1^1)/(1-1) := by
  norm_num [pref]
theorem p131_l129 (a : ℝ) (n : ℕ) : pref (fun i => a*1^i) n = n*a := by simp [pref]
theorem proposition_3_3_8_corrected (a : ℝ) (h : r ≠ 1) (n : ℕ) :
    pref (fun i => a*r^i) n = a*(1-r^n)/(1-r) := by
  rw [pref,← mul_sum,geom_sum_eq h n,← neg_div_neg_eq (r^n-1) (r-1),
    neg_sub,neg_sub,mul_div_assoc]
theorem corollary_3_3_9 (a : ℝ) (p : |r| < 1) : SumTo (fun i => a*r^i) (a/(1-r)) := by
  have u := (((exercise_3_2_8 p).const_sub 1).const_mul a).div_const (1-r)
  rw [sub_zero,mul_one] at u
  exact u.congr fun i => (proposition_3_3_8_corrected a (abs_lt.mp p).2.ne i).symm
theorem p131_l135 (a : ℝ) (p : |r| < 1) (n : ℕ) :
    |pref (fun i => a*r^i) n-a/(1-r)| = |a/(1-r)| * |r|^n := by
  rw [proposition_3_3_8_corrected a (abs_lt.mp p).2.ne,← abs_pow,← abs_mul,
    show a*(1-r^n)/(1-r)-a/(1-r) = -(a/(1-r)*r^n) by ring,abs_neg]
theorem example_3_3_10 : SumTo (fun n => (-1:ℝ)^n/2^n) (2/3) := by
  convert corollary_3_3_9 1 (by norm_num : |(-1/2:ℝ)| < 1) using 1
  · ext n; simp [div_pow]
  · norm_num

def tail (s : SeqR) (N : ℕ) := fun i => s (N+i)
theorem p132_l03 (s : SeqR) (N n : ℕ) :
    pref s (N+n) = pref s N+pref (tail s N) n := sum_range_add _ _ _

theorem proposition_3_3_11_2 (s : SeqR) (N : ℕ) (x : ℝ) :
    SumTo s x ↔ SumTo (tail s N) (x-pref s N) := by
  have e (n : ℕ) : pref s (n+N)-pref s N = pref (tail s N) n := by
    rw [add_comm,p132_l03,add_sub_cancel_left]
  constructor
  · intro h; exact (((tendsto_add_atTop_iff_nat N).mpr h).sub_const _).congr e
  · intro h
    apply (tendsto_add_atTop_iff_nat N).mp
    have k := h.add_const (pref s N)
    rw [sub_add_cancel] at k
    exact k.congr fun n => by rw [← e,sub_add_cancel]
theorem proposition_3_3_11_1 (s : SeqR) (N : ℕ) : Conv s ↔ Conv (tail s N) := by
  constructor
  · rintro ⟨x,h⟩; exact ⟨_,(proposition_3_3_11_2 s N x).mp h⟩
  · rintro ⟨x,h⟩
    exact ⟨x+pref s N,(proposition_3_3_11_2 s N _).mpr (by simpa using h)⟩
abbrev exercise_3_3_1_a := proposition_3_3_11_1
abbrev exercise_3_3_1_b := proposition_3_3_11_2
theorem p132_l49 (s : SeqR) {m n : ℕ} (p : m ≤ n) :
    pref s n-pref s m = ∑ i ∈ Ico m n, s i := (sum_Ico_eq_sub _ p).symm

theorem proposition_3_3_12 : Conv s ↔ ∀ e > 0, ∃ M : ℕ,
    ∀ m > M, ∀ n > m, |∑ i ∈ Ico (m+1) (n+1), s i| < e := by
  have eq : Conv s ↔ CauchySeq (definition_3_3_1 s) := by
    rw [p120_l63]; exact exists_congr fun _ => ordered.symm
  rw [eq,Metric.cauchySeq_iff]
  simp only [Real.dist_eq,definition_3_3_1]
  constructor
  · intro k e p
    obtain ⟨M,h⟩ := k e p
    refine ⟨M,fun m l n t => ?_⟩
    rw [← p132_l49 s (by omega : m+1 ≤ n+1)]
    exact h n (by omega) m l.le
  · intro k e p
    obtain ⟨M,h⟩ := k e p
    refine ⟨M+1,fun m l n t => ?_⟩
    rcases lt_trichotomy m n with u|u|u
    · rw [abs_sub_comm,p132_l49 _ (by omega)]; exact h _ l _ u
    · simp [u,p]
    · rw [p132_l49 _ (by omega)]; exact h _ t _ u

theorem proposition_3_3_13 (h : Conv s) : Lim s 0 ∧ ∃ B, ∀ n, |s n| < B := by
  obtain ⟨x,k⟩ := h
  have u := ((tendsto_add_atTop_iff_nat 1).mpr k).sub k
  rw [sub_self] at u
  have v : Lim s 0 := u.congr fun i => by rw [step,add_sub_cancel_left]
  exact ⟨v,exercise_3_1_12 v.cauchySeq⟩
theorem corollary_3_3_14 (h : ¬Lim s 0) : ¬Conv s := fun k => h (proposition_3_3_13 k).1

def third (n : ℕ) := (n:ℝ)^2/(3*n^2+2*n+1)
theorem example_3_3_15 : Lim third (1/3) ∧ Tendsto (pref third) atTop atTop := by
  have h : Lim third (1/3) := by
    have u := exercise_3_1_1_a
    have v := (((u.const_mul 2).const_add 3).add (u.pow 2)).inv₀ (by norm_num)
    norm_num at v
    apply v.congr'
    filter_upwards [eventually_gt_atTop 0] with n p
    unfold third; field_simp <;> ring
  exact ⟨h,(escapesUp (fun n => by unfold third; positivity)).mp
    (corollary_3_3_14 fun t => (by norm_num : (1:ℝ)/3 ≠ 0) (tendsto_nhds_unique h t))⟩

abbrev InclusivePartial := @definition_3_3_1
abbrev PartialRecursion := @p130_l03
abbrev OrderedConvergence := @definition_3_3_2
abbrev ConvergentSeries := @Conv
abbrev DivergentSeries := @Escapes
abbrev SeriesLinearity := @proposition_3_3_3
abbrev BoundedOscillation := @p130_l36
abbrev WrongFirstSign := @example_3_3_4_counterexample
abbrev UnboundedOscillation := @example_3_3_4_corrected
abbrev OppositeDivergences := @example_3_3_5
abbrev RaceFractions := @zenoList
abbrev ZenoSum := @example_3_3_6
abbrev ZenoError := @p131_l18
abbrev TelescopingLimit := @example_3_3_7
abbrev ConsecutiveProducts := @p131_l35
abbrev GeometricAtOne := @proposition_3_3_8_counterexample
abbrev FiniteGeometric := @proposition_3_3_8_corrected
abbrev InfiniteGeometric := @corollary_3_3_9
abbrev GeometricRemainder := @p131_l135
abbrev NegativeHalf := @example_3_3_10
abbrev SplitPrefix := @p132_l03
abbrev IgnoreFinitePrefix := @proposition_3_3_11_1
abbrev SubtractPrefix := @proposition_3_3_11_2
abbrev DifferenceOfPrefixes := @p132_l49
abbrev SeriesCriterion := @proposition_3_3_12
abbrev NullBoundedTerms := @proposition_3_3_13
abbrev TermTest := @corollary_3_3_14
abbrev ThirdLimit := @example_3_3_15
abbrev AbsoluteSeries := @definition_3_3_26
abbrev ConditionalSeries := @Conditional
abbrev TailEquivalence := @exercise_3_3_1_a
abbrev TailValue := @exercise_3_3_1_b

abbrev UnitRatioSum := @p131_l129

end
end Bridger.RealAnalysisConstructive.Chapter03

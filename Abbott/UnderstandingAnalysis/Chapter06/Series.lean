import Abbott.UnderstandingAnalysis.Chapter06.DerivativeLimits
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.SmoothSeries

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
open Chapter05
noncomputable def partialSum (f : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) := ∑ i ∈ Finset.range n, f i x
def UniformSeries (f : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (A : Set ℝ) :=
  TendstoUniformlyOn (partialSum f) F atTop A

theorem definition_6_4_1 : UniformSeries f F A ↔
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ A, |(∑ i ∈ Finset.range n, f i x)-F x| < ε := definition_6_2_3
abbrev FunctionSeries := @definition_6_4_1

theorem theorem_6_4_2 (h : ∀ n, ContinuousOn (f n) A) (t : UniformSeries f F A) :
    ContinuousOn F A := TendstoUniformlyOn.continuousOn t (Eventually.of_forall fun _ =>
      continuousOn_finsetSum _ (fun i _ => h i)).frequently
abbrev ContinuousSeries := @theorem_6_4_2

theorem theorem_6_4_3 (d : ∀ n, OnInterval (f n) (g n) (Icc a b)) (hc : c ∈ Icc a b)
    (h : CauchySeq (fun n => partialSum f n c)) (t : UniformSeries g G (Icc a b)) :
    ∃ F, UniformSeries f F (Icc a b) ∧ OnInterval F G (Icc a b) := by
  apply theorem_6_3_3 (g := partialSum g) _ hc h t
  intro n y hy
  rw [show partialSum f n = ∑ i ∈ Finset.range n, f i by ext; simp [partialSum]]
  exact (HasDerivWithinAt.sum (u := Finset.range n)
    (A := f) (A' := fun i => g i y) (fun i _ => d i y hy))
abbrev DifferentiableSeries := @theorem_6_4_3

theorem theorem_6_4_4 : (∃ F, UniformSeries f F A) ↔ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ m, ∀ y ∈ A,
    |∑ i ∈ Finset.Ico m n, f i y| < ε := by
  unfold UniformSeries
  rw [exercise_6_2_5]
  have e (m n : ℕ) (p : m ≤ n) (y : ℝ) :
      ∑ i ∈ Finset.Ico m n, f i y = partialSum f n y-partialSum f m y :=
    Finset.sum_Ico_eq_sub _ p
  constructor
  · intro h ε he
    obtain ⟨N,k⟩ := h ε he
    exact ⟨N,fun m hm n hn y hy => by rw [e _ _ hn]; exact k n (hm.trans hn) m hm y hy⟩
  intro h ε he
  obtain ⟨N,k⟩ := h ε he
  refine ⟨N,fun m hm n hn y hy => ?_⟩
  rcases le_total m n with p|p
  · rw [abs_sub_comm,← e _ _ p]; exact k m hm n p y hy
  rw [← e _ _ p]; exact k n hn m p y hy
abbrev SeriesCauchy := @theorem_6_4_4

theorem corollary_6_4_5 {u : ℕ → ℝ} (hu : Summable u) (h : ∀ n, ∀ x ∈ A, |f n x| ≤ u n) :
    UniformSeries f (fun x => ∑' n, f n x) A :=
  tendstoUniformlyOn_tsum_nat hu fun n y hy => by rw [Real.norm_eq_abs]; exact h n y hy
abbrev WeierstrassTest := @corollary_6_4_5

theorem exercise_6_4_1 {u : ℕ → ℝ} (hu : Summable u) (h : ∀ n, ∀ x ∈ A, |f n x| ≤ u n) :
    ∃ F, UniformSeries f F A := by
  rw [theorem_6_4_4]
  intro ε he
  obtain ⟨N,q⟩ := Metric.cauchySeq_iff.mp hu.hasSum.tendsto_sum_nat.cauchySeq ε he
  refine ⟨N,fun m hm n hn y hy => ?_⟩
  have t := q n (hm.trans hn) m hm
  rw [Real.dist_eq,← Finset.sum_Ico_eq_sub _ hn] at t
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum
    (fun i _ => h i y hy)).trans_lt ((le_abs_self _).trans_lt t))
abbrev MajorantProof := @exercise_6_4_1

theorem exercise_6_4_2_a (h : UniformSeries f F A) : TendstoUniformlyOn f (fun _ => 0) atTop A := by
  rw [definition_6_2_3]
  intro ε he
  obtain ⟨N,u⟩ := theorem_6_4_4.mp ⟨F,h⟩ ε he
  exact ⟨N,fun n hn y hy => by simpa using u n hn (n+1) (Nat.le_succ _) y hy⟩
abbrev UniformTermsVanish := @exercise_6_4_2_a

theorem exercise_6_4_2_b (h : UniformSeries g G A) (p : ∀ n, ∀ y ∈ A, 0 ≤ f n y ∧ f n y ≤ g n y) :
    ∃ F, UniformSeries f F A := by
  rw [theorem_6_4_4]
  intro ε he
  obtain ⟨N,u⟩ := theorem_6_4_4.mp ⟨G,h⟩ ε he
  refine ⟨N,fun m hm n hn y hy => ?_⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => (p i y hy).1)]
  exact (Finset.sum_le_sum fun i _ => (p i y hy).2).trans_lt
    ((le_abs_self _).trans_lt (u m hm n hn y hy))
abbrev SeriesComparison := @exercise_6_4_2_b

theorem exercise_6_4_2_c : ∃ f : ℕ → ℝ → ℝ, UniformSeries f id univ ∧
    ¬ ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, |f n x| ≤ u n := by
  refine ⟨fun n x => if n = 0 then x else 0,definition_6_4_1.mpr ?_,?_⟩
  · intro ε he
    exact ⟨1,fun n hn x _ => by simp [show 0 < n by omega,he]⟩
  rintro ⟨u,_,p⟩
  have q := p 0 (u 0+1)
  simp at q
  linarith [le_abs_self (u 0+1)]
abbrev NoSummableMajorant := @exercise_6_4_2_c

end Abbott.UnderstandingAnalysis.Chapter06

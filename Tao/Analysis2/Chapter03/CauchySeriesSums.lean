import Tao.Analysis2.Chapter03.SupNorm

/-! The Weierstrass M-test. First form a Cauchy sequence in the complete
space of bounded continuous functions, as directed in Exercise 3.5.2 (PDF 66). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set

variable {X : Type*} {d : X → X → ℝ} {F : ℕ → X → ℝ}

def normTerms (F : ℕ → X → ℝ) (i : ℕ) := SupNorm (F (i+1))

def normPartialSum (F : ℕ → X → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, normTerms F i

theorem normPartialSumSucc (F : ℕ → X → ℝ) (n : ℕ) :
    normPartialSum F (n+1) = normPartialSum F n + SupNorm (F (n+1)) :=
  Finset.sum_range_succ (normTerms F) n

theorem differenceOfPrefixes (hb : ∀ n, 0 < n → BoundedRangeIn RealDistance (F n))
    (x : X) {p q : ℕ} (h : p ≤ q) :
    |FunctionSum F q x - FunctionSum F p x| ≤ normPartialSum F q - normPartialSum F p := by
  induction q, h using Nat.le_induction with
  | base => simp
  | succ q h ih =>
    rw [functionSumSucc,normPartialSumSucc]
    change |FunctionSum F q x + F (q+1) x - FunctionSum F p x| ≤ _
    rw [add_sub_right_comm,add_sub_right_comm (normPartialSum F q)]
    exact (abs_add_le ..).trans (add_le_add ih (absLeSupNorm (hb (q+1) (by omega)) x))

theorem prefixDistanceBound (hb : ∀ n, 0 < n → BoundedRangeIn RealDistance (F n))
    (x : X) (p q : ℕ) :
    RealDistance (FunctionSum F p x) (FunctionSum F q x) ≤
      RealDistance (normPartialSum F p) (normPartialSum F q) := by
  rcases le_total q p with h|h
  · exact (differenceOfPrefixes hb x h).trans (le_abs_self _)
  · rw [example_1_1_4.symm,example_1_1_4.symm (normPartialSum F p)]
    exact (differenceOfPrefixes hb x h).trans (le_abs_self _)

def continuousPartial (hd : MetricLaws d) (hb : ∀ n, 0 < n → BoundedRangeIn RealDistance (F n))
    (hc : ∀ n, 0 < n → ContinuousIn d RealDistance (F n)) (N : ℕ) :
    ↥(BoundedContinuousFunctions d RealDistance) :=
  ⟨⟨FunctionSum F N,exercise_3_5_1_bounded N fun n hn _ => hb n hn⟩,
    exercise_3_5_1_continuous hd N fun n hn _ => hc n hn⟩

theorem exercise_3_5_2_hint (hd : MetricLaws d) (hb : ∀ n, 0 < n → BoundedRangeIn RealDistance (F n))
    (hc : ∀ n, 0 < n → ContinuousIn d RealDistance (F n)) (hs : NumericalSeriesConverges (normTerms F)) :
    CauchyIn (fun f g : ↥(BoundedContinuousFunctions d RealDistance) =>
      UniformDistance RealDistance f.val g.val) (continuousPartial hd hb hc) := by
  obtain ⟨L, hL⟩ := hs
  have hlimit : ConvergesIn RealDistance 0 (normPartialSum F) L :=
    convergenceBridge.mpr hL
  have hp := lemma_1_4_7 example_1_1_4 hlimit
  intro ε hε
  obtain ⟨N,hN⟩ := hp ε hε
  refine ⟨N,fun p hp q hq => ?_⟩
  exact (uniformDistanceLe (example_1_1_4.nonneg _ _)
    fun x => prefixDistanceBound hb x p q).trans_lt (hN p hp q hq)

abbrev CauchyContinuousPartialSums := @exercise_3_5_2_hint

theorem theorem_3_5_7 (hd : MetricLaws d) (hb : ∀ n, 0 < n → BoundedRangeIn RealDistance (F n))
    (hc : ∀ n, 0 < n → ContinuousIn d RealDistance (F n)) (hs : NumericalSeriesConverges (normTerms F)) :
    ∃ f, UniformSeries F f ∧ ContinuousIn d RealDistance f := by
  let partialSums := continuousPartial hd hb hc
  have cauchy := exercise_3_5_2_hint hd hb hc hs
  obtain ⟨limit, converges⟩ := theorem_3_4_5 d example_1_1_4 example_1_4_11.1 partialSums cauchy
  -- Completeness includes the empty sum. The series starts at index one.
  have fromOne : ConvergesIn (UniformDistance RealDistance) 1
      (fun n => (partialSums n).val) limit.val := by
    intro ε hε
    obtain ⟨N, _, hN⟩ := converges ε hε
    exact ⟨N + 1, by omega, fun n hn => hN n (by omega)⟩
  exact ⟨limit.val.val, (proposition_3_4_4 example_1_1_4 _ _).mp fromOne, limit.property⟩

abbrev WeierstrassMTest := @theorem_3_5_7
abbrev exercise_3_5_2 := @theorem_3_5_7
abbrev VerifyWeierstrassMTest := @exercise_3_5_2

end

end Tao.Analysis2.Chapter03

import Tao.Analysis2.Chapter03.SupNorm
import Tao.Analysis1.Chapter07.RootTest

/-! The Weierstrass M-test. First form a Cauchy sequence in the complete
space of bounded continuous functions, as directed in Exercise 3.5.2 (PDF 66). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Tao.Analysis1.Chapter07

variable {X : Type*} {d : X → X → ℝ} {F : ℕ → X → ℝ}

def normTerms (F : ℕ → X → ℝ) (i : ℕ) := SupNorm (F (i+1))

theorem differenceOfPrefixes (hb : ∀ n, 0 < n → BoundedRangeIn RealDistance (F n))
    (x : X) {p q : ℕ} (h : p ≤ q) :
    |FunctionSum F q x - FunctionSum F p x| ≤ Prefix (normTerms F) q - Prefix (normTerms F) p := by
  induction q, h using Nat.le_induction with
  | base => simp
  | succ q h ih =>
    rw [functionSumSucc,prefix_succ]
    change |FunctionSum F q x + F (q+1) x - FunctionSum F p x| ≤ _
    rw [add_sub_right_comm,add_sub_right_comm (Prefix _ q)]
    exact (abs_add_le ..).trans (add_le_add ih (absLeSupNorm (hb (q+1) (by omega)) x))

theorem prefixDistanceBound (hb : ∀ n, 0 < n → BoundedRangeIn RealDistance (F n))
    (x : X) (p q : ℕ) :
    RealDistance (FunctionSum F p x) (FunctionSum F q x) ≤
      RealDistance (Prefix (normTerms F) p) (Prefix (normTerms F) q) := by
  rcases le_total q p with h|h
  · exact (differenceOfPrefixes hb x h).trans (le_abs_self _)
  · rw [example_1_1_4.symm,example_1_1_4.symm (Prefix _ p)]
    exact (differenceOfPrefixes hb x h).trans (le_abs_self _)

def continuousPartial (hd : MetricLaws d) (hb : ∀ n, 0 < n → BoundedRangeIn RealDistance (F n))
    (hc : ∀ n, 0 < n → ContinuousIn d RealDistance (F n)) (N : ℕ) :
    ↥(BoundedContinuousFunctions d RealDistance) :=
  ⟨⟨FunctionSum F N,exercise_3_5_1_bounded N fun n hn _ => hb n hn⟩,
    exercise_3_5_1_continuous hd N fun n hn _ => hc n hn⟩

theorem exercise_3_5_2_hint (hd : MetricLaws d) (hb : ∀ n, 0 < n → BoundedRangeIn RealDistance (F n))
    (hc : ∀ n, 0 < n → ContinuousIn d RealDistance (F n)) (hs : SeriesConverges (normTerms F)) :
    CauchyIn (fun f g : ↥(BoundedContinuousFunctions d RealDistance) =>
      UniformDistance RealDistance f.val g.val) (continuousPartial hd hb hc) := by
  have hp : CauchyIn RealDistance (Prefix (normTerms F)) :=
    cauchyBridge.mpr ((exercise_7_2_2_hint _).mp hs)
  intro ε hε
  obtain ⟨N,hN⟩ := hp ε hε
  refine ⟨N,fun p hp q hq => ?_⟩
  exact (uniformDistanceLe (example_1_1_4.nonneg _ _)
    fun x => prefixDistanceBound hb x p q).trans_lt (hN p hp q hq)

abbrev CauchyContinuousPartialSums := @exercise_3_5_2_hint

theorem theorem_3_5_7 (hd : MetricLaws d) (hb : ∀ n, 0 < n → BoundedRangeIn RealDistance (F n))
    (hc : ∀ n, 0 < n → ContinuousIn d RealDistance (F n)) (hs : SeriesConverges (normTerms F)) :
    ∃ f, UniformSeries F f ∧ ContinuousIn d RealDistance f := by
  obtain ⟨f,hf⟩ := theorem_3_4_5 d example_1_1_4 example_1_4_11.1 _
    (exercise_3_5_2_hint hd hb hc hs)
  refine ⟨f.val.val,?_,f.property⟩
  apply (proposition_3_4_4 example_1_1_4 (fun n => (continuousPartial hd hb hc n).val) f.val).mp
  intro ε hε
  obtain ⟨N,_,hN⟩ := hf ε hε
  exact ⟨N+1,by omega,fun n hn => hN n (by omega)⟩

abbrev WeierstrassMTest := @theorem_3_5_7
abbrev exercise_3_5_2 := @theorem_3_5_7
abbrev VerifyWeierstrassMTest := @exercise_3_5_2

theorem p066_l23 (hb : ∀ n, 0 < n → BoundedRangeIn RealDistance (F n))
    (hs : Absolute (normTerms F)) : ∃ f, UniformSeries F f := by
  let u (N : ℕ) : ↥(BoundedFunctions X RealDistance) :=
    ⟨FunctionSum F N,exercise_3_5_1_bounded N fun n hn _ => hb n hn⟩
  have hc : CauchyIn (UniformDistance RealDistance) u := by
    have hp : CauchyIn RealDistance (Prefix (normTerms F)) :=
      cauchyBridge.mpr ((exercise_7_2_2_hint _).mp (proposition_7_2_9 hs).choose)
    intro ε hε
    obtain ⟨N,hN⟩ := hp ε hε
    refine ⟨N,fun p hp q hq => ?_⟩
    exact (uniformDistanceLe (example_1_1_4.nonneg _ _)
      fun x => prefixDistanceBound hb x p q).trans_lt (hN p hp q hq)
  obtain ⟨f,hf⟩ := boundedFunctionsComplete X example_1_1_4 example_1_4_11.1 u hc
  refine ⟨f.val,(proposition_3_4_4 example_1_1_4 u f).mp ?_⟩
  intro ε hε
  obtain ⟨N,_,hN⟩ := hf ε hε
  exact ⟨N+1,by omega,fun n hn => hN n (by omega)⟩

abbrev AbsoluteNormSeriesConvergesUniformly := @p066_l23

end

end Tao.Analysis2.Chapter03

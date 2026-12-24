import Tao.Analysis2.Chapter03.CauchySeriesSums
import Tao.Analysis1.Chapter07.RootTest

/-! Absolute convergence of sup norms for bounded functions (PDF 66).
The continuous case is proved in CauchySeriesSums. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Tao.Analysis1.Chapter07

variable {X : Type*} {F : ℕ → X → ℝ}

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

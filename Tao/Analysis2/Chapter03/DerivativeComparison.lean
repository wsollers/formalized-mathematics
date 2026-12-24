import Tao.Analysis2.Chapter03.UniformDerivatives
import Tao.Analysis1.Chapter01.IteratedLimits

/-! Exercise 3.7.1. Test the uniform derivative hypothesis in Analysis I Example 1.2.10 (PDF 71). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Filter Topology Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11

def regularizedDerivative (ε x : ℝ) :=
  (3 * x ^ 2 * (ε ^ 2 + x ^ 2) - 2 * x ^ 4) / (ε ^ 2 + x ^ 2) ^ 2

open Tao.Analysis1.Chapter01 in
theorem exercise_3_7_1_comparison {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {u : ℕ → ℝ} (hp : ∀ n, 0 < u n) (hu : Tendsto u atTop (𝓝[>] 0)) :
    PointwiseIn RealDistance (fun n (x : ↥(Icc a b)) => example_1_2_10_family (u n) x)
      (fun x => x.val) ∧
    ¬ ∃ g, UniformOnSet (Icc a b) (fun n => regularizedDerivative (u n)) g := by
  have hv (x : ℝ) : ConvergesIn RealDistance 1 (fun n => example_1_2_10_family (u n) x) x :=
    convergenceBridge.mpr ((example_1_2_10_pointwise x).1.comp hu)
  refine ⟨fun x => hv x,?_⟩
  rintro ⟨g,hg⟩
  have hm : (0 : ℝ) ∈ Icc a b := ⟨ha.le,hb.le⟩
  have hd (n : ℕ) (_ : 0 < n) :
      Antiderivative (Icc a b) (regularizedDerivative (u n)) (example_1_2_10_family (u n)) :=
    fun x hx => definition_10_1_1_iff.mpr ⟨hx,closedCluster (ha.trans hb) hx,
      (example_1_2_10_derivative (u n) x (hp n)).hasDerivWithinAt⟩
  have hc (n : ℕ) (_ : 0 < n) : ContinuousOn (regularizedDerivative (u n)) (Icc a b) := by
    have h := hp n
    unfold regularizedDerivative
    fun_prop (disch := intros; positivity)
  obtain ⟨hf,hd'⟩ := uniformDerivativesOnSet hd hc hg hm (hv 0)
  have he (x : ℝ) (hx : x ∈ Icc a b) : baseAdjustedOnSet a 0 0 g x = x :=
    proposition_1_1_20 example_1_1_4
      (exercise_3_2_2_a example_1_1_4 hf ⟨x,hx⟩) (hv x)
  have hi := theorem_10_1_13_b hm (closedCluster (ha.trans hb) hm) he
  have hg₁ : g 0 = 1 := Tao.Analysis1.Chapter09.corollary_9_3_13 (hd' 0 hm).2 hi.2
  have hz : ConvergesIn RealDistance 1 (fun n => regularizedDerivative (u n) 0) 0 := by
    apply convergenceBridge.mpr
    simp [regularizedDerivative]
  have hg₀ := proposition_1_1_20 example_1_1_4
    (exercise_3_2_2_a example_1_1_4 hg ⟨0,hm⟩) hz
  exact zero_ne_one (hg₀.symm.trans hg₁)

abbrev RegularizedDerivativesAreNotUniform := @exercise_3_7_1_comparison

end

end Tao.Analysis2.Chapter03

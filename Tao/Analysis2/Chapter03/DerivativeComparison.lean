import Tao.Analysis2.Chapter03.UniformDerivativeLimit
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Exercise 3.7.1. Test the uniform derivative hypothesis in Analysis I Example 1.2.10 (PDF 71). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Filter Topology

def regularizedIdentity (ε x : ℝ) := x^3 / (ε^2 + x^2)

def regularizedDerivative (ε x : ℝ) :=
  (3 * x ^ 2 * (ε ^ 2 + x ^ 2) - 2 * x ^ 4) / (ε ^ 2 + x ^ 2) ^ 2

lemma regularizedSlope {ε : ℝ} (positive : 0 < ε) (x : ℝ) :
    HasDerivAt (regularizedIdentity ε) (regularizedDerivative ε x) x := by
  have denominator : ε^2 + x^2 ≠ 0 := by positivity
  apply ((hasDerivAt_pow 3 x).div ((hasDerivAt_pow 2 x).const_add (ε^2)) denominator).congr_deriv
  simp [regularizedDerivative]
  ring

lemma segmentAccumulation {a b x : ℝ} (proper : a < b) (hx : x ∈ Icc a b) :
    x ∈ closure (Icc a b \ {x}) := by
  rcases hx.1.eq_or_lt with equal | after
  · subst x
    apply closure_mono (s := Ioo a b)
    · exact fun y hy => ⟨⟨hy.1.le, hy.2.le⟩, hy.1.ne'⟩
    · rw [closure_Ioo proper.ne]
      exact hx
  · apply closure_mono (s := Ioo a x)
    · exact fun y hy => ⟨⟨hy.1.le, hy.2.le.trans hx.2⟩, hy.2.ne⟩
    · rw [closure_Ioo after.ne]
      exact ⟨hx.1, le_rfl⟩

theorem exercise_3_7_1_comparison {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {u : ℕ → ℝ} (hp : ∀ n, 0 < u n) (hu : Tendsto u atTop (𝓝[>] 0)) :
    PointwiseIn RealDistance (fun n (x : ↥(Icc a b)) => regularizedIdentity (u n) x)
      (fun x => x.val) ∧
    ¬ ∃ g, UniformOnSet (Icc a b) (fun n => regularizedDerivative (u n)) g := by
  have hv (x : ℝ) : ConvergesIn RealDistance 1 (fun n => regularizedIdentity (u n) x) x := by
    apply convergenceBridge.mpr
    by_cases zero : x = 0
    · simp [zero, regularizedIdentity]
    have tends : Tendsto u atTop (𝓝 0) := hu.mono_right nhdsWithin_le_nhds
    have denominator : Tendsto (fun n => (u n)^2 + x^2) atTop (𝓝 (x^2)) := by
      simpa using (tends.pow 2).add_const (x^2)
    have ratio := (tendsto_const_nhds (x := x^3)).div denominator (pow_ne_zero 2 zero)
    rwa [show x^3 / x^2 = x by field_simp] at ratio
  refine ⟨fun x => hv x,?_⟩
  rintro ⟨g,hg⟩
  have hm : (0 : ℝ) ∈ Icc a b := ⟨ha.le,hb.le⟩
  have hd (n : ℕ) (_ : 0 < n) :
      IntervalPrimitive a b (regularizedDerivative (u n)) (regularizedIdentity (u n)) :=
    fun x hx => ⟨segmentAccumulation (ha.trans hb) hx, (regularizedSlope (hp n) x).hasDerivWithinAt⟩
  have hc (n : ℕ) (_ : 0 < n) : ContinuousOn (regularizedDerivative (u n)) (Icc a b) := by
    have h := hp n
    unfold regularizedDerivative
    fun_prop (disch := intros; positivity)
  obtain ⟨hf,hd'⟩ := theorem_3_7_1 hd hc hg hm (hv 0)
  have he (x : ℝ) (hx : x ∈ Icc a b) : AnchoredPrimitive a 0 0 g x = x :=
    proposition_1_1_20 example_1_1_4
      (exercise_3_2_2_a example_1_1_4 hf ⟨x,hx⟩) (hv x)
  have same : HasDerivWithinAt (fun x : ℝ => x) (g 0) (Icc a b) 0 :=
    (hd' 0 hm).2.congr_of_mem (fun x hx => (he x hx).symm) hm
  have hg₁ : g 0 = 1 := (same.hasDerivAt (Icc_mem_nhds ha hb)).unique (hasDerivAt_id' 0)
  have hz : ConvergesIn RealDistance 1 (fun n => regularizedDerivative (u n) 0) 0 := by
    apply convergenceBridge.mpr
    simp [regularizedDerivative]
  have hg₀ := proposition_1_1_20 example_1_1_4
    (exercise_3_2_2_a example_1_1_4 hg ⟨0,hm⟩) hz
  exact zero_ne_one (hg₀.symm.trans hg₁)

abbrev RegularizedDerivativesAreNotUniform := @exercise_3_7_1_comparison

end

end Tao.Analysis2.Chapter03

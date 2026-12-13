import Abbott.UnderstandingAnalysis.Chapter07.Rectangles
import Abbott.UnderstandingAnalysis.Chapter07.Jumps
import Mathlib.Analysis.PSeries
import Mathlib.Order.SuccPred.IntervalSucc

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

open Real
open scoped Function
noncomputable def ripple (z : ℝ) := z^2 * cos (π / z^2)
theorem rippleSmooth (h : 0 < x) : ContDiffAt ℝ 1 ripple x := by
  unfold ripple
  fun_prop (disch := positivity)
theorem rippleDiff : Differentiable ℝ ripple := by
  intro z
  by_cases h : z = 0
  · subst z
    suffices HasDerivAt ripple 0 0 from this.differentiableAt
    rw [Chapter05.theorem_P156L012]
    refine squeeze_zero_norm' ?_ (show Tendsto (fun z : ℝ => |z|) (𝓝[≠] 0) (𝓝 0) by
      simpa using (continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ)))
    filter_upwards [self_mem_nhdsWithin] with z hz
    have e : z ≠ 0 := hz
    rw [show ripple 0 = 0 by simp [ripple],sub_zero,sub_zero,ripple,
      show z^2 * cos (π / z^2) / z = z * cos (π / z^2) by field_simp,
      Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  unfold ripple
  fun_prop (disch := positivity)
theorem rippleSegment (l : 0 < a) (r : a < b) :
    HasRiemannIntegral (deriv ripple) a b (ripple b-ripple a) := by
  have k : ContinuousOn (deriv ripple) (Icc a b) := by
    intro z hz
    exact ((rippleSmooth (l.trans_le hz.1)).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  exact theorem_8_27 (theorem_7_2_9 r k) (fun z _ => (rippleDiff z).hasDerivAt.hasDerivWithinAt)
noncomputable def node (i : ℕ) := √(width i)
theorem nodePos (i : ℕ) : 0 < node i := Real.sqrt_pos.mpr (widthBounds i).1
theorem nodeAnti : StrictAnti node := by
  intro i j h
  apply Real.sqrt_lt_sqrt (widthBounds j).1.le
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right h 1)
theorem rippleNode (i : ℕ) : ripple (node i) = width i * (-1)^(i+1) := by
  rw [ripple,node,Real.sq_sqrt (widthBounds i).1.le,
    show π / width i = ((i+1:ℕ):ℝ) * π by unfold width; push_cast; field_simp,
    cos_nat_mul_pi]

theorem theorem_P257L010 : Differentiable ℝ ripple ∧
    (∀ a ∈ Ioo (0:ℝ) 1, RiemannIntegrable (deriv ripple) a 1) ∧
    Tendsto (fun a => ∫ z in a..(1:ℝ), deriv ripple z) (𝓝[>] 0) (𝓝 (ripple 1-ripple 0)) ∧
    ¬ IntegrableOn (deriv ripple) (Ioc 0 1) := by
  refine ⟨rippleDiff,fun _ h => ⟨_,rippleSegment h.1 h.2⟩,?_,?_⟩
  · apply (tendsto_const_nhds.sub ((rippleDiff.continuous.tendsto 0).mono_left
      nhdsWithin_le_nhds)).congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
    exact (theorem_8_17_value (rippleSegment hz.1 hz.2)).2
  intro h
  let S (i : ℕ) := Ioc (node (i+1)) (node i)
  have d : Pairwise (Disjoint on S) := nodeAnti.antitone.pairwise_disjoint_on_Ioc_succ
  have w : (⋃ i, S i) ⊆ Ioc (0:ℝ) 1 := by
    apply iUnion_subset
    intro i z hz
    exact ⟨(nodePos _).trans hz.1,hz.2.trans ((nodeAnti.antitone (Nat.zero_le i)).trans
      (by simp [node,width]))⟩
  have t := (hasSum_integral_iUnion (s := S) (fun _ => measurableSet_Ioc) d
    (h.mono_set w)).summable.norm
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le (fun i => by positivity) _ t
  intro i
  have k := nodeAnti (Nat.lt_succ_self i)
  have e := (theorem_8_17_value (rippleSegment (nodePos _) k)).2
  rw [intervalIntegral.integral_of_le k.le] at e
  unfold S
  rw [← e,rippleNode,rippleNode,pow_succ (-1:ℝ) (i+1),
    show width i * (-1)^(i+1) - width (i+1) * ((-1)^(i+1)*(-1)) =
      (width i + width (i+1)) * (-1)^(i+1) by ring,Real.norm_eq_abs,abs_mul,abs_pow,
      abs_neg,abs_one,one_pow,mul_one]
  push_cast
  exact (le_add_of_nonneg_right (widthBounds (i+1)).1.le (a := width i)).trans (le_abs_self _)
abbrev ImproperWithoutLebesgue := @theorem_P257L010

end Abbott.UnderstandingAnalysis.Chapter07

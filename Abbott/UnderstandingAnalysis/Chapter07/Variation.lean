import Abbott.UnderstandingAnalysis.Chapter07.Fundamental
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannExamples
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

noncomputable def variationSum (F : ℝ → ℝ) (n : ℕ) (p : ℕ → ℝ) :=
  ∑ i ∈ Finset.range n, |F (p (i+1))-F (p i)|

theorem exercise_7_5_9_a (h : ContinuousOn f (Icc a b)) (k : ∀ z ∈ Icc a b, HasDerivWithinAt F (f z) (Icc a b) z)
    (s : IntervalPartition a b n p) : variationSum F n p ≤ ∫ z in a..b, |f z| := by
  have u (i) (hi : i < n) := theorem_7_2_9 (s.2.2.2 i hi) (h.mono (cellSubset s hi))
  have t := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := n)
    (fun i hi => (riemannFacts (theorem_8_25 (u i hi)).1).2.2)
  rw [s.2.1,s.2.2.1] at t
  rw [← t]
  apply Finset.sum_le_sum
  intro i hi
  have r := Finset.mem_range.mp hi
  have v := cellSubset s r
  rw [← theorem_7_5_1_i (u i r) (F := F) (fun z hz => (k z (v hz)).mono v)]
  exact (theorem_8_25 (u i r)).2
abbrev VariationUpper := @exercise_7_5_9_a

theorem exercise_7_5_9_b (r : a < b) (h : ContinuousOn f (Icc a b))
    (k : ∀ z ∈ Icc a b, HasDerivWithinAt F (f z) (Icc a b) z) :
    IsLUB (PartitionSumValues (variationSum F) a b) (∫ z in a..b, |f z|) := by
  constructor
  · rintro _ ⟨m,q,s,rfl⟩; exact exercise_7_5_9_a h k s
  intro y hy
  by_contra! w
  obtain ⟨δ,d,u⟩ := (continuous_hasRiemannIntegral r h.abs).2 _ (sub_pos.mpr w)
  obtain ⟨m,q,s,t⟩ := Bruckner.ElementaryRealAnalysis.Chapter05.p344_l24 r d
  have l (i : ℕ) (hi : i < m) : ∃ z ∈ Icc (q i) (q (i+1)),
      (q (i+1)-q i) * |f z| = |F (q (i+1))-F (q i)| := by
    have v := cellSubset s hi
    have j := s.2.2.2 i hi
    obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope F f j
      (fun z hz => (k z (v hz)).continuousWithinAt.mono v)
      (fun z hz => ((k z (v (Ioo_subset_Icc_self hz))).mono v).hasDerivAt (Icc_mem_nhds hz.1 hz.2))
    refine ⟨z,Ioo_subset_Icc_self hz,?_⟩
    have b := (eq_div_iff (sub_ne_zero.mpr j.ne')).mp e
    rw [← b,abs_mul,abs_of_pos (sub_pos.mpr j),mul_comm]
  obtain ⟨v,hv,e⟩ := p533_l34 (n := m) (x := q)
    (fun i z => (q (i+1)-q i) * |f z| = |F (q (i+1))-F (q i)|) l
  have z := (abs_lt.mp (u m q v s t hv)).1
  have j : TaggedSum (fun z => |f z|) m q v = variationSum F m q :=
    Finset.sum_congr rfl fun i hi => e i (Finset.mem_range.mp hi)
  have b := hy (show variationSum F m q ∈ PartitionSumValues (variationSum F) a b from ⟨m,q,s,rfl⟩)
  linarith
abbrev VariationIntegral := @exercise_7_5_9_b

theorem exercise_7_5_10_a (r : c < d) (h : ContinuousOn f (Icc c d)) (s : MapsTo G (Icc a b) (Icc c d))
    (k : ∀ z ∈ Icc a b, HasDerivWithinAt G (g z) (Icc a b) z) :
    ∃ H : ℝ → ℝ, (∀ y ∈ Icc c d, HasDerivWithinAt H (f y) (Icc c d) y) ∧
      ∀ z ∈ Icc a b, HasDerivWithinAt (H ∘ G) (f (G z)*g z) (Icc a b) z := by
  obtain ⟨H,v⟩ := exercise_7_5_2_b r h
  exact ⟨H,v,fun z hz => (v _ (s hz)).comp z (k z hz) s⟩
abbrev ChainPrimitive := @exercise_7_5_10_a

theorem exercise_7_5_10_b (r : a < b) (h : ContinuousOn f (G '' Icc a b)) (p : ContinuousOn g (Icc a b))
    (k : ∀ z ∈ Icc a b, HasDerivWithinAt G (g z) (Icc a b) z) :
    (∫ z in a..b, f (G z)*g z) = ∫ z in G a..G b, f z := by
  apply intervalIntegral.integral_comp_mul_deriv'' (f := G) (f' := g) (g := f)
  · rw [uIcc_of_le r.le]; exact fun z hz => (k z hz).continuousWithinAt
  · rw [min_eq_left r.le,max_eq_right r.le]
    intro z hz
    exact ((k z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)).hasDerivWithinAt
  · rwa [uIcc_of_le r.le]
  · rwa [uIcc_of_le r.le]
abbrev Substitution := @exercise_7_5_10_b

end Abbott.UnderstandingAnalysis.Chapter07

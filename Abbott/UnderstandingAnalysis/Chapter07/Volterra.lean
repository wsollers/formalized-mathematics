import Abbott.UnderstandingAnalysis.Chapter07.Composition
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

open Bruckner.ElementaryRealAnalysis.Chapter05 (RealCharacteristic)
open Bruckner.ElementaryRealAnalysis.Chapter06
open Bruckner.ElementaryRealAnalysis.Chapter07 Bruckner.ElementaryRealAnalysis.Chapter07.CantorDerivativeProof
open scoped Classical
variable {P : Set ℝ}
noncomputable def stage (D : CantorGapListing P) (n : ℕ) (z : ℝ) :=
  if ∃ i < n, z ∈ Ioo (D.a i) (D.b i) then cantorPatch D z else 0

theorem exercise_7_6_15_a (D : CantorGapListing P) (h : x ∈ P) :
    ∀ n, stage D n x = 0 := by
  intro n
  simp [stage,((Bruckner.ElementaryRealAnalysis.Chapter07.exercise_7_4_2_b D).1 x (Or.inl h)).1]
abbrev CantorValues := @exercise_7_6_15_a

theorem exercise_7_6_15_b (D : CantorGapListing P) (x : ℝ) :
    Tendsto (fun n => stage D n x) atTop (𝓝 (cantorPatch D x)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : ∃ i, x ∈ Ioo (D.a i) (D.b i)
  · obtain ⟨i,k⟩ := h
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (if_pos (show ∃ j < n, x ∈ Ioo (D.a j) (D.b j) from ⟨i,hn,k⟩)).symm
  filter_upwards with n
  rw [stage,if_neg (show ¬ ∃ i < n, x ∈ Ioo (D.a i) (D.b i) from fun ⟨i,_,k⟩ => h ⟨i,k⟩),cantorPatch,dif_neg h]
abbrev StabilizingWaves := @exercise_7_6_15_b

theorem exercise_7_6_16_a (D : CantorGapListing P) : Differentiable ℝ (cantorPatch D) :=
  (exercise_7_4_2_c D).2
abbrev GapDifferentiability := @exercise_7_6_16_a

theorem exercise_7_6_16_b (D : CantorGapListing P) (s : P ⊆ Icc 0 1) (h : x ∈ P) :
    (∀ y, |cantorPatch D y| ≤ (y-x)^2) ∧ HasDerivAt (cantorPatch D) 0 x :=
  ⟨((Bruckner.ElementaryRealAnalysis.Chapter07.exercise_7_4_2_b D).1 x (Or.inl h)).2,(exercise_7_4_2_d D s x h).1⟩
abbrev FlatOnCantor := @exercise_7_6_16_b

theorem exercise_7_6_16_c (D : CantorGapListing P) (k : IsRealCantorSet P) (s : P ⊆ Icc 0 1) :
    P ⊆ Chapter06.badSet (deriv (cantorPatch D)) (Icc 0 1) :=
  fun x hx => ⟨s hx,(exercise_7_4_2_e D k s x hx).2⟩
abbrev DerivativeDiscontinuities := @exercise_7_6_16_c

theorem waveSmooth (h : x ∈ Ioo a b) : ContDiffAt ℝ 1 (gapWave a b) x := by
  have t := sub_pos.mpr (h.1.trans h.2)
  have l := sub_pos.mpr h.1
  have u := sub_pos.mpr h.2
  change ContDiffAt ℝ 1 (fun z => ((b-a)*((z-a)*(b-z)))^2 *
    Real.sin (1/((b-a)*((z-a)*(b-z))))/(1+2*((b-a)*((z-a)*(b-z))))/(b-a)^2) x
  fun_prop (disch := positivity)

theorem exercise_7_6_17 (D : CantorGapListing cantorSet) : RiemannIntegrable (deriv (cantorPatch D)) 0 1 := by
  obtain ⟨s,⟨k,p⟩,r,_⟩ := p385_l15
  have t : IsRealCantorSet cantorSet := ⟨k,isCompact_Icc.isBounded.subset s,p,r⟩
  apply (theorem_7_6_5 zero_lt_one ⟨1,fun z _ => (p606_l32 D t s).2.1 z⟩).mpr
  apply measure_mono_null _ (measure_union_null exercise_7_6_4
    ((show Set.Finite ({0,1} : Set ℝ) by simp).countable.measure_zero volume))
  intro z hz
  by_contra h
  have u : z ∈ Ioo (0:ℝ) 1 \ cantorSet :=
    ⟨⟨lt_of_le_of_ne hz.1.1 (fun e => h (Or.inr (Or.inl e.symm))),
      lt_of_le_of_ne hz.1.2 (fun e => h (Or.inr (Or.inr e)))⟩,fun e => h (Or.inl e)⟩
  rw [D.cover] at u
  obtain ⟨n,hn⟩ := mem_iUnion.mp u
  have v : cantorPatch D =ᶠ[𝓝 z] gapWave (D.a n) (D.b n) :=
    eventually_of_mem (Ioo_mem_nhds hn.1 hn.2) fun _ hy => ((Bruckner.ElementaryRealAnalysis.Chapter07.exercise_7_4_2_b D).2 n).1 hy
  have w := (waveSmooth hn).congr_of_eventuallyEq v
  exact hz.2 (w.derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
abbrev OrdinaryCantorDerivative := @exercise_7_6_17

theorem exercise_7_6_18 : Tendsto (fun n => 1 - ∑ i ∈ Finset.range n, (2:ℝ)^i/3^(i+2)) atTop (𝓝 (2/3:ℝ)) := by
  have k := ((hasSum_geometric_of_abs_lt_one (by norm_num : |(2/3:ℝ)| < 1)).div_const 9).tendsto_sum_nat
  convert! (tendsto_const_nhds (x := (1:ℝ))).sub k using 1
  · ext n; congr 1; apply Finset.sum_congr rfl; intro i _
    rw [div_pow,pow_add]; ring
  · norm_num
abbrev RemainingLength := @exercise_7_6_18

theorem theorem_P255L012 : ∃ F : ℝ → ℝ, Differentiable ℝ F ∧ (∀ x, |deriv F x| ≤ 1) ∧
    ¬ RiemannIntegrable (deriv F) 0 1 := by
  obtain ⟨g,_,d,h,k⟩ := exercise_8_7_9_d
  exact ⟨g,d,h,k⟩
abbrev NonintegrableDerivative := @theorem_P255L012

theorem exercise_7_6_19 : ∃ f g : ℝ → ℝ, Continuous g ∧ RiemannIntegrable f (-1) 1 ∧
    MapsTo g (Icc 0 1) (Icc (-1) 1) ∧ ¬ RiemannIntegrable (f ∘ g) 0 1 := by
  obtain ⟨S,_,k,s,v,_⟩ := p606_l04
  let g := fun z => min (1:ℝ) (Metric.infDist z S)
  let f := RealCharacteristic ({0} : Set ℝ)
  have e (z : ℝ) : g z = 0 ↔ z ∈ S := by
    rw [k.2.2.1.closed.mem_iff_infDist_zero k.1]
    unfold g
    rcases le_total 1 (Metric.infDist z S) with h|h
    · rw [min_eq_left h]; constructor <;> intro <;> linarith
    rw [min_eq_right h]
  refine ⟨f,g,continuous_const.min (Metric.continuous_infDist_pt S),⟨_,charRI (by simp) (by norm_num)⟩,
    fun z _ => ⟨le_min (by norm_num) ((by norm_num : (-1:ℝ) ≤ 0).trans Metric.infDist_nonneg),min_le_left _ _⟩,?_⟩
  intro h
  have q : volume S = 0 := by
    apply measure_mono_null _ (measure_union_null (badNull h)
      ((show Set.Finite ({0,1} : Set ℝ) by simp).countable.measure_zero volume))
    intro z hz
    rcases (s hz).1.eq_or_lt with p|p
    · exact Or.inr (Or.inl p.symm)
    rcases (s hz).2.eq_or_lt with t|t
    · exact Or.inr (Or.inr t)
    refine Or.inl ⟨s hz,fun r => ?_⟩
    have u := r.continuousAt (Icc_mem_nhds p t)
    have w : closure S ∈ 𝓝 z := by
      have j : (f ∘ g) z = 1 := by simp [f,(e z).mpr hz]
      filter_upwards [u.eventually (lt_mem_nhds (by rw [j]; norm_num : 0 < (f ∘ g) z))] with y hy
      apply subset_closure
      by_contra m
      exact hy.ne (show (f ∘ g) y = 0 by simp [f,mt (e y).mp m]).symm
    have j := mem_interior_iff_mem_nhds.mpr w
    rw [show interior (closure S) = ∅ from k.2.2.2] at j
    exact j
  norm_num [Measure.real,q] at v
abbrev ContinuousInnerFailure := @exercise_7_6_19

end Abbott.UnderstandingAnalysis.Chapter07

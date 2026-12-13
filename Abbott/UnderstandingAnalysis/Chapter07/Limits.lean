import Abbott.UnderstandingAnalysis.Chapter07.Darboux
import Abbott.UnderstandingAnalysis.Chapter06.Inheritance

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

open Bruckner.ElementaryRealAnalysis.Chapter06
variable {u : ℕ → ℝ → ℝ}

theorem theorem_7_6_5 (hab : a < b) (h : GloballyBoundedOn f (Icc a b)) :
    RiemannIntegrable f a b ↔ volume (Chapter06.badSet f (Icc a b)) = 0 := by
  rw [theorem_8_17 hab, and_iff_right h,definition_6_30_iff]; rfl
abbrev LebesgueCriterion := @theorem_7_6_5

theorem badNull (h : RiemannIntegrable f a b) : volume (Chapter06.badSet f (Icc a b)) = 0 :=
  (theorem_7_6_5 (riemannFacts h).1 (riemannFacts h).2.1).mp h
theorem restrictRI (h : RiemannIntegrable f a b) (k : c < d) (s : Icc c d ⊆ Icc a b) :
    RiemannIntegrable f c d := by
  obtain ⟨M,r⟩ := (riemannFacts h).2.1
  apply (theorem_7_6_5 k ⟨M,fun z hz => r z (s hz)⟩).mpr
  apply measure_mono_null _ (badNull h)
  intro z hz
  exact ⟨s hz.1,fun w => hz.2 (w.mono s)⟩

theorem exercise_7_2_5 (h : ∀ i, RiemannIntegrable (u i) a b) (t : TendstoUniformlyOn u f atTop (Icc a b)) :
    RiemannIntegrable f a b := by
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp t 1 zero_lt_one).exists
  obtain ⟨r,⟨K,k⟩,_⟩ := riemannFacts (h i)
  have hb : GloballyBoundedOn f (Icc a b) := by
    refine ⟨K+1,fun z hz => ?_⟩
    have v := hi z hz
    rw [Real.dist_eq] at v
    exact abs_le.mpr ⟨by linarith [(abs_lt.mp v).1,(abs_le.mp (k z hz)).1],
      by linarith [(abs_lt.mp v).2,(abs_le.mp (k z hz)).2]⟩
  apply (theorem_7_6_5 r hb).mpr
  apply measure_mono_null _ (measure_iUnion_null fun i => badNull (h i))
  intro z hz
  obtain ⟨j,hj⟩ := (Chapter06.persists t hz).exists
  exact mem_iUnion.mpr ⟨j,hj⟩
abbrev UniformClosure := @exercise_7_2_5

theorem theorem_7_4_4 (h : ∀ i, RiemannIntegrable (u i) a b) (t : TendstoUniformlyOn u f atTop (Icc a b)) :
    RiemannIntegrable f a b ∧ Tendsto (fun i => ∫ z in a..b, u i z) atTop (𝓝 (∫ z in a..b, f z)) := by
  have s := exercise_7_2_5 h t
  obtain ⟨r,_,v⟩ := riemannFacts s
  refine ⟨s,Metric.tendsto_nhds.mpr fun e he => ?_⟩
  have k := sub_pos.mpr r
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp t (e/2/(b-a)) (by positivity)] with i hi
  rw [dist_comm,Real.dist_eq,← intervalIntegral.integral_sub v (riemannFacts (h i)).2.2,← Real.norm_eq_abs]
  apply lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := e/2/(b-a)) ?_) ?_
  · intro z hz
    rw [uIoc_of_le r.le] at hz
    simpa [Real.dist_eq] using (hi z (Ioc_subset_Icc_self hz)).le
  rw [abs_of_pos k,div_mul_cancel₀ _ k.ne']; linarith
abbrev IntegralLimit := @theorem_7_4_4

theorem theorem_7_4_1 (hc : c ∈ Ioo a b) :
    (RiemannIntegrable f a b ↔ RiemannIntegrable f a c ∧ RiemannIntegrable f c b) ∧
    (RiemannIntegrable f a b → (∫ z in a..b, f z) = (∫ z in a..c, f z)+(∫ z in c..b, f z)) := by
  have k (h : RiemannIntegrable f a b) := And.intro
    (restrictRI h hc.1 (Icc_subset_Icc_right hc.2.le))
    (restrictRI h hc.2 (Icc_subset_Icc_left hc.1.le))
  exact ⟨⟨k,fun h => (theorem_8_22 h.1 h.2).1⟩,fun h => (theorem_8_22 (k h).1 (k h).2).2.symm⟩
abbrev AdjacentIntervals := @theorem_7_4_1

theorem theorem_7_3_2 (hab : a < b) (hb : GloballyBoundedOn f (Icc a b))
    (h : (∀ z ∈ Ioo a b, RiemannIntegrable f z b) ∨
      (∀ z ∈ Ioo a b, RiemannIntegrable f a z)) : RiemannIntegrable f a b := by
  apply (theorem_7_6_5 hab hb).mpr
  let S := {r : ℚ // (r:ℝ) ∈ Ioo a b}
  let D (r : S) := Chapter06.badSet f (Icc (r.val:ℝ) b)
  let E (r : S) := Chapter06.badSet f (Icc a (r.val:ℝ))
  rcases h with h|h
  · apply measure_mono_null _ (measure_union_null (measure_singleton a : volume {a} = 0)
      (measure_iUnion_null (fun r : S => show volume (D r) = 0 from badNull (h _ r.property))))
    intro z hz
    rcases hz.1.1.eq_or_lt with v|v
    · exact Or.inl v.symm
    obtain ⟨r,u,w⟩ := exists_rat_btwn v
    refine Or.inr (mem_iUnion.mpr ⟨⟨r,u,w.trans_le hz.1.2⟩,⟨w.le,hz.1.2⟩,fun k => hz.2 ?_⟩)
    apply k.mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds w)] with y hy t
    exact ⟨t.le,hy.2⟩
  apply measure_mono_null _ (measure_union_null (measure_singleton b : volume {b} = 0)
    (measure_iUnion_null (fun r : S => show volume (E r) = 0 from badNull (h _ r.property))))
  intro z hz
  rcases hz.1.2.eq_or_lt with v|v
  · exact Or.inl v
  obtain ⟨r,u,w⟩ := exists_rat_btwn v
  refine Or.inr (mem_iUnion.mpr ⟨⟨r,hz.1.1.trans_lt u,w⟩,⟨hz.1.1,u.le⟩,fun k => hz.2 ?_⟩)
  apply k.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds u)] with y hy t
  exact ⟨hy.1,t.le⟩
abbrev EndpointExtension := @theorem_7_3_2

end Abbott.UnderstandingAnalysis.Chapter07

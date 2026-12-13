import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteImproperRoots
import Bruckner.ElementaryRealAnalysis.Chapter08.CauchyPropertiesFTC
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exercise 8.4.8, Properties 8.8–8.9. The primitive extends continuously
to the singular endpoint but need not have a finite derivative there. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

variable {a b I : ℝ} {f : ℝ → ℝ}

def exercise_8_4_8_indefinite (f : ℝ → ℝ) (a b I x : ℝ) : ℝ :=
  if x = a then 0 else I - ∫ t in x..b, f t

abbrev ImproperPrimitive := exercise_8_4_8_indefinite

theorem exercise_8_4_8_values (h : HasCauchyLeftImproper f a b I) :
    ImproperPrimitive f a b I a = 0 ∧
    ∀ x ∈ Ioc a b, HasCauchyLeftImproper f a x (ImproperPrimitive f a b I x) := by
  refine ⟨if_pos rfl, fun x hx => ?_⟩
  rw [ImproperPrimitive, exercise_8_4_8_indefinite, if_neg hx.1.ne']
  rcases hx.2.eq_or_lt with rfl | hxb
  · simpa only [intervalIntegral.integral_same, sub_zero] using h
  · exact (exercise_8_4_8_add h ⟨hx.1, hxb⟩).1

abbrev ValuesOfTheImproperPrimitive := @exercise_8_4_8_values

theorem exercise_8_4_8_derivative (h : HasCauchyLeftImproper f a b I)
    {x : ℝ} (hx : x ∈ Ioc a b) :
    HasDerivWithinAt (ImproperPrimitive f a b I) (f x) (Icc a b) x := by
  obtain ⟨z, haz, hzx⟩ := exists_between hx.1
  have hzb := hzx.trans_le hx.2
  have hc : ContinuousOn f (Icc z b) := (leftTruncation h.1 ⟨haz, hzb⟩).1
  have hd := (theorem_8_8 hzb hc x ⟨hzx.le, hx.2⟩).const_add (I - ∫ t in z..b, f t)
  have he : ∀ y ∈ Icc z b, ImproperPrimitive f a b I y =
      (I - ∫ t in z..b, f t) + IndefiniteIntegral f z y := by
    intro y hy
    have hay := haz.trans_le hy.1
    rw [ImproperPrimitive, exercise_8_4_8_indefinite, if_neg hay.ne',
      IndefiniteIntegral, p521_l44]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (leftPiece h.1 haz hy.1 hy.2) (leftPiece h.1 hay hy.2 le_rfl)]
  apply (hd.congr_of_mem he ⟨hzx.le, hx.2⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hzx)]
    with y hy hy'
  exact ⟨le_of_lt hy', hy.2⟩

abbrev ImproperPrimitiveDerivativeAtRegularPoints := @exercise_8_4_8_derivative

theorem exercise_8_4_8 (h : HasCauchyLeftImproper f a b I) :
    ContinuousOn (ImproperPrimitive f a b I) (Icc a b) ∧
      ∀ x ∈ Ioc a b, HasDerivWithinAt (ImproperPrimitive f a b I) (f x) (Icc a b) x := by
  refine ⟨?_, fun _ hx => exercise_8_4_8_derivative h hx⟩
  intro x hx
  rcases hx.1.eq_or_lt with hax | hax
  · subst x
    apply continuousWithinAt_sdiff_self.mp
    rw [Icc_sdiff_left]
    change Tendsto _ _ (𝓝 (ImproperPrimitive f a b I a))
    rw [(exercise_8_4_8_values h).1]
    have ht : Tendsto (fun t => I - ∫ u in t..b, f u) (𝓝[>] a) (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := I)).sub h.2.2
    apply (ht.mono_left (nhdsWithin_mono a Ioc_subset_Ioi_self)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (if_neg ht'.1.ne').symm
  · exact (exercise_8_4_8_derivative h ⟨hax, hx.2⟩).continuousWithinAt

abbrev FundamentalTheoremForTheImproperPrimitive := @exercise_8_4_8

theorem exercise_8_4_8_endpoint :
    (∀ t : ℝ, 0 < t → HasCauchyLeftImproper InverseSquareRoot 0 t (2 * Real.sqrt t)) ∧
    ¬ DifferentiableWithinAt ℝ (fun t => 2 * Real.sqrt t) (Ioi 0) 0 := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun t => 2 * Real.sqrt t) (InverseSquareRoot x) x := by
    have hs := (Real.sqrt_pos.2 hx).ne'
    convert! (Real.hasDerivAt_sqrt hx.ne').const_mul (2 : ℝ) using 1
    unfold InverseSquareRoot p525_l16
    field_simp [hs] <;> ring
  constructor
  · intro t ht
    have hc : ContinuousOn (fun t => 2 * Real.sqrt t) (Ioc 0 t) :=
      continuousOn_const.mul continuousOn_id.sqrt
    have hL : Tendsto (fun t => 2 * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.mul_def] using ((continuous_const.mul Real.continuous_sqrt :
        Continuous (fun x => 2 * Real.sqrt x)).tendsto 0).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hf : ContinuousOn InverseSquareRoot (Ioc 0 t) :=
      continuousOn_const.div continuousOn_id.sqrt (fun x hx => (Real.sqrt_pos.2 hx.1).ne')
    simpa only [sub_zero] using exercise_8_4_8_primitive ht hf hc (fun x hx => hd x hx.1) hL
  · apply not_differentiableWithinAt_of_deriv_tendsto_atTop_Ioi
    apply rootBlowsUp.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hd x hx).deriv.symm

abbrev RootPrimitiveFailsAtTheSingularEndpoint := exercise_8_4_8_endpoint

end

end Bruckner.ElementaryRealAnalysis.Chapter08

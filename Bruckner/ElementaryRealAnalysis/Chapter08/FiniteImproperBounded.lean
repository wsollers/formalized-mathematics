import Bruckner.ElementaryRealAnalysis.Chapter04.Points
import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteImproper
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannSufficiency
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §8.4. For discontinuous functions "the first method" here means its
tagged-sum test, not the continuity clause of Definition 8.2. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Filter MeasureTheory
open scoped Topology

variable {a b : ℝ} {f : ℝ → ℝ}

def p525_l10 (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  let D := {x ∈ S | ¬ ContinuousWithinAt f S x}
  ∀ x ∈ D, x ∈ D \ derivedSet D

abbrev HasOnlyIsolatedDiscontinuities := p525_l10

theorem p525_l13 (hab : a < b) (hb : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M)
    (hd : {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}.Finite) :
    IntervalIntegrable f volume a b ∧ HasRiemannIntegral f a b (∫ x in a..b, f x) :=
  bounded_ae_hasRiemannIntegral hab hb
    ((Chapter06.definition_6_30_iff _).mpr (hd.countable.measure_zero volume))

abbrev TaggedIntegralWithFinitelyManyDiscontinuities := @p525_l13

private theorem boundedEndpoint (hab : a < b) (hf : ContinuousOn f (Ioc a b))
    (hb : ∃ M : ℝ, ∀ x ∈ Ioc a b, |f x| ≤ M) :
    HasCauchyLeftImproper f a b (∫ x in a..b, f x) ∧
    HasRiemannIntegral f a b (∫ x in a..b, f x) := by
  obtain ⟨M, hM⟩ := hb
  have hbound : ∀ x ∈ Icc a b, |f x| ≤ max |f a| M := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hax
    · exact le_max_left _ _
    · exact (hM x ⟨hax, hx.2⟩).trans (le_max_right _ _)
  have hd : {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x} ⊆ {a} := by
    rintro x ⟨hx, hn⟩
    rcases hx.1.eq_or_lt with rfl | hax
    · exact rfl
    · exfalso
      apply hn
      apply (hf x ⟨hax, hx.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hax)]
        with y hy hy'
      exact ⟨hy', hy.2⟩
  obtain ⟨hi, hri⟩ := p525_l13 hab ⟨_, hbound⟩ ((finite_singleton a).subset hd)
  have hi' : IntegrableOn f (uIcc a b) volume := by
    rw [uIcc_of_le hab.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hi
  have hc := intervalIntegral.continuousOn_primitive_interval_left hi'
  rw [uIcc_of_le hab.le] at hc
  refine ⟨⟨hf, hab, (hc a (left_mem_Icc.mpr hab.le)).tendsto.mono_left ?_⟩, hri⟩
  exact nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)

theorem exercise_8_4_6 (hab : a < b) (hf : ContinuousOn f (Ioc a b))
    (hb : ∃ M : ℝ, ∀ x ∈ Ioc a b, |f x| ≤ M) :
    ∃ I, HasCauchyLeftImproper f a b I ∧ HasRiemannIntegral f a b I ∧
      ∀ y : ℝ, HasCauchyLeftImproper (Function.update f a y) a b I ∧
        HasRiemannIntegral (Function.update f a y) a b I := by
  have h := boundedEndpoint hab hf hb
  refine ⟨_, h.1, h.2, fun y => ?_⟩
  have he : EqOn (Function.update f a y) f (Ioc a b) :=
    fun _ hx => Function.update_of_ne hx.1.ne' _ _
  obtain ⟨M, hM⟩ := hb
  have h' := boundedEndpoint hab (hf.congr he) ⟨M, fun x hx => by rw [he hx]; exact hM x hx⟩
  rwa [intervalIntegral.integral_congr_Ioo_of_le hab.le
    (he.mono Ioo_subset_Ioc_self)] at h'

abbrev BoundedEndpointIntegralIgnoresTheAssignedValue := @exercise_8_4_6

end Bruckner.ElementaryRealAnalysis.Chapter08

import Abbott.UnderstandingAnalysis.Chapter07.Limits
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

theorem powerPreservesNull {s : Set ℝ} (h : volume s = 0) (hn : n ≠ 0) :
    volume {z ∈ Icc (0:ℝ) 1 | z^n ∈ s} = 0 := by
  let D := Ioi (0:ℝ) ∩ (fun z : ℝ => z^n) ⁻¹' toMeasurable volume s
  have md : MeasurableSet D :=
    measurableSet_Ioi.inter ((show Measurable (fun z : ℝ => z^n) by fun_prop) (measurableSet_toMeasurable _ _))
  have r := lintegral_deriv_eq_volume_image_of_monotoneOn md
    (fun z _ => (hasDerivAt_pow n z).hasDerivWithinAt)
    (fun u hu v _ huv => pow_le_pow_left₀ (le_of_lt hu.1) huv n)
  have e : volume ((fun z : ℝ => z^n) '' D) = 0 :=
    measure_mono_null (image_subset_iff.mpr inter_subset_right) (by rw [measure_toMeasurable,h])
  rw [e,lintegral_eq_zero_iff (by fun_prop)] at r
  have k : ∀ᵐ z ∂volume, z ∉ D := by
    filter_upwards [(ae_restrict_iff' md).mp r] with z hz
    intro hd
    have w : 0 < z := hd.1
    have t : (0:ℝ) < (n:ℝ)*z^(n-1) := by positivity
    exact (ENNReal.ofReal_pos.mpr t).ne' (hz hd)
  apply measure_mono_null _ (measure_union_null (measure_singleton (μ := volume) (0:ℝ))
    (show volume D = 0 by simpa [ae_iff] using k))
  intro z hz
  rcases hz.1.1.eq_or_lt with e|t
  · exact Or.inl e.symm
  exact Or.inr ⟨t,subset_toMeasurable volume s hz.2⟩
theorem powerMaps (i : ℕ) : MapsTo (fun z : ℝ => z^i) (Icc 0 1) (Icc 0 1) :=
  fun _ hz => ⟨pow_nonneg hz.1 _,pow_le_one₀ hz.1 hz.2⟩
theorem powerRI (h : RiemannIntegrable g 0 1) (i : ℕ) :
    RiemannIntegrable (fun z => g (z^i)) 0 1 := by
  by_cases hi : i = 0
  · subst i; simp only [pow_zero]; exact theorem_7_2_9 zero_lt_one continuousOn_const
  obtain ⟨M,t⟩ := (riemannFacts h).2.1
  apply (theorem_7_6_5 zero_lt_one ⟨M,fun z hz => t _ (powerMaps i hz)⟩).mpr
  apply measure_mono_null _ (powerPreservesNull (badNull h) hi)
  intro z hz
  exact ⟨hz.1,powerMaps i hz.1,fun c => hz.2 (c.comp (f := fun z : ℝ => z^i) (show ContinuousWithinAt (fun z : ℝ => z^i) (Icc 0 1) z by fun_prop)
    (powerMaps i))⟩

theorem exercise_7_4_9 {u : ℕ → ℝ → ℝ} (h : ∀ i, RiemannIntegrable (u i) 0 1)
    (w : ∀ i, ∀ z ∈ Icc (0:ℝ) 1, |u i z| ≤ M)
    (t : ∀ z ∈ Ioo (0:ℝ) 1, Tendsto (fun i => u i z) atTop (𝓝 (g z))) :
    Tendsto (fun i => ∫ z in (0:ℝ)..1, u i z) atTop (𝓝 (∫ z in (0:ℝ)..1, g z)) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun i => (riemannFacts (h i)).2.2.1.aestronglyMeasurable) (integrableOn_const (by simp))
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact (Real.norm_eq_abs _).trans_le (w i z ⟨hz.1.le,hz.2⟩)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ z : ℝ, z ≠ 1 by simp [ae_iff])] with z hz he
    exact t z ⟨hz.1,lt_of_le_of_ne hz.2 he⟩
abbrev BoundedConvergence := @exercise_7_4_9

theorem exercise_7_4_10 (h : RiemannIntegrable g 0 1) (c : ContinuousWithinAt g (Icc 0 1) 0) :
    Tendsto (fun i : ℕ => ∫ z in (0:ℝ)..1, g (z^i)) atTop (𝓝 (g 0)) := by
  obtain ⟨M,w⟩ := (riemannFacts h).2.1
  have l (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) : Tendsto (fun i : ℕ => g (z^i)) atTop (𝓝 (g 0)) :=
    c.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨
      (tendsto_pow_atTop_nhds_zero_of_lt_one hz.1.le hz.2),
      (Eventually.of_forall fun i => powerMaps i ⟨hz.1.le,hz.2.le⟩)⟩)
  simpa using exercise_7_4_9 (g := fun _ => g 0) (powerRI h)
    (fun i _ hz => w _ (powerMaps i hz)) l
abbrev PowerSubstitutionLimit := @exercise_7_4_10

end Abbott.UnderstandingAnalysis.Chapter07

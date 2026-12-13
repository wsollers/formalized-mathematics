import Bruckner.ElementaryRealAnalysis.Chapter10.PowerGerms
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! §10.7. The coefficients are indexed by ordered decompositions into
positive parts. The inner constant is the center of the outer series,
not one of the factors in the coefficient sum. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set FormalMultilinearSeries
open scoped Topology

variable {a b : ℕ → ℝ} {x₀ : ℝ} {f g : ℝ → ℝ} {U V : Set ℝ}

/-- In the summand for `d`, the outer power is `d.length` and the
successive inner exponents are the parts of `d`, whose sum is `n`. -/
def substitutionCoeff (b a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d : Composition n, b d.length * ∏ i, a (d.blocksFun i)

private theorem substitutionCoeff_eq (b a : ℕ → ℝ) (n : ℕ) :
    ((ofScalars ℝ b).comp (ofScalars ℝ a)).coeff n = substitutionCoeff b a n := by
  change ((ofScalars ℝ b).comp (ofScalars ℝ a)) n 1 = _
  simp only [FormalMultilinearSeries.comp, sum_apply, compAlongComposition_apply,
    substitutionCoeff]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [apply_eq_prod_smul_coeff, coeff_ofScalars, smul_eq_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  change (ofScalars ℝ a).coeff (d.blocksFun i) = _
  exact coeff_ofScalars

theorem p650_l44 (hg : HasFPowerSeriesAt g (ofScalars ℝ a) x₀)
    (hf : HasFPowerSeriesAt f (ofScalars ℝ b) (g x₀)) :
    HasFPowerSeriesAt (f ∘ g) (ofScalars ℝ (substitutionCoeff b a)) x₀ := by
  rw [hasFPowerSeriesAt_iff']
  simpa only [coeff_ofScalars, substitutionCoeff_eq] using
    (hasFPowerSeriesAt_iff'.mp (hf.comp hg))

abbrev SubstituteAtTheInnerValue := @p650_l44

/-- Here `C = a 0`. The ball used for the conclusion stays in the inner
domain and its image stays in the outer domain. Both the regrouped series
and the unregrouped substitution are evaluated on this same ball. -/
theorem theorem_10_33 (hU : U ∈ 𝓝 x₀) (hV : V ∈ 𝓝 (a 0))
    (hg : RepresentsOn a x₀ g U) (hf : RepresentsOn b (a 0) f V) :
    g x₀ = a 0 ∧ 0 < SeriesRadius (substitutionCoeff b a) ∧
      ∃ r > 0, Metric.ball x₀ r ⊆ U ∧ MapsTo g (Metric.ball x₀ r) V ∧
        RepresentsOn (substitutionCoeff b a) x₀ (f ∘ g) (Metric.ball x₀ r) ∧
        ∀ x ∈ Metric.ball x₀ r,
          HasSum (fun j : ℕ => a (j + 1) * (x - x₀) ^ (j + 1)) (g x - a 0) ∧
          HasSum (fun k => b k * (∑' j : ℕ, a (j + 1) * (x - x₀) ^ (j + 1)) ^ k)
            (f (g x)) := by
  have hC : g x₀ = a 0 :=
    Chapter03.theorem_3_7 (hg _ (mem_of_mem_nhds hU)) (p616_l28 a x₀).1
  have hgi := substitutionInput hU hg
  have hfo := substitutionInput hV hf
  have hcomp := p650_l44 hgi (show HasFPowerSeriesAt f (ofScalars ℝ b) (g x₀) by
    rw [hC]; exact hfo)
  have ht : Tendsto g (𝓝 x₀) (𝓝 (a 0)) := hC ▸ hgi.continuousAt.tendsto
  have hnear := ((eventually_mem_set.mpr hU).and (ht.eventually (eventually_mem_set.mpr hV))).and
    ((substitutionSums hcomp).and ((substitutionSums hgi).and (ht.eventually (substitutionSums hfo))))
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨hC, hcomp.radius_pos, r, hr, fun x hx => (H x hx).1.1,
    fun x hx => (H x hx).1.2, fun x hx => (H x hx).2.1.tendsto_sum_nat, ?_⟩
  intro x hx
  obtain ⟨hi, ho⟩ := (H x hx).2.2
  have htail : HasSum (fun j : ℕ => a (j + 1) * (x - x₀) ^ (j + 1)) (g x - a 0) := by
    simpa only [Finset.sum_range_one, pow_zero, mul_one] using (hasSum_nat_add_iff' 1).mpr hi
  exact ⟨htail, by rw [htail.tsum_eq]; exact ho⟩

abbrev CompositionOfConvergentPowerSeries := @theorem_10_33

/-- Note 255. Apply the theorem at each point, with the outer Taylor
series centered at the value, not at the argument. -/
theorem note_255 (hg : AnalyticAt ℝ g x₀) (hf : AnalyticAt ℝ f (g x₀)) :
    AnalyticAt ℝ (f ∘ g) x₀ := by
  let a : ℕ → ℝ := fun n => iteratedDeriv n g x₀ / n.factorial
  have hC : a 0 = g x₀ := by simp [a]
  obtain ⟨r, hr, hi⟩ := substitutionInterval (a := a) hg.hasFPowerSeriesAt
  have houter : AnalyticAt ℝ f (a 0) := by rwa [hC]
  obtain ⟨s, hs, ho⟩ := substitutionInterval houter.hasFPowerSeriesAt
  obtain ⟨_, _, t, ht, _, _, hrep, _⟩ :=
    theorem_10_33 (Metric.ball_mem_nhds _ hr) (Metric.ball_mem_nhds _ hs) hi ho
  exact (substitutionInput (Metric.ball_mem_nhds _ ht) hrep).analyticAt

abbrev ApplyTheCompositionTheoremPointwise := @note_255

theorem exercise_10_7_1 {u v : ℝ} (hg : ∀ x ∈ Ioo u v, AnalyticAt ℝ g x)
    (hf : ∀ y ∈ Ioo u v, AnalyticAt ℝ f y) (hmap : MapsTo g (Ioo u v) (Ioo u v)) :
    ∀ x ∈ Ioo u v, AnalyticAt ℝ (f ∘ g) x :=
  fun x hx => note_255 (hg x hx) (hf _ (hmap hx))

abbrev AnalyticIntervalCompositionWithImageCondition := @exercise_10_7_1

end Bruckner.ElementaryRealAnalysis.Chapter10

import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Square
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Pointwise

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ENNReal NNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}
open scoped InnerProductSpace
local notation "Q" => definition_11_34
local notation "N" => definition_11_34_norm

theorem theorem_11_38 {a b : ℝ} {u : ℝ → ℂ}
    (h : MemLp u 2 (volume.restrict (Icc a b))) {ε : ℝ} (e : 0 < ε) :
    ∃ g : ℝ → ℂ, Continuous g ∧ MemLp g 2 (volume.restrict (Icc a b)) ∧
      N (volume.restrict (Icc a b)) (u - g) < ε := by
  obtain ⟨g,d,m⟩ := h.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
    (ENNReal.ofReal_pos.mpr (half_pos e)).ne'
  refine ⟨g,g.continuous,m,?_⟩
  rw [definition_11_34_norm_bridge (h.sub m),Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top d).trans_lt
    (by rw [ENNReal.toReal_ofReal (half_pos e).le];exact half_lt_self e)
noncomputable abbrev DenseContinuous := @theorem_11_38

theorem theorem_11_38_simple {v : ℕ → X → ℂ} (m : ∀ n, Measurable (v n))
    (z : Measurable f) (h : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (f x)))
    {b : X → ℝ} (i : Integrable b μ) (p : ∀ n x, ‖v n x - f x‖^2 ≤ b x) :
    Tendsto (fun n => N μ (v n - f)) atTop (𝓝 0) := by
  have t : Tendsto (fun n => ∫ x, ‖v n x - f x‖^2 ∂μ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence b _ i
    · intro n
      exact Eventually.of_forall fun x => by simpa using p n x
    · apply Eventually.of_forall
      intro x
      simpa using ((h x).sub (tendsto_const_nhds (x := f x))).norm.pow 2
    · exact fun n => (((m n).sub z).norm.pow_const 2).aestronglyMeasurable
  simpa only [integral_zero,Real.sqrt_zero] using! t.sqrt
noncomputable abbrev ApproximateMeasurable := @theorem_11_38_simple

theorem theorem_11_38_closed {ν : Measure ℝ} [IsFiniteMeasure ν]
    {K : Set ℝ} (c : IsClosed K) :
    ∃ g : ℕ → ℝ → ℂ, (∀ n, Continuous (g n)) ∧
      Tendsto (fun n => N ν (g n - K.indicator (fun _ => (1:ℂ)))) atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with rfl|p
  · exact ⟨fun _ _ => 0,fun _ => continuous_const,by
      simp [definition_11_34_norm,tendsto_const_nhds]⟩
  obtain ⟨v,m,r,t⟩ := helper_closed_sequence c p
  have a (n : ℕ) : Continuous (fun x => (v n x:ℂ)) := Complex.continuous_ofReal.comp (m n)
  refine ⟨fun n x => (v n x:ℂ),a,theorem_11_38_simple (fun n => (a n).measurable)
    (measurable_const.indicator c.measurableSet) ?_ (integrable_const 1) ?_⟩
  · intro x
    by_cases k : x ∈ K <;> simpa [k,Function.comp_def] using! (Complex.continuous_ofReal.tendsto _).comp (t x)
  · intro n x
    obtain ⟨l,u⟩ := r n x
    by_cases k : x ∈ K
    · rw [indicator_of_mem k,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,sq_abs]
      nlinarith
    · rw [indicator_of_notMem k,sub_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      nlinarith
noncomputable abbrev ApproximateClosed := @theorem_11_38_closed

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11

import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Indefinite
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
open scoped ENNReal Function
variable {X : Type*}
open scoped NNReal
variable [MeasurableSpace X] {μ : Measure X} {f g : X → EReal}

local notation "L" => definition_11_22_integrable
local notation "J" => definition_11_22
local notation "D" => definition_11_22_defined

theorem theorem_11_27 (m : Measurable f) (i : L μ g)
    (h : ∀ᵐ x ∂μ, max (f x) (-f x) ≤ g x) : L μ f := by
  refine ⟨m,ne_top_of_le_ne_top i.2.1 (lintegral_mono_ae ?_),
    ne_top_of_le_ne_top i.2.1 (lintegral_mono_ae ?_)⟩
  · filter_upwards [h] with x t
    exact EReal.toENNReal_le_toENNReal (max_le_iff.mp t).1
  · filter_upwards [h] with x t
    exact EReal.toENNReal_le_toENNReal (max_le_iff.mp t).2
noncomputable abbrev DominatedIntegrable := @theorem_11_27

variable {u : ℕ → X → ℝ≥0∞}

theorem theorem_11_28 (μ : Measure X) (m : ∀ n, Measurable (u n)) (h : Monotone u) :
    Tendsto (fun n => ∫⁻ x, u n x ∂μ) atTop (𝓝 (∫⁻ x, ⨆ n, u n x ∂μ)) := by
  rw [lintegral_iSup m h]
  exact tendsto_atTop_iSup fun _ _ a => lintegral_mono (h a)
noncomputable abbrev IncreasingConvergence := @theorem_11_28

theorem theorem_11_28_lower (μ : Measure X) (m : ∀ n, Measurable (u n)) (h : Monotone u)
    {s : X → ℝ≥0∞} (b : ∀ x, s x ≠ ∞) (l : ∀ x, s x ≤ ⨆ n, u n x)
    {c : ℝ≥0∞} (p : c < 1) :
    (Monotone fun n => {x | c*s x ≤ u n x}) ∧
    (⋃ n, {x | c*s x ≤ u n x}) = univ ∧
    (∫⁻ x, s x ∂μ) ≤ ⨆ n, ∫⁻ x, u n x ∂μ := by
  refine ⟨fun i j a x t => le_trans t (h a x),eq_univ_of_forall fun x => ?_,?_⟩
  · apply mem_iUnion.mpr
    by_cases e : s x = 0
    · exact ⟨0,by simp [e]⟩
    have r : c*s x < s x := by simpa [mul_comm] using ENNReal.mul_lt_mul_left e (b x) p
    obtain ⟨n,q⟩ := lt_iSup_iff.mp (r.trans_le (l x))
    exact ⟨n,q.le⟩
  · rw [← lintegral_iSup m h]
    exact lintegral_mono l
noncomputable abbrev SimpleLowerLimit := @theorem_11_28_lower

theorem theorem_11_29 (a : L μ f) (b : L μ g) :
    L μ (f + g) ∧ J μ (f + g) = J μ f + J μ g := by
  obtain ⟨m,v,i,p⟩ := definition_11_22_bridge.mp a
  obtain ⟨n,w,j,q⟩ := definition_11_22_bridge.mp b
  have e : f + g =ᵐ[μ] fun x => (↑((v+w) x) : EReal) := by
    filter_upwards [p,q] with x r s
    rw [Pi.add_apply,Pi.add_apply,r,s,EReal.coe_add]
  refine ⟨definition_11_22_bridge.mpr ⟨m.add n,_,i.add j,e⟩,?_⟩
  rw [helper_signed_real (i.add j) e,helper_signed_real i p,helper_signed_real j q,
    integral_add' i j,EReal.coe_add]
noncomputable abbrev AddIntegrals := @theorem_11_29

theorem theorem_11_30 (μ : Measure X) (m : ∀ n, Measurable (u n)) :
    (∫⁻ x, ∑' n, u n x ∂μ) = ∑' n, ∫⁻ x, u n x ∂μ :=
  lintegral_tsum fun n => (m n).aemeasurable
noncomputable abbrev IntegrateSeries := @theorem_11_30

theorem theorem_11_31 (μ : Measure X) (m : ∀ n, Measurable (u n)) :
    (∫⁻ x, liminf (fun n => u n x) atTop ∂μ) ≤
    liminf (fun n => ∫⁻ x, u n x ∂μ) atTop := lintegral_liminf_le m
noncomputable abbrev FatouInequality := @theorem_11_31

theorem theorem_11_31_strict : ∃ v : ℕ → ℕ → ℝ≥0∞, (∀ n, Measurable (v n)) ∧
    (∫⁻ x, liminf (fun n => v n x) atTop ∂Measure.count) <
    liminf (fun n => ∫⁻ x, v n x ∂Measure.count) atTop := by
  let v := fun n : ℕ => ({n} : Set ℕ).indicator (fun _ => (1:ℝ≥0∞))
  have e (x : ℕ) : liminf (fun n => v n x) atTop = 0 := by
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop x] with n t
    simp [v,t.ne]
  refine ⟨v,fun _ => measurable_of_countable _,?_⟩
  have a (n : ℕ) : (∫⁻ x, v n x ∂Measure.count) = 1 := by
    unfold v
    rw [lintegral_indicator (measurableSet_singleton n)]
    simp
  simp_rw [e,a]
  simp [liminf_const]
noncomputable abbrev StrictFatou := @theorem_11_31_strict

theorem theorem_11_31_tails (m : ∀ n, Measurable (u n)) :
    let v := fun n x => ⨅ j ≥ n, u j x
    (∀ n, Measurable (v n)) ∧ Monotone v ∧ (∀ n, v n ≤ u n) ∧
      ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (liminf (fun j => u j x) atTop)) := by
  intro v
  have h : Monotone v := fun _ _ l x => iInf₂_mono' fun j t => ⟨j,l.trans t,le_rfl⟩
  refine ⟨fun _ => Measurable.iInf fun j => Measurable.iInf fun _ => m j,h,
    fun n x => iInf₂_le n le_rfl,fun x => ?_⟩
  rw [liminf_eq_iSup_iInf_of_nat]
  exact tendsto_atTop_iSup fun _ _ a => h a x
noncomputable abbrev FatouTails := @theorem_11_31_tails

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11

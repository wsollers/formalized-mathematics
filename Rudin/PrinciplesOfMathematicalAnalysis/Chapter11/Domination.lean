import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Convergence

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

theorem theorem_11_32 {v : ℕ → X → EReal} (m : ∀ n, Measurable (v n))
    (i : L μ g) (d : ∀ n, ∀ᵐ x ∂μ, max (v n x) (-v n x) ≤ g x)
    (l : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (f x))) :
    (∀ n, L μ (v n)) ∧ (Measurable f → L μ f) ∧
      Tendsto (fun n => J μ (v n)) atTop (𝓝 (J μ f)) := by
  have a (n : ℕ) := theorem_11_27 (m n) i (d n)
  have z : ∀ᵐ x ∂μ, max (f x) (-f x) ≤ g x := by
    filter_upwards [l,ae_all_iff.mpr d] with x t h
    exact le_of_tendsto (t.max t.neg) (Eventually.of_forall h)
  refine ⟨a,fun h => theorem_11_27 h i z,?_⟩
  let w := fun x => limsup (fun n => v n x) atTop
  have e : w =ᵐ[μ] f := l.mono fun _ t => t.limsup_eq
  have b : L μ w := theorem_11_27 (Measurable.limsup m) i (by
    filter_upwards [e,z] with x t r; rwa [t])
  choose u hu eu using fun n => (definition_11_22_bridge.mp (a n)).2
  obtain ⟨_,r,j,k⟩ := definition_11_22_bridge.mp b
  obtain ⟨_,s,o,p⟩ := definition_11_22_bridge.mp i
  have q := e.symm.trans k
  have t : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ s x := by
    intro n
    filter_upwards [eu n,d n,p] with x y h g'
    rw [y,g',max_le_iff,← EReal.coe_neg,EReal.coe_le_coe_iff,EReal.coe_le_coe_iff] at h
    rwa [Real.norm_eq_abs,abs_eq_max_neg,max_le_iff]
  have lim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (r x)) := by
    filter_upwards [ae_all_iff.mpr eu,q,l] with x y h g'
    rw [h] at g'
    apply EReal.tendsto_coe.mp
    exact g'.congr (fun n => y n)
  simp_rw [fun n => helper_signed_real (hu n) (eu n),helper_signed_real j q]
  exact EReal.tendsto_coe.mpr (tendsto_integral_of_dominated_convergence s
    (fun n => (hu n).aestronglyMeasurable) o t lim)
noncomputable abbrev DominatedConvergence := @theorem_11_32

theorem theorem_11_32_bounded [IsFiniteMeasure μ] {v : ℕ → X → EReal}
    (m : ∀ n, Measurable (v n)) {M : ℝ}
    (d : ∀ n x, max (v n x) (-v n x) ≤ (M:EReal))
    (l : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (f x))) :
    L μ f ∧ Tendsto (fun n => J μ (v n)) atTop (𝓝 (J μ f)) := by
  have i : L μ (fun _ => (M:EReal)) :=
    definition_11_22_bridge.mpr ⟨measurable_const,_,integrable_const M,.rfl⟩
  have a := theorem_11_32 m i (fun n => Eventually.of_forall (d n)) (Eventually.of_forall l)
  exact ⟨a.2.1 (theorem_11_17_limit m l),a.2.2⟩
noncomputable abbrev BoundedConvergence := @theorem_11_32_bounded

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11

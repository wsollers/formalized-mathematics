import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.AmbientExtension
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.ReflectionSeries

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Filter
open scoped Topology ContDiff

namespace AmbientExtension

/-- Apply the half-space construction in parameter coordinates.
The upper chart uses the last coordinate. In a terminal curve chart
the inside is the nonpositive ray, so the height has the other sign. -/
lemma extendInModel {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (model : Model k) {V : Set (R k)} (opened : IsOpen V)
    {u : R k → E} (regular : ContDiffOn ℝ ∞ u (V ∩ model.region))
    {x : R k} (hx : x ∈ V ∩ model.region) : extendsNear (V ∩ model.region) x u := by
  cases model with
  | full k =>
    apply interiorExtension regular
    exact inter_mem (opened.mem_nhds hx.1) univ_mem
  | upper k =>
    let height : R (k + 1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last k)
    obtain ⟨v, smooth, same⟩ :=
      p219_l03_reflections height (fun _ => 1) rfl opened regular hx
    exact ⟨v, Eventually.of_forall (fun _ => smooth.contDiffAt), same⟩
  | terminal =>
    let height : R 1 →L[ℝ] ℝ := -ContinuousLinearMap.proj 0
    have ray : Model.terminal.region = Reflection.positive height := by
      ext y
      exact (neg_nonneg (a := y 0)).symm
    rw [ray] at regular hx ⊢
    have unit : height (fun _ => -1) = 1 := neg_neg (1 : ℝ)
    obtain ⟨v, smooth, same⟩ :=
      p219_l03_reflections height (fun _ => -1) unit opened regular hx
    exact ⟨v, Eventually.of_forall (fun _ => smooth.contDiffAt), same⟩

end AmbientExtension

open AmbientExtension in
/-- Page 219, lines 2–4. Smoothness in all parametrizations is
equivalent to smooth extendibility to an open ambient neighborhood,
also for a submanifold with boundary. For the supplied forward proof
extend both maps in the parameter variables, then use the local
inverses and the partition of unity from the patch argument. -/
theorem p219_l03 {n k : ℕ} {M : Set (R n)} {f : R n → ℂ}
    (embedded : EmbeddedWithBoundary M k) :
    SmoothFunction M k f ↔
      ∃ (U : Set (R n)) (G : R n → ℂ), IsOpen U ∧ M ⊆ U ∧ ContDiffOn ℝ ∞ G U ∧ EqOn G f M := by
  constructor
  · intro smooth
    apply p219_l03_patches embedded smooth
    intro p hp
    obtain ⟨c, hw⟩ := embedded p hp.1
    have point := c.onto ⟨hp.1, hw⟩
    have regular : ContDiffOn ℝ ∞ c.φ (source c) :=
      fun y hy => (c.smooth y hy).contDiffWithinAt
    exact ⟨c, hw, extendInModel c.model c.openV regular point,
      extendInModel c.model c.openV (smooth c) point⟩
  rintro ⟨U, G, opened, sub, regular, same⟩
  exact p219_l02 opened sub regular same.symm

abbrev SmoothAmbientExtension := @p219_l03

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC

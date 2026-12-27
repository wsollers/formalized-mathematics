import Zorich.MathematicalAnalysis2.Chapter10.InteriorExtrema
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Filter Topology Set Metric

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → ℝ} {x : X} {U : Set X} {n : ℕ}

-- PDF 105:47–49. The coordinate expression of the form is
-- the diagonal expansion already established in §10.5.
theorem InteriorCriticalPoint.coordinates (point : InteriorCriticalPoint U f x n)
    {m : ℕ} (basis : Module.Basis (Fin m) ℝ X) (h : X) :
    point.form h =
      ∑ indices : Fin (n + 1) → Fin m,
        (∏ j, basis.repr h (indices j)) • indexedPartial U f basis indices x :=
  p101_l36 basis n point.top h

-- PDF 105:45–106:7. On the sphere centered at x the unit
-- increment is z−x. Its end point is z. In particular every
-- unit direction h is represented by the point x+h.
theorem remark_10_6_1_corrected [FiniteDimensional ℝ X]
    (point : InteriorCriticalPoint U f x n) :
    let S := sphere x 1
    let value := fun z => point.form (z - x)
    IsCompact S ∧ Continuous value ∧
      ∃ a ∈ S, ∃ b ∈ S,
        (∀ z ∈ S, value a ≤ value z ∧ value z ≤ value b) ∧
        (value a < 0 → 0 < value b → ¬ IsLocalExtr f x) ∧
        (0 < value a ↔ ∀ h, h ≠ 0 → 0 < point.form h) ∧
        (value b < 0 ↔ ∀ h, h ≠ 0 → point.form h < 0) ∧
        (0 < value a → IsLocalMin f x ∧ ∀ᶠ z in 𝓝[≠] x, f x < f z) ∧
        (value b < 0 → IsLocalMax f x ∧ ∀ᶠ z in 𝓝[≠] x, f z < f x) := by
  let S := sphere x 1
  let value := fun z => point.form (z - x)
  have compact : IsCompact S := isCompact_sphere _ _
  have continuous : Continuous value :=
    (multilinearDifferential n point.top).property.comp
      (continuous_pi fun _ => continuous_id.sub continuous_const)
  have endpoint (h : X) (unit : ‖h‖ = 1) : x + h ∈ S := by
    rw [show S = sphere x 1 from rfl, mem_sphere, dist_eq_norm, add_sub_cancel_left, unit]
  have increment {z : X} (member : z ∈ S) : z - x ≠ 0 := by
    have length : ‖z - x‖ = 1 := (dist_eq_norm z x).symm.trans (mem_sphere.mp member)
    exact norm_ne_zero_iff.mp (length ▸ one_ne_zero)
  have normalize {h : X} (nonzero : h ≠ 0) : ‖‖h‖⁻¹ • h‖ = 1 := by
    have positive := norm_pos_iff.mpr nonzero
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive),
      inv_mul_cancel₀ positive.ne']
  -- Nonvanishing of the top differential supplies a direction
  -- even without a separate assumption on the dimension.
  obtain ⟨h, nonzero, _⟩ := nonzeroDiagonal n point.top point.nonzero
  have inhabited : S.Nonempty := ⟨_, endpoint _ (normalize nonzero)⟩
  obtain ⟨a, left, least⟩ := compact.exists_isMinOn inhabited continuous.continuousOn
  obtain ⟨b, right, greatest⟩ := compact.exists_isMaxOn inhabited continuous.continuousOn
  have bounds (v : X) (unit : ‖v‖ = 1) :
      value a ≤ point.form v ∧ point.form v ≤ value b := by
    have middle : value (x + v) = point.form v := congrArg point.form (add_sub_cancel_left x v)
    rw [← middle]
    exact ⟨least (endpoint v unit), greatest (endpoint v unit)⟩
  have scale (v : X) (nz : v ≠ 0) :
      point.form v = ‖v‖ ^ (n + 1) * point.form (‖v‖⁻¹ • v) := by
    have identity : v = ‖v‖ • (‖v‖⁻¹ • v) :=
      (smul_inv_smul₀ (norm_ne_zero_iff.mpr nz) v).symm
    exact (congrArg point.form identity).trans
      ((leadingDifferential n point.top point.lower).homogeneous _ _)
  obtain ⟨necessary, minimum, maximum, _⟩ := theorem_10_6_2_corrected point
  refine ⟨compact, continuous, a, left, b, right, fun _ member =>
    ⟨least member, greatest member⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro negative positive extremum
    rcases (necessary extremum).2 with above | below
    · exact negative.not_ge (above (a - x))
    exact positive.not_ge (below (b - x))
  · refine ⟨fun positive v nz => ?_, fun definite => definite _ (increment left)⟩
    rw [scale v nz]
    exact mul_pos (pow_pos (norm_pos_iff.mpr nz) _) (positive.trans_le
      (bounds _ (normalize nz)).1)
  · refine ⟨fun negative v nz => ?_, fun definite => definite _ (increment right)⟩
    rw [scale v nz]
    exact mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr nz) _)
      ((bounds _ (normalize nz)).2.trans_lt negative)
  · exact fun positive => minimum (value a) positive (fun v unit => (bounds v unit).1)
  exact fun negative => maximum (value b) negative (fun v unit => (bounds v unit).2)

abbrev FiniteDimensionalExtremumTests := @remark_10_6_1_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10

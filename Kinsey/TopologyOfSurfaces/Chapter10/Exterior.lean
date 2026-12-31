import Kinsey.TopologyOfSurfaces.Chapter07.SphereLoops

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Metric Chapter02
noncomputable section

abbrev RoundExterior := ↥((closedBall (0 : Point 3) 1)ᶜ)

private lemma outside (y : RoundExterior) : 1 < ‖y.val‖ :=
  lt_of_not_ge fun h => y.property (mem_closedBall_zero_iff.mpr h)

private def direction (y : RoundExterior) : UnitTwoSphere :=
  ⟨‖y.val‖⁻¹ • y.val,mem_sphere_zero_iff_norm.mpr
    (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp (zero_lt_one.trans (outside y))))⟩

private lemma reconstruct (y : RoundExterior) : ‖y.val‖ • (direction y).val = y.val :=
  smul_inv_smul₀ (zero_lt_one.trans (outside y)).ne' _

/-- Contract directions on the unit sphere while moving each radius to
the basepoint radius. The two ends of the loop stay fixed throughout. -/
theorem figure_10_14 (x : RoundExterior) (p : Path x x) : p.Homotopic (Path.refl x) := by
  have hd : Continuous direction :=
    ((continuous_subtype_val.norm.inv₀ fun y => (zero_lt_one.trans (outside y)).ne').smul
      continuous_subtype_val).subtype_mk _
  obtain ⟨H⟩ := Chapter07.contractTwoSphere (p.map hd)
  let r (u : unitInterval × unitInterval) :=
    (1-u.1.val) * ‖(p u.2).val‖ + u.1.val * ‖x.val‖
  have hr : Continuous r := by unfold r; fun_prop
  have bound (u) : 1 < r u := by
    unfold r
    rcases le_total ‖(p u.2).val‖ ‖x.val‖ with h|h
    · nlinarith [outside (p u.2),u.1.property.1]
    · nlinarith [outside x,u.1.property.2]
  have stays (u) : r u • (H u).val ∈ (closedBall (0 : Point 3) 1)ᶜ := by
    rw [Set.mem_compl_iff,mem_closedBall_zero_iff,norm_smul,
      Real.norm_of_nonneg (zero_lt_one.trans (bound u)).le,
      mem_sphere_zero_iff_norm.mp (H u).property,mul_one]
    exact (bound u).not_ge
  refine ⟨{
    toFun := fun u => ⟨_,stays u⟩
    continuous_toFun := (hr.smul (continuous_subtype_val.comp H.toHomotopy.continuous)).subtype_mk _
    map_zero_left := fun s => Subtype.ext ?_
    map_one_left := fun s => Subtype.ext ?_
    prop' := fun t s hs => Subtype.ext ?_ }⟩
  · change r (0,s) • (H.toHomotopy (0,s)).val = (p s).val
    rw [H.toHomotopy.apply_zero,show r (0,s) = ‖(p s).val‖ by simp [r]]
    exact reconstruct (p s)
  · change r (1,s) • (H.toHomotopy (1,s)).val = x.val
    rw [H.toHomotopy.apply_one,show r (1,s) = ‖x.val‖ by simp [r]]
    exact reconstruct x
  · change r (t,s) • (H (t,s)).val = (p s).val
    have fixed : p s = x ∧ H (t,s) = direction x := by
      rcases hs with rfl | h
      · exact ⟨p.source,H.source t⟩
      · rw [Set.mem_singleton_iff] at h
        subst s
        exact ⟨p.target,H.target t⟩
    rw [fixed.2,fixed.1,show r (t,s) = ‖x.val‖ by
      change (1-t.val) * ‖(p s).val‖ + t.val * ‖x.val‖ = _
      rw [fixed.1]; ring]
    exact reconstruct x
abbrev RoundBallExteriorLoopsContract := figure_10_14

end
end Kinsey.TopologyOfSurfaces.Chapter10

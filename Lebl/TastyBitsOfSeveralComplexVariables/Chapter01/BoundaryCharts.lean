import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Taylor
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Metric
variable {n : ℕ}

private def normalizeTorus (a : Space n) (r : Radius n) :
    p017_l17 a r ≃ₜ (Fin n → sphere (0 : ℂ) 1) where
  toFun z i := ⟨(z.val i - a i) / (r.val i : ℂ), by
    have e := mem_sphere.mp (z.property i)
    rw [mem_sphere,dist_zero_right,norm_div,← dist_eq_norm_sub,e,Complex.norm_real,
      Real.norm_of_nonneg (r.property i).le,div_self (r.property i).ne']⟩
  invFun u := ⟨fun i => a i + (r.val i : ℂ) * (u i).val, by
    intro i
    have e : ‖(u i).val‖ = 1 := by simpa [mem_sphere] using (u i).property
    simp [mem_sphere,dist_eq_norm_sub,norm_mul,e,Real.norm_of_nonneg (r.property i).le]⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    simp [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (r.property i).ne')]
  right_inv u := by
    funext i
    apply Subtype.ext
    simp [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (r.property i).ne')]
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact Continuous.subtype_mk (by apply Continuous.div_const; apply Continuous.sub _ continuous_const; exact (continuous_apply i).comp continuous_subtype_val) _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fun_prop

-- At the corners the full boundary need not be a smooth hypersurface in
-- the ambient coordinates. Transport topological charts, not derivatives.
theorem p017_l16 (hn : 0 < n) (a : Space n) (r : Radius n) :
    Nonempty (ChartedSpace (Fin n → EuclideanSpace ℝ (Fin 1)) (p017_l17 a r)) ∧
    Module.finrank ℝ (Fin n → EuclideanSpace ℝ (Fin 1)) = n ∧
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (2*n-1)))
      (frontier (definition_1_1_1 a r))) := by
  refine ⟨?_,by simp [Module.finrank_pi_fintype],?_⟩
  · letI : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨Complex.finrank_real_complex⟩
    change Nonempty (ChartedSpace (ModelPi fun _ : Fin n => EuclideanSpace ℝ (Fin 1))
      (p017_l17 a r))
    exact ⟨(normalizeTorus a r).symm.chartedSpace⟩
  · let e := (euclid n).toHomeomorph
    let D := definition_1_1_1 a r
    have hc : Convex ℝ D := by
      rw [show D = univ.pi (fun i => ball (a i) (r.val i)) by
        ext; simp [D,definition_1_1_1]]
      exact convex_pi fun _ _ => convex_ball _ _
    have h : Convex ℝ (e '' D) := hc.linear_image ((euclid n).toLinearMap.restrictScalars ℝ)
    have ho := e.isOpenMap D (box_open a r)
    have he : (interior (e '' D)).Nonempty := by
      rw [ho.interior_eq]
      exact ⟨_,mem_image_of_mem e (show a ∈ D from fun i => mem_ball_self (r.property i))⟩
    have hb := ((compact_box a r).image e.continuous).isBounded.subset
      (image_mono (show D ⊆ closure D from subset_closure))
    obtain ⟨f,_,_,hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall h he hb
    let b := ((e.image (frontier D)).trans (Homeomorph.setCongr (e.image_frontier D))).trans
      ((f.image (frontier (e '' D))).trans (Homeomorph.setCongr hf))
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2*n-1+1) := by
      constructor
      rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,finrank_euclideanSpace_fin]
      omega
    exact ⟨b.symm.chartedSpace⟩
abbrev PolydiscBoundaryDimensions := @p017_l16

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01

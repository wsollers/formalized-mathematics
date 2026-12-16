import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {s : Set X} {a : X} {f : X → Y} {A : X ≃L[ℝ] Y}

theorem theorem_9_24 (hs : IsOpen s) (ha : a ∈ s) (C : ContDiffOn ℝ 1 f s)
    (D : HasFDerivAt f (A : X →L[ℝ] Y) a) :
    ∃ (U : Set X) (V : Set Y) (g : Y → X),
      IsOpen U ∧ a ∈ U ∧ U ⊆ s ∧ IsOpen V ∧ f a ∈ V ∧
      MapsTo f U V ∧ MapsTo g V U ∧ LeftInvOn g f U ∧ RightInvOn g f V ∧
      ContDiffOn ℝ 1 g V ∧ HasFDerivAt g (A.symm : Y →L[ℝ] X) (f a) ∧
      ∀ y ∈ V, ∀ B : X ≃L[ℝ] Y, HasFDerivAt f (B : X →L[ℝ] Y) (g y) →
        HasFDerivAt g (B.symm : Y →L[ℝ] X) y := by
  have H := C.contDiffAt (hs.mem_nhds ha)
  let e := H.toOpenPartialHomeomorph f D one_ne_zero
  have he : (e : X → Y) = f := rfl
  have E : a ∈ e.source := H.mem_toOpenPartialHomeomorph_source D one_ne_zero
  have G : ContDiffAt ℝ 1 e.symm (f a) := H.to_localInverse D one_ne_zero
  obtain ⟨W, hw, o, b⟩ := mem_nhds_iff.mp (G.eventually (by simp))
  let U := (e.source ∩ e ⁻¹' W) ∩ s
  have O : IsOpen U := (e.isOpen_inter_preimage o).inter hs
  have u : a ∈ U := ⟨⟨E, b⟩, ha⟩
  have S : U ⊆ e.source := fun _ hx => hx.1.1
  have T : f '' U ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (S hx)
  refine ⟨U, f '' U, e.symm, O, u, inter_subset_right,
    e.isOpen_image_of_subset_source O S, mem_image_of_mem f u, mapsTo_image _ _,
    ?_, fun x hx => e.left_inv (S hx), fun y hy => e.right_inv (T hy), ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change e.symm (e x) ∈ U
    rwa [e.left_inv (S hx)]
  · rintro _ ⟨x, hx, rfl⟩
    exact (show ContDiffAt ℝ 1 e.symm (f x) from hw hx.1.2).contDiffWithinAt
  · apply e.hasFDerivAt_symm (e.map_source E)
    rw [e.left_inv E]
    exact D
  · exact fun y hy B d => e.hasFDerivAt_symm (T hy) d
noncomputable abbrev LocalInverseFunction := @theorem_9_24

theorem remark_9_24 (D : ∀ᶠ z in 𝓝 a, DifferentiableAt ℝ f z)
    (C : ContinuousAt (fderiv ℝ f) a) (h : fderiv ℝ f a = (A : X →L[ℝ] Y)) :
    ∃ e : OpenPartialHomeomorph X Y, ⇑e = f ∧ a ∈ e.source ∧
      HasFDerivAt e.symm (A.symm : Y →L[ℝ] X) (f a) := by
  have H := hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (D.mono fun _ hz => hz.hasFDerivAt) C
  rw [h] at H
  exact ⟨H.toOpenPartialHomeomorph f, rfl, H.mem_toOpenPartialHomeomorph_source,
    H.to_localInverse.hasFDerivAt⟩
noncomputable abbrev PointwiseInverseRegularity := @remark_9_24

theorem theorem_9_25 (C : ContDiffOn ℝ 1 f s)
    (D : ∀ x ∈ s, ∃ A : X ≃L[ℝ] Y, HasFDerivAt f (A : X →L[ℝ] Y) x)
    {W : Set X} (hw : IsOpen W) (h : W ⊆ s) : IsOpen (f '' W) ∧
      ∀ a ∈ W, ∃ U ∈ 𝓝 a, InjOn f U := by
  have H (x) (hx : x ∈ W) : f '' W ∈ 𝓝 (f x) ∧ ∃ U ∈ 𝓝 x, InjOn f U := by
    obtain ⟨A, d⟩ := D x (h hx)
    obtain ⟨U,V,g,o,u,t,p,b,_,m,l,r,_⟩ := theorem_9_24 hw hx (C.mono h) d
    exact ⟨mem_of_superset (p.mem_nhds b) (fun y hy => ⟨g y, t (m hy), r hy⟩),
      U, o.mem_nhds u, l.injOn⟩
  exact ⟨isOpen_iff_mem_nhds.mpr (by rintro _ ⟨x,hx,rfl⟩; exact (H x hx).1),
    fun x hx => (H x hx).2⟩
noncomputable abbrev OpenMapping := @theorem_9_25

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09

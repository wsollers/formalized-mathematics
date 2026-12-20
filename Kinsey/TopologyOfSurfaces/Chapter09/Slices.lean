import Kinsey.TopologyOfSurfaces.Chapter08.Functor
import Kinsey.TopologyOfSurfaces.Chapter09.Homotopies
import Mathlib.Topology.LocallyConstant.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter09
open Chapter07 Chapter08 Set unitInterval Filter
open scoped Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
  {f g : C(X,Y)}

theorem p192_l15 {K : Frame X} {L : Frame Y} {P : Frame (I × X)}
    {F : I × X → Y} {u : P.V → L.V} (h : Approximates P.support L.support F u)
    (i : I) (v : K.V → P.V)
    (he : ∀ a, (fun x => (i,x)) '' Star K.support a ⊆ Star P.support (v a)) :
    Approximates K.support L.support (fun x => F (i,x)) (u ∘ v) := by
  apply p184_l22 (h.1.comp (continuous_const.prodMk continuous_id))
  rintro a _ ⟨x,hx,rfl⟩
  exact h.2.2 (v a) ⟨(i,x),he a ⟨x,hx,rfl⟩,rfl⟩
abbrev RestrictApproximationToSlice := @p192_l15

/-- Each small star is assigned using an open rectangle, so the very same
vertex map works throughout a neighborhood of the given time. -/
theorem p192_l12 (K : Frame X) (L : Frame Y) (H : f.Homotopy g) (t : I) :
    ∃ n, ∃ u : (K.iter n).V → L.V, ∀ᶠ s in 𝓝 t, Approx K L (H.curry s) n u := by
  have box (x : X) : ∃ v : L.V, ∃ U : Set I, ∃ V : Set X,
      IsOpen U ∧ t ∈ U ∧ IsOpen V ∧ x ∈ V ∧ U ×ˢ V ⊆ H ⁻¹' Star L.support v := by
    obtain ⟨v,hv⟩ := L.support.inhabited (H (t,x))
    exact ⟨v,mem_nhds_prod_iff'.1 (((L.star_open v).preimage H.continuous).mem_nhds hv)⟩
  choose v U V ho ht hv hx sub using box
  obtain ⟨n,hn⟩ := p184_l17 K V hv (fun x => ⟨x,hx x⟩)
  choose y hy using hn
  refine ⟨n,v ∘ y,?_⟩
  have near : ∀ᶠ s in 𝓝 t, ∀ a, s ∈ U (y a) :=
    eventually_all.mpr fun a => (ho _).mem_nhds (ht _)
  filter_upwards [near] with s hs
  apply p184_l22 (H.curry s).continuous
  rintro a _ ⟨x,hx',rfl⟩
  exact sub (y a) (show (s,x) ∈ U (y a) ×ˢ V (y a) from ⟨hs a,hy a hx'⟩)
abbrev ApproximateNearbySlicesSimultaneously := @p192_l12

theorem theorem_9_2_simplicial (K : Frame X) (L : Frame Y) (h : f.Homotopic g) (j : ℕ) :
    induced K L f.continuous j = induced K L g.continuous j := by
  obtain ⟨H⟩ := h
  let a (p : C(X,Y)) := induced K L p.continuous j
  have loc : IsLocallyConstant (a ∘ H.curry) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro t
    obtain ⟨n,u,near⟩ := p192_l12 K L H t
    have ht := near.self_of_nhds
    filter_upwards [near] with s hs
    exact (via hs (H.curry s).continuous j).trans (via ht (H.curry t).continuous j).symm
  simpa only [Function.comp_apply,H.curry_zero,H.curry_one] using
    loc.apply_eq_of_preconnectedSpace 0 1
abbrev HomotopyInvarianceByOverlappingSlices := @theorem_9_2_simplicial

theorem theorem_9_5_simplicial {A : Set X} [CompactSpace A] (K : Frame A) (L : Frame X)
    (h : DeformationRetract A) (j : ℕ) :
    Nonempty (H K.support j ≃ₗ[ℤ] H L.support j) := by
  obtain ⟨r,hr,F⟩ := h
  let i := inclusion A
  have e : (r.comp i).Homotopic (ContinuousMap.id A) := by
    rw [show r.comp i = ContinuousMap.id A from (p192_l34 A r).1 hr]
    exact .refl _
  have left : (induced L K r.continuous j).comp (induced K L i.continuous j) =
      LinearMap.id := by
    rw [← corollary_8_20]
    exact (theorem_9_2_simplicial K K e j).trans (idInduced K j)
  have right : (induced K L i.continuous j).comp (induced L K r.continuous j) =
      LinearMap.id := by
    rw [← corollary_8_20]
    exact (theorem_9_2_simplicial L L F j).trans (idInduced L j)
  have l : Function.LeftInverse (induced L K r.continuous j) (induced K L i.continuous j) :=
    LinearMap.congr_fun left
  have b : Function.RightInverse (induced L K r.continuous j) (induced K L i.continuous j) :=
    LinearMap.congr_fun right
  exact ⟨LinearEquiv.ofBijective _ ⟨l.injective,b.surjective⟩⟩
abbrev SimplicialHomologyOfDeformationRetract := @theorem_9_5_simplicial

end
end Kinsey.TopologyOfSurfaces.Chapter09

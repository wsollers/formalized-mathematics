import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.VerticalPlane

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01
open scoped Topology

namespace VerticalPlane
variable {n k l : ℕ} {X : Set (Space n)}

lemma restrict {V : Set (Space k × Space l)} {Y : Set (Space k × Space l)}
    {F : Set (Space k × Space l → ℂ)} (o : IsOpen V)
    (d : ∀ f ∈ F, DifferentiableOn ℂ f V)
    (eq : ∀ z ∈ V, z ∈ Y ↔ ∀ f ∈ F, f z = 0) :
    Subvariety V (V ∩ Y) := by
  refine ⟨o,inter_subset_left,fun z i => ⟨V,F,o,i,d,?_⟩⟩
  exact fun x j => (and_iff_right j).trans (eq _ j)

/-- First shrink the vertical radius until the whole central
closed ball is in the defining patch and meets the set only at
the origin. Compactness then excludes the boundary uniformly. -/
lemma box {Y : Set (Space k × Space l)} (a : EquationsAt 0 Y)
    (iso : ∀ᶠ t in 𝓝 0, ((0:Space k),t) ∈ Y → t = 0) :
    ∃ (B : Set (Space k)) (D : Set (Space l)), Chapter00.Domain B ∧ 0 ∈ B ∧
      Chapter00.Domain D ∧ 0 ∈ D ∧ Bornology.IsBounded D ∧
      Subvariety (B ×ˢ D) ((B ×ˢ D) ∩ Y) ∧
      Disjoint (closure ((B ×ˢ D) ∩ Y)) (B ×ˢ frontier D) := by
  obtain ⟨V,F,o,m,d,e⟩ := a
  have L : Tendsto (fun t : Space l => ((0:Space k),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨r,rp,j⟩ := nhds_basis_closedBall.eventually_iff.mp
    (iso.and (L.eventually (o.eventually_mem m)))
  let D := ball (0:Space l) r
  have inside : ∀ᶠ x in 𝓝 (0:Space k), ∀ t ∈ closedBall (0:Space l) r, (x,t) ∈ V := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually ?_
    exact fun _ i => o.eventually_mem (j i).2
  have closed := p183_l15 (restrict (Y := Y) o d e)
  have avoid : ∀ᶠ x in 𝓝 (0:Space k), ∀ t ∈ sphere (0:Space l) r, (x,t) ∉ closure (V ∩ Y) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually ?_
    intro t i
    apply isClosed_closure.isOpen_compl.eventually_mem
    intro z
    obtain ⟨h,b⟩ := j (sphere_subset_closedBall i)
    have zero := h (closed ⟨b,z⟩).2
    exact rp.ne (by simpa [mem_sphere,zero] using i)
  obtain ⟨s,sp,q⟩ := Metric.mem_nhds_iff.mp (inside.and avoid)
  let B := ball (0:Space k) s
  have sub : B ×ˢ D ⊆ V := fun z h => (q h.1).1 _ (ball_subset_closedBall h.2)
  refine ⟨B,D,⟨isOpen_ball,isConnected_ball sp⟩,mem_ball_self sp,⟨isOpen_ball,isConnected_ball rp⟩,
    mem_ball_self rp,isBounded_ball,restrict (isOpen_ball.prod isOpen_ball)
      (fun f i => (d f i).mono sub) (fun z h => e _ (sub h)),disjoint_left.mpr ?_⟩
  intro z limit boundary
  exact (q boundary.1).2 _ (frontier_ball_subset_sphere boundary.2)
    (closure_mono (inter_subset_inter sub (Subset.rfl : Y ⊆ Y)) limit)

end VerticalPlane

/-- Properness in the local parametrization theorem. This part
requires no irreducibility assumption. -/
theorem theorem_6_7_4_iii {n k : ℕ} {X : Set (Space n)}
    (a : EquationsAt 0 X) (dim : LocalDimension X 0 k) :
    ∃ (L : (Space k × Space (n-k)) ≃L[ℂ] Space n) (B : Set (Space k)) (D : Set (Space (n-k))),
      Chapter00.Domain B ∧ 0 ∈ B ∧ Chapter00.Domain D ∧ 0 ∈ D ∧ Bornology.IsBounded D ∧
      let Y := (B ×ˢ D) ∩ L ⁻¹' X
      Subvariety (B ×ˢ D) Y ∧ Disjoint (closure Y) (B ×ˢ frontier D) ∧ properOn Y B Prod.fst := by
  obtain ⟨L,iso⟩ := p194_l39 a dim
  have cut : EquationsAt 0 (L ⁻¹' X) := by
    obtain ⟨V,F,o,m,d,e⟩ := a
    refine ⟨_,(fun f => f ∘ L) '' F,o.preimage L.continuous,
      show L 0 ∈ V by simpa using m,?_,?_⟩
    · rintro _ ⟨f,i,rfl⟩
      exact (d _ i).comp L.differentiable.differentiableOn (fun _ h => h)
    · intro z j
      simpa only [mem_preimage,forall_mem_image,Function.comp_apply] using e (L z) j
  obtain ⟨B,D,u,m,v,i,b,h,t⟩ := VerticalPlane.box cut iso
  exact ⟨L,B,D,u,m,v,i,b,h,t,theorem_6_7_4_iii_bounded h b t⟩
abbrev ProperLocalProjection := @theorem_6_7_4_iii


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

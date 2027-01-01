import Kinsey.TopologyOfSurfaces.Chapter07.CoverEuler
import Kinsey.TopologyOfSurfaces.Chapter07.Euler
import Kinsey.TopologyOfSurfaces.Chapter05.SimplexCells
import Kinsey.TopologyOfSurfaces.Chapter05.SphereMinimum
import Kinsey.TopologyOfSurfaces.Chapter05.EulerInvariant

/-! Exercise 7.11(2). A triangulated surface covered by the sphere is the sphere, with one sheet,
or the projective plane, with two. -/

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Set Topology Chapter04 Chapter05 Chapter04.Words
noncomputable section

section General
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}

/-- An evenly covered connected open set is a basic neighborhood. -/
lemma basic_of_even (hp : Continuous p) {I : Type*} [TopologicalSpace I] [DiscreteTopology I] {U : Set Y}
    (_ho : IsOpen U) (H : ↥(p ⁻¹' U) ≃ₜ U × I) (hH : ∀ z, (H z).1.val = p z.val)
    {W : Set Y} (hW : IsOpen W) (cW : IsConnected W) (sub : W ⊆ U) : definition_7_15_basic p W := by
  refine ⟨hW,cW,hW.preimage hp,fun x hx => ?_⟩
  let s : W → X := fun w => (H.symm (⟨w.val,sub w.property⟩,(H ⟨x,sub hx⟩).2)).val
  have sc : Continuous s := by fun_prop
  have ps (w : W) : p (s w) = w.val := by
    rw [← hH,Homeomorph.apply_symm_apply]
  have sx : s ⟨p x,hx⟩ = x := by
    have : ((⟨p x,sub hx⟩,(H ⟨x,sub hx⟩).2) : U × I) = H ⟨x,sub hx⟩ :=
      Prod.ext (Subtype.ext (hH ⟨x,sub hx⟩).symm) rfl
    change (H.symm _).val = x
    rw [this,Homeomorph.symm_apply_apply]
  have inC (w : W) : s w ∈ connectedComponentIn (p ⁻¹' W) x := by
    haveI : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp cW.isPreconnected
    exact (isPreconnected_range sc).subset_connectedComponentIn ⟨_,sx⟩
      (range_subset_iff.mpr fun w => by rw [mem_preimage,ps]; exact w.property) ⟨w,rfl⟩
  have below (z : ↥(connectedComponentIn (p ⁻¹' W) x)) : p z.val ∈ W :=
    (connectedComponentIn_subset (p ⁻¹' W) x) z.property
  have back (z : ↥(connectedComponentIn (p ⁻¹' W) x)) : s ⟨p z.val,below z⟩ = z.val := by
    haveI : PreconnectedSpace ↥(connectedComponentIn (p ⁻¹' W) x) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    let lab : ↥(connectedComponentIn (p ⁻¹' W) x) → I := fun z => (H ⟨z.val,sub (below z)⟩).2
    have lc : Continuous lab := by fun_prop
    have same := PreconnectedSpace.constant ‹_› lc (x := z) (y := ⟨x,mem_connectedComponentIn hx⟩)
    have : ((⟨p z.val,sub (below z)⟩,(H ⟨x,sub hx⟩).2) : U × I) = H ⟨z.val,sub (below z)⟩ :=
      Prod.ext (Subtype.ext (hH ⟨z.val,sub (below z)⟩).symm) same.symm
    change (H.symm _).val = z.val
    rw [this,Homeomorph.symm_apply_apply]
  exact ⟨⟨⟨fun z => ⟨p z.val,below z⟩,fun w => ⟨s w,inC w⟩,fun z => Subtype.ext (back z),
    fun w => Subtype.ext (ps w)⟩,(hp.comp continuous_subtype_val).subtype_mk _,sc.subtype_mk _⟩,fun _ => rfl⟩

/-- A covering map between manifolds with connected base is a covering space in the sense of
Definition 7.15. -/
theorem covering_manifold {n : ℕ} (hX : Manifold n X) (hY : Manifold n Y) [PreconnectedSpace Y]
    (h : IsCoveringMap p) : definition_7_15 n p := by
  refine ⟨hX,hY,inferInstance,h.continuous,fun y => ?_⟩
  obtain ⟨d,U,hy,ho,_,H,hH⟩ := h y
  obtain ⟨f,hf,z,hz⟩ := round_iff.mp (hY.2 y)
  have hn : f ⁻¹' U ∈ 𝓝 z := hf.continuous.continuousAt.preimage_mem_nhds (by rw [hz]; exact ho.mem_nhds hy)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨f '' Metric.ball z r,⟨z,Metric.mem_ball_self hr,hz⟩,
    basic_of_even h.continuous ho H hH (hf.isOpenMap _ Metric.isOpen_ball)
      ((Metric.isConnected_ball hr).image _ hf.continuous.continuousOn) (image_subset_iff.mpr hs)⟩

/-- The triangle counts of triangulated closed surfaces multiply by the number of sheets. -/
theorem triangulated_cover {I V J W : Type} [Fintype I] [DecidableEq V] [Fintype J] [DecidableEq W]
    (h : definition_7_15 2 p) (n : ℕ)
    (hn : ∀ y, Nonempty (↥(p ⁻¹' {y}) ≃ Fin n)) [CompactSpace X] [CompactSpace Y]
    (S : Triangulation I V X) (T : Triangulation J W Y) :
    meshEuler S.labels = n * meshEuler T.labels := by
  rw [← simplex_euler S,← simplex_euler T]
  exact theorem_7_19 h n hn (simplex_complex S) (simplex_fills S) (fun _ hs => simplex_flat S hs)
    (simplex_complex T) (simplex_fills T) (fun _ hs => simplex_flat T hs)

end General

lemma sky_mesh : ∃ S : Triangulation (Fin 4) (Fin 4) Sky, meshEuler S.labels = 2 := by
  obtain ⟨S,hS,t,counts⟩ := exercise_5_15_3_sphere
  obtain ⟨e⟩ := meshCoordinates S
  haveI : T2Space Sky := inferInstanceAs (T2Space Chapter01.Globe)
  refine ⟨triangulateMesh t (e.symm.trans globeCoordinates.symm),?_⟩
  change meshEuler S.labels = 2
  have a : (used S.labels).card = 4 := congrArg Census.v counts
  have b : (sides S.labels).card = 6 := congrArg Census.e counts
  unfold meshEuler
  rw [a,b]
  rfl

lemma sky_surface : Surface Sky :=
  Surface.pull globeCoordinates p071_l13

lemma sky_connected : ConnectedSpace Sky := by
  have c : IsConnected (Metric.sphere (0 : Chapter02.Point 3) 1) := by
    refine isConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank]
    simp [Chapter02.Point,Chapter02.p013_l25]
  haveI : ConnectedSpace Chapter02.UnitTwoSphere := isConnected_iff_connectedSpace.mp c
  exact globeCoordinates.symm.surjective.connectedSpace globeCoordinates.symm.continuous

/-- Exercise 7.11(2): which spaces can the sphere cover? As on page 162 the base is a surface with
a finite triangulation. -/
theorem exercise_7_11_2 :
    (∀ {Y : Type} [TopologicalSpace Y] {p : Sky → Y}, definition_7_15 2 p → ∀ {m n : ℕ}
      (T : Triangulation (Fin m) (Fin n) Y), TriangulatedSurface T →
      (Nonempty (Y ≃ₜ Sky) ∧ ∀ y, Nat.card ↥(p ⁻¹' {y}) = 1) ∨
      (Nonempty (Y ≃ₜ ProjectivePlane) ∧ ∀ y, Nat.card ↥(p ⁻¹' {y}) = 2)) ∧
    definition_7_15 2 (id : Sky → Sky) ∧
    definition_7_15 2 lines ∧ ∀ y, Nat.card ↥(lines ⁻¹' {y}) = 2 := by
  refine ⟨?_,?_,?_,example_7_17_cover.2.2⟩
  · intro Y _ p h m n T hT
    haveI : CompactSpace Sky := exercise_4_4_sphere.1
    haveI := sky_connected
    have onto := (p168_l24_nonempty h).1
    haveI : CompactSpace Y := onto.compactSpace h.2.2.2.1
    haveI : T2Space Y := h.2.1.1
    haveI : PreconnectedSpace Y := h.2.2.1
    obtain ⟨z⟩ := (inferInstance : Nonempty Sky)
    haveI : ConnectedSpace Y := ⟨⟨p z⟩⟩
    have hc := p168_l16_charts h
    obtain ⟨fin,pos⟩ := exercise_7_11_2_finite p hc onto (p z)
    have hn (y : Y) : Nonempty (↥(p ⁻¹' {y}) ≃ Fin (Nat.card ↥(p ⁻¹' {p z}))) := by
      obtain ⟨e⟩ := p169_l02 hc y (p z)
      exact ⟨e.trans (Finite.equivFin _)⟩
    have count (y : Y) : Nat.card ↥(p ⁻¹' {y}) = Nat.card ↥(p ⁻¹' {p z}) :=
      (Nat.card_congr (hn y).some).trans (Nat.card_fin _)
    obtain ⟨S,two⟩ := sky_mesh
    obtain ⟨a,ha,⟨e⟩⟩ := triangulated_normal T hT
    have eq := triangulated_cover h _ hn S T
    rw [two,triangulated_chi T hT ha e] at eq
    rcases exercise_7_11_2_normal a ha _ pos eq with ⟨t,g,one⟩ | ⟨t,g,one⟩
    · left
      obtain ⟨f⟩ := sphere_word 0
      have w : a.word = [Mark.mk 0 true,Mark.mk 0 false] := by simp [Normal.word,t,g]
      rw [w] at e
      exact ⟨⟨e.trans f⟩,fun y => (count y).trans one⟩
    · right
      obtain ⟨f⟩ := plane_word 0
      have w : a.word = [Mark.mk 0 true,Mark.mk 0 true] := by
        simp [Normal.word,t,g,CrosscapWord,figure_4_31]
      rw [w] at e
      exact ⟨⟨e.trans f⟩,fun y => (count y).trans one⟩
  · haveI := sky_connected
    exact covering_manifold sky_surface sky_surface exercise_7_11_2_examples.1
  · haveI := sky_connected
    haveI : PreconnectedSpace ProjectivePlane :=
      example_7_17_cover.2.1.denseRange.preconnectedSpace example_7_17_cover.1.continuous
    exact covering_manifold sky_surface p077_l04 example_7_17_cover.1
abbrev SpacesCoveredByTheSphere := @exercise_7_11_2

end
end Kinsey.TopologyOfSurfaces.Chapter07

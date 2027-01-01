import Kinsey.TopologyOfSurfaces.Chapter04.RimCharts
import Kinsey.TopologyOfSurfaces.Chapter04.RimMesh
import Kinsey.TopologyOfSurfaces.Chapter05.Caps
import Kinsey.TopologyOfSurfaces.Chapter05.Genus
import Kinsey.TopologyOfSurfaces.Chapter10.HalfBall

/-!
The boundary of a compact triangulated surface is a finite number of separate circles, and a
connected one is a standard closed surface with a finite number of separate open discs removed.
-/

namespace Kinsey.TopologyOfSurfaces
namespace Chapter05
open Chapter04 Set Function Topology
open Chapter04.Words hiding side
noncomputable section

/-- The triangles of a numbered list, drawn on a space with the coordinates of the list. -/
def lay {m n : ℕ} {L : Mesh m n} {X : Type*} [TopologicalSpace X] (three : ∀ i, (L i).card = 3)
    (unique : Injective L) (e : X ≃ₜ MeshSpace L) : Triangulation (Fin m) (Fin n) X := by
  have : T2Space X := e.isEmbedding.t2Space
  have covers (x : X) : ∃ i p, e.symm (meshChart L i p) = x := by
    obtain ⟨i,p,hp⟩ := meshChart_cover (e x)
    exact ⟨i,p,(congrArg e.symm hp).trans (e.symm_apply_apply x)⟩
  have cont (i) : Continuous fun p => e.symm (meshChart L i p) := e.symm.continuous.comp (meshChart_cont L i)
  refine ⟨L,three,unique,fun i p => e.symm (meshChart L i p),cont,fun i j p q => ?_,
    iUnion_eq_univ_iff.mpr covers,fun U closed => ?_⟩
  · exact ⟨fun h => congrArg Subtype.val (e.symm.injective h),fun h => congrArg e.symm (Subtype.ext h)⟩
  · have eq : U = ⋃ i, (fun p => e.symm (meshChart L i p)) '' ((fun p => e.symm (meshChart L i p)) ⁻¹' U) := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun _ => image_preimage_subset _ _)
      obtain ⟨i,p,rfl⟩ := covers x
      exact mem_iUnion.mpr ⟨i,p,hx,rfl⟩
    rw [eq]
    exact isClosed_iUnion_of_finite fun i => ((closed i).isCompact.image (cont i)).isClosed

lemma coordinate_eq {m n : ℕ} {X : Type*} [TopologicalSpace X] (T : Triangulation (Fin m) (Fin n) X)
    (f : X → Fin n → ℝ) (h : ∀ i p, f (T.chart i p) = weight p) (x : X) : coordinate T x = f x := by
  obtain ⟨i,p,rfl⟩ := covered T x
  rw [coordinate_chart,h]

lemma lay_coordinate {m n : ℕ} {L : Mesh m n} {X : Type*} [TopologicalSpace X]
    (three : ∀ i, (L i).card = 3) (unique : Injective L) (e : X ≃ₜ MeshSpace L) (x : X) :
    coordinate (lay three unique e) x = (e x).val := by
  refine coordinate_eq _ (fun x => (e x).val) (fun i p => ?_) x
  exact congrArg Subtype.val (e.apply_symm_apply (meshChart L i p))

/-- Filling holes with discs keeps a space connected. -/
lemma Holed.connected {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} (h : Holed X Y k)
    [ConnectedSpace X] : ConnectedSpace Y := by
  obtain ⟨p,dis,⟨g⟩⟩ := h
  have cs : ConnectedSpace ↥((⋃ i, (p i).core)ᶜ) := g.surjective.connectedSpace g.continuous
  have body : IsConnected ((⋃ i, (p i).core)ᶜ) := isConnected_iff_connectedSpace.mpr cs
  obtain ⟨b,hb⟩ := body.nonempty
  have disc : PreconnectedSpace Chapter01.Disc :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0:ℂ) 1).isPreconnected
  refine @ConnectedSpace.mk _ _ ⟨isPreconnected_of_forall b fun y _ => ?_⟩ ⟨b⟩
  by_cases hy : y ∈ (⋃ i, (p i).core)ᶜ
  · exact ⟨_,subset_univ _,hb,hy,body.isPreconnected⟩
  · rw [mem_compl_iff,not_not] at hy
    obtain ⟨a,z,hz,rfl⟩ := mem_iUnion.mp hy
    refine ⟨_ ∪ range (p a).map,subset_univ _,.inl hb,.inr ⟨z,rfl⟩,
      body.isPreconnected.union ((p a).map (Chapter01.rim 1)) ?_ ⟨_,rfl⟩
        (isPreconnected_range (p a).embedding.continuous)⟩
    intro w
    obtain ⟨c,hc⟩ := mem_iUnion.mp w
    by_cases ac : a = c
    · subst c
      exact ((p a).edge 1).property hc
    · obtain ⟨v,_,hv⟩ := hc
      exact disjoint_left.mp (dis ac) ⟨_,rfl⟩ ⟨v,hv⟩

/-- A compact triangulated surface with boundary is a closed triangulated surface with separate open
discs removed, one for each boundary circle. -/
theorem capped_circles {I V : Type*} [DecidableEq V] {X : Type} [TopologicalSpace X] [CompactSpace X]
    (T : Triangulation I V X)
    (edges : ∀ e : Finset V, e.card = 2 → (edgeStar T.labels e).Nonempty →
      BoundaryEdge T.labels e ∨ ∃ i j, i ≠ j ∧ edgeStar T.labels e = {i,j})
    (stars : ∀ v, (incident T.labels v).Nonempty → cyclicStar T.labels v ∨ openStar T.labels v) :
    ∃ (h m n : ℕ) (L : Mesh m n), ClosedSurfaceIncidence L ∧ Holed X (MeshSpace L) h ∧
      Nonempty (BoundaryParam X h) := by
  have : Finite I := (theorem_4_12 T).mp inferInstance
  obtain ⟨m,n,L,i,f,hL,⟨e⟩⟩ := as_mesh T
  have three := pull_three i f hL T.three
  have unique := pull_unique i f hL T.unique
  obtain ⟨edges',stars'⟩ := pull_bordered i f hL edges stars
  obtain ⟨h,m',L',closed,old,new,cone,side,rims,apart⟩ := rim_mesh L three unique edges' stars'
  have fans (a : Fin h) := fan_of_star closed (cone a)
  choose k u fan using fans
  refine ⟨h,m',n+h,L',closed,?_,?_⟩
  · obtain ⟨p,dis,⟨g⟩⟩ := uncapped L L' k u fan
      (fun i => (old i).imp fun j hj v hv => by rw [hj]; exact (Finset.mem_map' _).mpr hv)
      (fun j => by
        rcases new j with ⟨i,hi⟩ | ⟨a,ha⟩
        · exact ⟨i,fun v hv => by rw [hi] at hv; exact (Finset.mem_map' (Fin.castAddEmb h)).mp hv⟩
        · obtain ⟨e,⟨_,i,hi⟩,mem⟩ := side j a ha
          have sub : i ∈ edgeStar L e := by rw [hi]; exact mem_singleton i
          refine ⟨i,fun v hv => sub ?_⟩
          rcases (mem _).mp hv with q | ⟨w,hw,q⟩
          · have := congrArg Fin.val q; simp at this; omega
          · exact (Fin.castAdd_injective n h q) ▸ hw)
      apart
    exact ⟨p,dis,⟨e.trans g⟩⟩
  choose p core full using fun a => (fan a).patch
  have low (a) (z : Circle) : ((p a).map (Chapter01.rim z)).val (Fin.natAdd n a) = 0 := by
    have : (p a).map (Chapter01.rim z) ∉ (p a).core := ((p a).edge z).property
    rw [core] at this
    exact le_antisymm (not_lt.mp this) (((p a).map (Chapter01.rim z)).property.1 _)
  have sup (a) (z : Circle) : ∃ j, Fin.natAdd n a ∈ L' j ∧
      ∀ v, v ∉ L' j → ((p a).map (Chapter01.rim z)).val v = 0 := by
    have : (p a).map (Chapter01.rim z) ∈ range (p a).map := ⟨_,rfl⟩
    rw [full] at this; exact this
  have cones (a b) (z : Circle) : ((p a).map (Chapter01.rim z)).val (Fin.natAdd n b) = 0 := by
    by_cases ab : a = b
    · rw [← ab]; exact low a z
    · obtain ⟨j,hj,off⟩ := sup a z
      exact off _ fun hb => Finset.disjoint_left.mp (apart j j a b hj hb ab) hj hj
  have edge (a) (z : Circle) : ∃ e, BoundaryEdge L e ∧
      ∀ v, v ∉ e → ((p a).map (Chapter01.rim z)).val (Fin.castAdd h v) = 0 := by
    obtain ⟨j,hj,off⟩ := sup a z
    obtain ⟨e,he,mem⟩ := side j a hj
    refine ⟨e,he,fun v hv => off _ fun w => ?_⟩
    rcases (mem _).mp w with q | ⟨w,hw,q⟩
    · have := congrArg Fin.val q; simp at this; omega
    · exact hv ((Fin.castAdd_injective n h q) ▸ hw)
  let r : Fin h × Circle → MeshSpace L := fun q =>
    ⟨fun v => ((p q.1).map (Chapter01.rim q.2)).val (Fin.castAdd h v),
      fun v => ((p q.1).map (Chapter01.rim q.2)).property.1 _,by
        obtain ⟨e,⟨_,i,hi⟩,off⟩ := edge q.1 q.2
        have sub : i ∈ edgeStar L e := by rw [hi]; exact mem_singleton i
        exact ⟨i,fun v hv => off v fun w => hv (sub w)⟩,by
        have := ((p q.1).map (Chapter01.rim q.2)).property.2.2
        rw [Fin.sum_univ_add] at this
        simpa only [cones,Finset.sum_const_zero,add_zero] using this⟩
  have rimCont : Continuous Chapter01.rim := Continuous.subtype_mk continuous_subtype_val _
  have rc : Continuous r := by
    refine continuous_prod_of_discrete_left.mpr fun a => ?_
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    exact (continuous_apply _).comp (continuous_subtype_val.comp ((p a).embedding.continuous.comp rimCont))
  have ri : Injective r := by
    rintro ⟨a,z⟩ ⟨b,w⟩ q
    have same : (p a).map (Chapter01.rim z) = (p b).map (Chapter01.rim w) := by
      apply Subtype.ext
      funext x
      refine Fin.addCases (fun v => ?_) (fun c => ?_) x
      · exact congrFun (congrArg Subtype.val q) v
      · rw [cones,cones]
    have ab : a = b := by
      by_contra ab
      obtain ⟨i,hi,off⟩ := sup a z
      obtain ⟨j,hj,off'⟩ := sup b w
      have dis := apart i j a b hi hj ab
      have zero : ∀ v, ((p a).map (Chapter01.rim z)).val v = 0 := fun v => by
        by_cases hv : v ∈ L' i
        · rw [same]; exact off' v (Finset.disjoint_left.mp dis hv)
        · exact off v hv
      have := ((p a).map (Chapter01.rim z)).property.2.2
      simp [zero] at this
    subst b
    have := congrArg Subtype.val ((p a).embedding.injective same)
    exact Prod.ext rfl (Circle.ext this)
  let S := lay three unique e
  have exposed (x : X) : BoundaryPoint 1 x ↔ OnRim S x := by
    rcases rim_chart S edges' stars' x with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨fun _ => a,fun _ => b⟩
    · exact ⟨fun q => absurd b (Chapter10.boundary_not_round q),fun q => absurd q a⟩
  refine ⟨⟨e.symm ∘ r,e.symm.isEmbedding.comp (rc.isClosedEmbedding ri).isEmbedding,?_⟩⟩
  ext x
  change _ ↔ BoundaryPoint 1 x
  rw [exposed]
  constructor
  · rintro ⟨⟨a,z⟩,rfl⟩
    obtain ⟨d,hd,off⟩ := edge a z
    refine ⟨d,hd,fun v hv => ?_⟩
    rw [lay_coordinate]
    change (e (e.symm _)).val v = 0
    rw [e.apply_symm_apply]
    exact off v hv
  · rintro ⟨d,hd,off⟩
    obtain ⟨a,j,ha,hj⟩ := rims d hd
    have off (v) (hv : v ∉ d) : (e x).val v = 0 := by
      rw [← lay_coordinate three unique e]; exact off v hv
    let w : MeshSpace L' := ⟨Fin.append (e x).val (fun _ => 0),fun v => by
        refine Fin.addCases (fun v => ?_) (fun c => ?_) v
        · rw [Fin.append_left]; exact (e x).property.1 v
        · rw [Fin.append_right],⟨j,fun v => by
        refine Fin.addCases (fun v hv => ?_) (fun c _ => ?_) v
        · rw [Fin.append_left]; exact off v fun q => hv (hj v q)
        · rw [Fin.append_right]⟩,by
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left,Fin.append_right,Finset.sum_const_zero,add_zero]
        exact (e x).property.2.2⟩
    have w1 (v) : w.val (Fin.castAdd h v) = (e x).val v := Fin.append_left (e x).val (fun _ => 0) v
    have w0 (c) : w.val (Fin.natAdd n c) = 0 := Fin.append_right (e x).val (fun _ : Fin h => (0:ℝ)) c
    have wj : ∀ v, v ∉ L' j → w.val v = 0 := fun v => by
      refine Fin.addCases (fun v hv => ?_) (fun c _ => ?_) v
      · exact (w1 v).trans (off v fun q => hv (hj v q))
      · exact w0 c
    have inside : w ∈ range (p a).map := by rw [full]; exact ⟨j,ha,wj⟩
    obtain ⟨z,hz⟩ := inside
    have out : w ∉ (p a).core := by
      rw [core]
      exact fun q => (ne_of_gt (show 0 < w.val (Fin.natAdd n a) from q)) (w0 a)
    have one : ‖z.val‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.mp z.property) (not_lt.mp fun q => out ⟨z,q,hz⟩)
    refine ⟨(a,⟨z.val,mem_sphere_zero_iff_norm.mpr one⟩),?_⟩
    change e.symm _ = x
    rw [e.symm_apply_eq]
    apply Subtype.ext
    funext v
    change ((p a).map z).val (Fin.castAdd h v) = _
    rw [hz]
    exact w1 v

/-- The boundary of a compact triangulated surface is homeomorphic to a finite number of disjoint
circles. -/
theorem exercise_4_19 {I V : Type*} [DecidableEq V] {X : Type} [TopologicalSpace X] [CompactSpace X]
    (T : Triangulation I V X) (h : definition_4_16 T) :
    (∃ k, Nonempty (BoundaryParam X k)) ∧
      ∃ k : ℕ, Nonempty ({x : X // BoundaryPoint 1 x} ≃ₜ Fin k × Circle) := by
  obtain ⟨k,_,_,_,_,_,⟨b⟩⟩ := capped_circles T h.1 h.2.1
  exact ⟨⟨k,⟨b⟩⟩,k,⟨(b.embedding.toHomeomorph.trans (Homeomorph.setCongr b.cover)).symm⟩⟩

abbrev BoundaryIsFinitelyManyCircles := @exercise_4_19

/-- Theorem 4.17 for a surface with a given triangulation. -/
theorem theorem_4_17_triangulated {I V : Type*} [DecidableEq V] {X : Type} [TopologicalSpace X]
    [CompactSpace X] [ConnectedSpace X] (T : Triangulation I V X) (h : definition_4_16 T) :
    ∃ a : Normal, Pierced X a ∧ Nonempty (BoundaryParam X a.holes) := by
  obtain ⟨k,m,n,L,closed,holed,b⟩ := capped_circles T h.1 h.2.1
  have conn := holed.connected
  obtain ⟨w⟩ : Nonempty (MeshSpace L) := inferInstance
  have m0 : 0 < m := Fin.pos w.property.2.1.choose
  obtain ⟨v,ne,hp,⟨e⟩⟩ := develop_mesh m0 closed conn
  obtain ⟨a,_,⟨f⟩⟩ := word_normal hp ne
  exact ⟨{a with holes := k},holed.congr (e.trans f),b⟩

end
end Chapter05
end Kinsey.TopologyOfSurfaces

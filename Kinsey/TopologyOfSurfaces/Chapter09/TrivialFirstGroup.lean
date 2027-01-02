import Kinsey.TopologyOfSurfaces.Chapter05.SurfaceClassification
import Kinsey.TopologyOfSurfaces.Chapter06.SurfaceGroups

/-! A compact connected surface whose first homology group is zero is a sphere. If every cycle of
edges is a boundary, edge values in the field of two elements that add up around the triangles are
differences of vertex values. Among the standard polygons this happens only for the sphere. -/

namespace Kinsey.TopologyOfSurfaces.Chapter09
open Chapter04 Chapter04.Words Chapter05 Chapter05.EdgeValues Chapter05.Differences Chapter06 Module
noncomputable section
open scoped Classical

variable {m n : ℕ} {T : Fin m → Corners n} {K : Type*} [Field K]

private def dot (v u : Vertex T) : ℤ := if u.1 = v.1 then 1 else 0

private lemma single_rim (e : Edge T) (v : Vertex T) : edgesToVertices T (Pi.single e 1) v =
    (if e.1.2 = v.1 then 1 else 0) - if e.1.1 = v.1 then 1 else 0 := by
  change ∑ d : Edge T, (Pi.single e (1:ℤ) : Edge T → ℤ) d * _ = _
  rw [Finset.sum_eq_single e (fun d _ ne => by rw [Pi.single_eq_of_ne ne,zero_mul])
    (fun h => absurd (Finset.mem_univ _) h),Pi.single_eq_same,one_mul]

/-- The vertices `a` and `b` are the two ends of a combination of edges. -/
private def Joined (a b : Vertex T) : Prop := ∃ c, edgesToVertices T c = dot b - dot a

private lemma joined_trans {a b c : Vertex T} (h : Joined a b) (k : Joined b c) : Joined a c := by
  obtain ⟨x,hx⟩ := h; obtain ⟨y,hy⟩ := k
  exact ⟨x+y,by rw [map_add,hx,hy]; abel⟩

private lemma joined_symm {a b : Vertex T} (h : Joined a b) : Joined b a := by
  obtain ⟨x,hx⟩ := h
  exact ⟨-x,by rw [map_neg,hx]; abel⟩

private lemma joined_face (i : Fin m) (a b : Vertex T) (ha : a.1 ∈ corners (T i))
    (hb : b.1 ∈ corners (T i)) : Joined a b := by
  have go (a b : Vertex T) (ha : a.1 ∈ corners (T i)) (hb : b.1 ∈ corners (T i))
      (h : a.1 < b.1) : Joined a b := ⟨Pi.single ⟨(a.1,b.1),h,i,ha,hb⟩ 1,by
    funext v; rw [single_rim]; simp only [Pi.sub_apply,dot,eq_comm]⟩
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact go a b ha hb h
  · rw [Subtype.ext h]; exact ⟨0,by rw [map_zero,sub_self]⟩
  · exact joined_symm (go b a hb ha h)

private lemma joined_all (link : Linked T) (a b : Vertex T) : Joined a b := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp a.2
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp b.2
  refine link (fun k => ∀ v : Vertex T, v.1 ∈ corners (T k) → Joined a v) ?_ i j
    (fun v hv => joined_face i a v hi hv) b hj
  intro k l hk adj v hv
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < (corners (T k) ∩ corners (T l)).card by
    have : (corners (T k) ∩ corners (T l)).card = 2 := adj
    omega)
  rw [Finset.mem_inter] at hu
  let w : Vertex T := ⟨u,face_sub (fun i => corners (T i)) k hu.1⟩
  exact joined_trans (hk w hu.1) (joined_face l w v hu.2 hv)

/-- The sum of edge values along a combination of edges. -/
private def sumAlong (z : Edge T → K) : (Edge T → ℤ) →+ K where
  toFun c := ∑ e, (c e : K) * z e
  map_zero' := by simp
  map_add' c d := by simp [add_mul,Finset.sum_add_distrib]

private lemma sum_boundary {z : Edge T → K} (hz : (rim T K).mulVecLin z = 0) (x : Fin m → ℤ) :
    sumAlong z (trianglesToEdges T x) = 0 := by
  have go : ∑ e : Edge T, ((∑ i, x i * along (T i) e.1.1 e.1.2 : ℤ) : K) * z e = 0 := by
    push_cast
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    have : ∑ e : Edge T, (along (T i) e.1.1 e.1.2 : K) * z e = 0 := congrFun hz i
    rw [this,mul_zero]
  exact go

/-- If every cycle of edges is a boundary, values adding up around the triangles are differences. -/
lemma differences_of_trivial (zero : Subsingleton (First T)) (link : Linked T)
    {z : Edge T → K} (hz : (rim T K).mulVecLin z = 0) : ∃ f, slopes T K f = z := by
  have cycles (c : Edge T → ℤ) (hc : edgesToVertices T c = 0) : sumAlong z c = 0 := by
    have q := (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim
      (Submodule.Quotient.mk ⟨c,LinearMap.mem_ker.mpr hc⟩ : First T) 0)
    obtain ⟨x,hx⟩ := q
    have : trianglesToEdges T x = c := hx
    rw [← this]; exact sum_boundary hz x
  rcases isEmpty_or_nonempty (Vertex T) with none | ⟨⟨p⟩⟩
  · exact ⟨fun _ => 0,funext fun e => by
      obtain ⟨i,h⟩ := e.2.2
      exact none.elim ⟨e.1.1,face_sub (fun i => corners (T i)) i h.1⟩⟩
  choose c hc using joined_all link p
  refine ⟨fun v => sumAlong z (c v),funext fun e => ?_⟩
  obtain ⟨i,ha,hb⟩ := e.2.2
  let a : Vertex T := ⟨e.1.1,face_sub (fun i => corners (T i)) i ha⟩
  let b : Vertex T := ⟨e.1.2,face_sub (fun i => corners (T i)) i hb⟩
  change sumAlong z (c b) - sumAlong z (c a) = z e
  have one : sumAlong z (Pi.single e 1) = z e := by
    change ∑ d : Edge T, ((Pi.single e (1:ℤ) : Edge T → ℤ) d : K) * z d = _
    rw [Finset.sum_eq_single e (fun d _ ne => by rw [Pi.single_eq_of_ne ne,Int.cast_zero,zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),Pi.single_eq_same,Int.cast_one,one_mul]
  have closed : edgesToVertices T (c b - c a - Pi.single e 1) = 0 := by
    rw [map_sub,map_sub,hc,hc]
    funext v
    change dot b v - dot p v - (dot a v - dot p v) - edgesToVertices T (Pi.single e 1) v = 0
    rw [single_rim]
    simp only [dot,a,b,eq_comm]
    ring
  have := cycles _ closed
  rw [map_sub,map_sub,one] at this
  exact sub_eq_zero.mp this

/-- A compact connected surface without boundary whose first homology group is zero is a sphere.
The group is that of any finite triangulation, and there is at least one.
-- Nonempty (in `ConnectedSpace`): added because of Errata Kinsey-002. -/
theorem p204_l08_corrected {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (h : Surface X) :
    (∃ m n, ∃ S : Triangulation (Fin m) (Fin n) X, ∃ s : Fin m → Corners n,
      (∀ i, Rising (s i)) ∧ S.labels = fun i => corners (s i)) ∧
    ∀ m n, ∀ S : Triangulation (Fin m) (Fin n) X, ∀ s : Fin m → Corners n,
      (∀ i, Rising (s i)) → (S.labels = fun i => corners (s i)) → Subsingleton (First s) →
      Nonempty (X ≃ₜ Chapter02.UnitTwoSphere) := by
  have := h.1
  refine ⟨?_,fun m n S s us es zero => ?_⟩
  · obtain ⟨m,n,_,⟨S⟩⟩ := surface_triangulable h
    obtain ⟨s,us,es⟩ := rising_labels S (closed_incidence S h)
    exact ⟨m,n,S,s,us,es⟩
  obtain ⟨⟨t,g,l,pos⟩,ha,⟨e⟩⟩ := surface_normal h
  obtain ⟨f⟩ := meshCoordinates S
  have iS : ClosedSurfaceIncidence S.labels := closed_incidence S h
  have hc : PreconnectedSpace (MeshSpace S.labels) :=
    f.surjective.denseRange.preconnectedSpace f.continuous
  rw [es] at f iS hc
  have link := space_linked iS hc
  have none : Subsingleton (Classes (Space s) (ZMod 2)) := by
    refine subsingleton_of_forall_eq 0 fun c => ?_
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨z,hz⟩ := lift_onto us y
    obtain ⟨k,hk⟩ := differences_of_trivial zero link (LinearMap.mem_ker.mp z.2)
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    have := Submodule.sub_mem _ ((lift_exact us z).mpr ⟨k,hk⟩) hz
    rwa [sub_sub_cancel] at this
  have rank := (invariant (K := ZMod 2) (f.symm.trans e)).finrank_eq
  rw [finrank_zero_iff.mpr none] at rank
  rcases t with _ | _
  · rcases Nat.eq_zero_or_pos g with rfl | hg
    · obtain ⟨j⟩ : Nonempty (Pasted [(⟨false,0,l,pos⟩ : Normal).word] ≃ₜ Chapter01.Globe) :=
        sphere_word 0
      exact ⟨(e.trans j).trans globeCoordinates⟩
    · have w : (⟨false,g,l,pos⟩ : Normal).word = HandleWord g := by simp [Normal.word,hg.ne']
      rw [w] at rank
      have := handle_classes 2 hg
      omega
  · have w : (⟨true,g,l,pos⟩ : Normal).word = CrosscapWord g := by simp [Normal.word]
    rw [w] at rank
    have := crosscap_two (pos rfl)
    have := pos rfl
    omega
abbrev TrivialFirstGroupOnlyOnSphere := @p204_l08_corrected

/-- The empty surface has zero first homology group and is not a sphere. -/
theorem p204_l08_counterexample :
    ¬ ∀ (X : Type) [TopologicalSpace X], Surface X → CompactSpace X → PreconnectedSpace X →
      ∀ (m n : ℕ) (S : Triangulation (Fin m) (Fin n) X) (s : Fin m → Corners n),
        (∀ i, Rising (s i)) → (S.labels = fun i => corners (s i)) → Subsingleton (First s) →
        Nonempty (X ≃ₜ Chapter02.UnitTwoSphere) := by
  intro all
  letI : TopologicalSpace Empty := ⊥
  have hs : Surface Empty := ⟨inferInstance,fun x => nomatch x⟩
  obtain ⟨m,n,⟨S⟩⟩ := p083_l04 hs
  obtain ⟨s,us,es⟩ := rising_labels S (closed_incidence S hs)
  have none : IsEmpty (Fin m) := by
    refine ⟨fun i => ?_⟩
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [S.three i]; norm_num : 0 < (S.labels i).card)
    haveI : Nonempty (S.labels i) := ⟨⟨v,hv⟩⟩
    exact (S.chart i (Classical.arbitrary _)).elim
  have edges : IsEmpty (Edge s) := ⟨fun e => by
    obtain ⟨_,i,_⟩ := e.2
    exact none.elim i⟩
  have : Subsingleton (First s) := (Submodule.Quotient.mk_surjective _).subsingleton
  obtain ⟨e⟩ := all Empty hs inferInstance inferInstance m n S s us es this
  exact (e.symm (globeCoordinates (Chapter01.equator 1))).elim
abbrev EmptySurfaceHasTrivialFirstGroup := p204_l08_counterexample

end
end Kinsey.TopologyOfSurfaces.Chapter09

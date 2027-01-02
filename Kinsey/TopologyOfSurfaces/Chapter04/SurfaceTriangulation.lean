import Kinsey.TopologyOfSurfaces.Chapter04.CurveWords
import Kinsey.TopologyOfSurfaces.Chapter04.PolygonFans
import Kinsey.TopologyOfSurfaces.Chapter04.Wedges
import Kinsey.TopologyOfSurfaces.Chapter05.AngleSurfaces
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
Every compact surface is pasted from finitely many polygons, and therefore has a finite
triangulation.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04.Nets
open Set Function Topology Metric Chapter10.Tiling Words Chapter03 Chapter05.Angles
noncomputable section

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]

/-- A map onto a surface which identifies at most finitely many points identifies none. -/
lemma pinch [CompactSpace P] [T2Space P] [T2Space X] {π : P → X} (c : Continuous π)
    (fib : ∀ x, (π ⁻¹' {x}).Finite) {V : Set X} (fV : V.Finite)
    (once : ∀ p q, π p = π q → π p ∉ V → p = q) (surj : Surjective π)
    (thick : ∀ O : Set P, IsOpen O → O.Nonempty → O.Infinite) (flat : ∀ x : X, Flat x) :
    Injective π := by
  intro a b ab
  by_contra ne
  have fF : (π ⁻¹' {π a} \ {a}).Finite := (fib _).subset sdiff_subset
  obtain ⟨A,B,oA,oB,aA,bB,dis⟩ := SeparatedNhds.of_isCompact_isCompact (isCompact_singleton (x := a))
    fF.isCompact (disjoint_left.mpr fun x h k => k.2 h)
  have cl {S : Set P} (h : IsOpen S) : IsClosed (π '' Sᶜ) :=
    (h.isClosed_compl.isCompact.image c).isClosed
  have out : π a ∉ π '' (A ∪ B)ᶜ := by
    rintro ⟨x,hx,e⟩
    by_cases k : x = a
    · exact hx (Or.inl (aA k))
    · exact hx (Or.inr (bB ⟨e,k⟩))
  have fV' : (V \ {π a}).Finite := fV.subset sdiff_subset
  have nb : (π '' (A ∪ B)ᶜ ∪ V \ {π a})ᶜ ∈ 𝓝 (π a) :=
    ((cl (oA.union oB)).union fV'.isClosed).isOpen_compl.mem_nhds fun h =>
      h.elim out fun h => h.2 rfl
  obtain ⟨N,hN,sub,pre⟩ := (flat (π a)).punctured nb
  have inside {x : P} (h : π x ∈ N \ {π a}) : x ∈ A ∪ B := by
    by_contra k
    exact sub h.1 (Or.inl ⟨x,k,rfl⟩)
  have split : N \ {π a} ⊆ π '' Bᶜ ∪ π '' Aᶜ := by
    intro y hy
    obtain ⟨x,rfl⟩ := surj y
    rcases inside hy with h | h
    · exact Or.inl ⟨x,disjoint_left.mp dis h,rfl⟩
    · exact Or.inr ⟨x,fun k => disjoint_left.mp dis k h,rfl⟩
  have clash {x y : P} (h : π x ∈ N \ {π a}) (e : π y = π x) : y = x :=
    (once x y e.symm fun k => sub h.1 (Or.inr ⟨k,h.2⟩)).symm
  have near {O : Set P} (oO : IsOpen O) {z : P} (hz : z ∈ O) (e : π z = π a) :
      ∃ x ∈ O, π x ∈ N \ {π a} := by
    obtain ⟨M,hM,oM,zM⟩ := mem_nhds_iff.mp (c.continuousAt (e ▸ hN : N ∈ 𝓝 (π z)))
    by_contra k
    refine thick _ (oO.inter oM) ⟨z,hz,zM⟩ ((fib (π a)).subset fun x hx => ?_)
    by_contra n
    exact k ⟨x,hx.1,hM hx.2,n⟩
  obtain ⟨x,xA,hx⟩ := near oA (aA rfl) rfl
  obtain ⟨y,yB,hy⟩ := near oB (bB ⟨ab.symm,fun k => ne k.symm⟩) ab.symm
  obtain ⟨_,hz,⟨u,hu,rfl⟩,v,hv,e⟩ := isPreconnected_closed_iff.mp pre _ _ (cl oB) (cl oA) split
    ⟨_,hx,x,disjoint_left.mp dis xA,rfl⟩ ⟨_,hy,y,fun k => disjoint_left.mp dis k yB,rfl⟩
  obtain rfl := clash hz e
  exact (inside hz).elim hv hu

lemma triangulable_congr (e : P ≃ₜ X) (h : definition_4_9 P) : definition_4_9 X := by
  obtain ⟨m,n,pos,⟨T⟩⟩ := h
  refine ⟨m,n,pos,⟨{
    labels := T.labels
    three := T.three
    unique := T.unique
    chart := fun i => e ∘ T.chart i
    continuous := fun i => e.continuous.comp (T.continuous i)
    fibers := fun i j p q => e.injective.eq_iff.trans (T.fibers i j p q)
    cover := ?_
    finalTopology := fun U h => ?_ }⟩⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i,p,hp⟩ := mem_iUnion.mp (T.cover.superset (mem_univ (e.symm x)))
    exact mem_iUnion.mpr ⟨i,p,(congrArg e hp).trans (e.apply_symm_apply x)⟩
  · exact e.isClosed_preimage.mp (T.finalTopology (e ⁻¹' U) h)

lemma plate_infinite {O : Set Plate} (oO : IsOpen O) (h : O.Nonempty) : O.Infinite := by
  obtain ⟨z,hz⟩ := h
  have : Nontrivial Plate := ⟨⟨0,by simp⟩,⟨1,by simp⟩,fun e =>
    zero_ne_one (α := ℂ) (congrArg Subtype.val e)⟩
  have : ConnectedSpace Plate := Subtype.connectedSpace
    ((convex_closedBall _ _).isConnected ⟨0,mem_closedBall_self zero_le_one⟩)
  exact infinite_of_mem_nhds z (oO.mem_nhds hz)

theorem surface_pasted [CompactSpace X] [T2Space X] [Nonempty X] (flat : ∀ x : X, Flat x) :
    ∃ W : List Word, W ≠ [] ∧ (∀ w ∈ W, w ≠ []) ∧ Nonempty (Pasted W ≃ₜ X) := by
  classical
  obtain ⟨s,⟨D⟩⟩ := discs_exist flat
  choose p hp q hq pq using fun i => loop_nontrivial (D.rim_loop i)
  let Γ := ⋃ i, D.rim i
  let V : Set X := (⋃ i, ⋃ j, {x | i ≠ j ∧ x ∈ D.rim i ∩ D.rim j}) ∪ ⋃ i, {p i,q i}
  have fV : V.Finite := by
    refine (finite_iUnion fun i => finite_iUnion fun j => ?_).union
      (finite_iUnion fun i => (finite_singleton _).insert _)
    by_cases e : i = j
    · simp [e]
    · exact (D.meet i j e).subset fun x h => h.2
  have edged : Edged V Γ := Edged.iUnion (fun i => loop_edged (D.rim_loop i)
      (fV.subset inter_subset_right)
      ⟨p i,⟨hp i,Or.inr (mem_iUnion.mpr ⟨i,Or.inl rfl⟩)⟩,
        q i,⟨hq i,Or.inr (mem_iUnion.mpr ⟨i,Or.inr rfl⟩)⟩,pq i⟩)
    fun i j ne x h => Or.inl (mem_iUnion₂.mpr ⟨i,j,ne,h⟩)
  obtain ⟨n,e,web⟩ := edged.web
  obtain ⟨𝓤,fin,cells,cov⟩ := D.patchwork flat
  have := fin.to_subtype
  have := Fintype.ofFinite 𝓤
  choose w w0 g gi gc gr lab rd using fun U : 𝓤 => web.polygon fV (cells U U.2)
  let L : List 𝓤 := Finset.univ.toList
  have nodup : Injective L.get := List.nodup_iff_injective_get.mp (Finset.nodup_toList _)
  let W : List Word := L.map w
  have len : W.length = L.length := List.length_map _
  let at' (j : Fin W.length) : 𝓤 := L.get (j.cast len)
  have word (j : Fin W.length) : W.get j = w (at' j) := by simp [W,at']
  have at_inj : Injective at' := fun j k h => by
    have h : (j.cast len).val = (k.cast len).val := congrArg Fin.val (nodup h)
    exact Fin.ext h
  let E : ℕ → unitInterval → X := fun c => e c
  have reads (j) : Reads (W.get j) (g (at' j)) E := by rw [word]; exact rd _
  let π : C(Pasted W,X) := paste W (fun j => g (at' j)) E reads
  have dense : Dense Γᶜ := by
    change Dense (⋃ i, D.rim i)ᶜ
    rw [compl_iUnion]
    refine dense_iInter_of_isOpen (fun i => (D.rim_loop i).compact.isClosed.isOpen_compl) fun i => ?_
    rw [← interior_eq_empty_iff_dense_compl,eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨y,hy,k⟩ := mem_closure_iff.mp (D.rim_closure i (interior_subset hx)) _
      isOpen_interior hx
    exact (D.cell i).off y k (interior_subset hy)
  have ne : ∀ v ∈ W, v ≠ [] := by
    intro v hv
    obtain ⟨U,-,rfl⟩ := List.mem_map.mp hv
    exact w0 U
  have W0 : W ≠ [] := by
    obtain ⟨x,hx⟩ := dense.nonempty
    obtain ⟨U,hU,-⟩ := cov ⟨mem_univ x,hx⟩
    exact List.ne_nil_of_mem (List.mem_map.mpr ⟨⟨U,hU⟩,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩)
  have tri := pasted_triangulated W0 ne
  have t2 : T2Space (Pasted W) := by
    obtain ⟨_,_,_,⟨T⟩⟩ := tri
    exact hausdorff T
  have surj : Surjective π := by
    have cl : IsClosed (range π) := (isCompact_range π.continuous).isClosed
    have : Γᶜ ⊆ range π := by
      intro x hx
      obtain ⟨U,hU,xU⟩ := cov ⟨mem_univ x,hx⟩
      obtain ⟨z,-,hz⟩ := (gc ⟨U,hU⟩).superset xU
      obtain ⟨k,hk⟩ := List.get_of_mem (Finset.mem_toList.mpr (Finset.mem_univ (⟨U,hU⟩ : 𝓤)))
      refine ⟨Words.tile W (k.cast len.symm) z,?_⟩
      change g (L.get k) z = x
      rw [show L.get k = ⟨U,hU⟩ from hk]
      exact hz
    exact range_eq_univ.mp (dense.closure_eq.symm.trans_subset (closure_minimal this cl)
      |> univ_subset_iff.mp)
  have both (z : Plate) : z ∈ core ∨ z ∈ rims := by
    have : z ∈ core ∪ rims := by rw [core_rims]; trivial
    exact this
  have inner {j : Fin W.length} {z : Plate} (hz : z ∈ core) : g (at' j) z ∈ (at' j : Set X) :=
    gc (at' j) ▸ ⟨z,hz,rfl⟩
  have off {j : Fin W.length} {z : Plate} (hz : z ∈ core) : g (at' j) z ∉ Γ :=
    (cells _ (at' j).2).off _ (inner hz)
  have outer {j : Fin W.length} {z : Plate} (hz : z ∈ rims) : g (at' j) z ∈ Γ :=
    gr _ ⟨z,hz,rfl⟩
  have mark {j : Fin W.length} {z : Plate} (hz : z ∈ rims) :
      ∃ c t, c < n ∧ Marks (W.get j) z c t := by
    rw [rims_range] at hz
    obtain ⟨u,rfl⟩ := hz
    have pos : 0 < (W.get j).length := List.length_pos_iff.mpr (ne _ (List.get_mem W j))
    obtain ⟨x,h0,h1,hx⟩ := rim_position pos u
    obtain ⟨i,hi,t,ht⟩ : ∃ i < (W.get j).length, ∃ t : unitInterval, x = i+t := by
      rcases h1.eq_or_lt with h | h
      · refine ⟨(W.get j).length-1,by omega,1,?_⟩
        rw [h,Nat.cast_sub pos]
        simp
      · refine ⟨⌊x⌋₊,(Nat.floor_lt h0).mpr h,⟨x-⌊x⌋₊,?_,?_⟩,by simp⟩
        · linarith [Nat.floor_le h0]
        · linarith [Nat.lt_floor_add_one x]
    obtain ⟨⟨c,b⟩,hm⟩ : ∃ m, (W.get j)[i]? = some m := ⟨_,List.getElem?_eq_getElem hi⟩
    refine ⟨c,toward b t,lab (at' j) i c b (word j ▸ hm),i,b,hm,?_⟩
    rw [toward_twice,← hx,ht]
    rfl
  have once : ∀ x y : Pasted W, π x = π y → π x ∉ V → x = y := by
    intro x y
    obtain ⟨⟨j,z⟩,rfl⟩ := Quot.exists_rep x
    obtain ⟨⟨k,v⟩,rfl⟩ := Quot.exists_rep y
    intro h nV
    change g (at' j) z = g (at' k) v at h
    change g (at' j) z ∉ V at nV
    rcases both z with hz | hz
    · have hv : v ∈ core := (both v).resolve_right fun m => off hz (h ▸ outer m)
      have same := (cells _ (at' j).2).same (cells _ (at' k).2) (inner hz) (h ▸ inner hv)
      obtain rfl : j = k := at_inj (Subtype.ext same)
      rw [gi _ h]
    · have hv : v ∈ rims := (both v).resolve_left fun m => off m (h ▸ outer hz)
      obtain ⟨c,t,hc,mc⟩ := mark (j := j) hz
      obtain ⟨d,r,hd,md⟩ := mark (j := k) hv
      have ec := reads j z c t mc
      have ed := reads k v d r md
      have same : e c t = e d r := ec.symm.trans (h.trans ed)
      obtain rfl := web.apart c hc d hd t r same fun m => nV (ec.symm ▸ m)
      obtain rfl := web.inj c hc same
      exact Quot.sound ⟨c,t,mc,md⟩
  have fib (x : X) : (π ⁻¹' {x}).Finite := by
    have : π ⁻¹' {x} ⊆ ⋃ j, Words.tile W j '' (g (at' j) ⁻¹' {x}) := by
      intro y hy
      obtain ⟨⟨j,z⟩,rfl⟩ := Quot.exists_rep y
      exact mem_iUnion.mpr ⟨j,z,hy,rfl⟩
    exact (finite_iUnion fun j => ((finite_singleton x).preimage (gi _).injOn).image _).subset this
  have thick (O : Set (Pasted W)) (oO : IsOpen O) (h : O.Nonempty) : O.Infinite := by
    obtain ⟨y,hy⟩ := h
    obtain ⟨⟨j,z⟩,rfl⟩ := Quot.exists_rep y
    have := plate_infinite (oO.preimage (Words.tile W j).continuous) ⟨z,hy⟩
    refine (this.image (f := Words.tile W j) fun a _ b _ h => gi (at' j) (congrArg π h)).mono ?_
    exact image_preimage_subset _ _
  have inj := pinch π.continuous fib fV once surj thick flat
  exact ⟨W,W0,ne,⟨(π.continuous.isClosedEmbedding inj).isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr surj.range_eq).trans (Homeomorph.Set.univ X))⟩⟩

end
end Kinsey.TopologyOfSurfaces.Chapter04.Nets

namespace Kinsey.TopologyOfSurfaces.Chapter04

/-- A nonempty compact surface is triangulable in the sense of Definition 4.9. -/
theorem surface_triangulable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (h : Surface X) : definition_4_9 X := by
  have := h.1
  obtain ⟨W,W0,ne,⟨e⟩⟩ := Nets.surface_pasted fun x => Chapter05.Angles.flat_iff.mpr (h.2 x)
  exact Nets.triangulable_congr e (Words.pasted_triangulated W0 ne)

/-- Every compact surface has a finite triangulation. The empty surface has no triangles. -/
theorem p083_l04 {X : Type*} [TopologicalSpace X] [CompactSpace X] (h : Surface X) :
    ∃ m n, Nonempty (Triangulation (Fin m) (Fin n) X) := by
  rcases isEmpty_or_nonempty X with none | _
  · exact ⟨0,0,⟨{
      labels := Fin.elim0
      three := fun i => i.elim0
      unique := fun i => i.elim0
      chart := fun i => i.elim0
      continuous := fun i => i.elim0
      fibers := fun i => i.elim0
      cover := Set.eq_univ_of_forall fun x => (none.false x).elim
      finalTopology := fun s _ => by
        rw [Set.eq_empty_of_isEmpty s]; exact isClosed_empty }⟩⟩
  · obtain ⟨m,n,_,T⟩ := surface_triangulable h
    exact ⟨m,n,T⟩
abbrev CompactSurfacesAreTriangulable := @p083_l04

end Kinsey.TopologyOfSurfaces.Chapter04

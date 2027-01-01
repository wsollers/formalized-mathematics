import Kinsey.TopologyOfSurfaces.Chapter05.AngleArcs
import Kinsey.TopologyOfSurfaces.Chapter05.AngleNets
import Kinsey.TopologyOfSurfaces.Chapter05.AnglePatches
import Kinsey.TopologyOfSurfaces.Chapter05.AngleSurfaces
import Kinsey.TopologyOfSurfaces.Chapter05.Cells

/-! The Euler number of a two-complex on a compact connected surface, possibly with boundary, is
two less the rank of the circle-valued maps, modulo angles, off one interior point. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Angles
open Set Topology Filter Module Chapter04
noncomputable section

section Counting
variable {V E F X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [Fintype V] [Fintype E] [Fintype F] [Nonempty F]

theorem count_rank (P : Patches F X) (N : Net V E X) (h : P.frame = N.carrier)
    (hX : definition_4_6 1 X) : ∃ p : X, Flat p ∧ Module.Finite ℤ (Winding ({p}ᶜ : Set X)) ∧
      (Fintype.card V : ℤ)-Fintype.card E+Fintype.card F =
        2-finrank ℤ (Winding ({p}ᶜ : Set X)) := by
  classical
  let i0 : F := Classical.arbitrary F
  have : Nonempty V := by
    by_contra hn
    have empty : N.carrier = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      rintro x (⟨v,-⟩ | hx)
      · exact hn ⟨v⟩
      · obtain ⟨e,-⟩ := mem_iUnion.mp hx
        exact hn ⟨N.start e⟩
    obtain ⟨R,hR,k⟩ := P.far isOpen_empty (h.trans empty).subset i0
    exact k (R : ℂ) (by rw [Complex.norm_real]; exact le_abs_self R)
  have flat (i : F) : Flat (P.face i 0) := ⟨P.face i,P.emb i,rfl⟩
  have inj : Function.Injective fun i => P.face i 0 := fun i j e => P.apart i j 0 0 e
  let p := P.face i0 0
  let Q : Finset X := (Finset.univ.erase i0).image fun i => P.face i 0
  have hp : p ∉ Q := by
    intro m
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp m
    exact (Finset.mem_erase.mp hj).1 (inj e)
  have cQ : Q.card+1 = Fintype.card F := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_erase_add_one (Finset.mem_univ _),
      Finset.card_univ]
  have cen : P.centres = insert p (Q : Set X) := by
    ext x; constructor
    · rintro ⟨i,rfl⟩
      by_cases e : i = i0
      · exact .inl (by rw [e])
      · exact .inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
          ⟨e,Finset.mem_univ _⟩)))
    · rintro (rfl | m)
      · exact ⟨i0,rfl⟩
      · obtain ⟨j,-,e⟩ := Finset.mem_image.mp (Finset.mem_coe.mp m)
        exact ⟨j,e⟩
  have hQ : ∀ q ∈ Q, Flat q ∧ Bond p q := by
    intro q hq
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨flat j,bond_all hX (flat i0) (flat j)⟩
  obtain ⟨L⟩ := P.frame_rank
  have hc := fun (θ : X → ℝ) c e => P.frame_const (θ := θ) c e
  rw [h] at L hc
  rw [cen] at L
  obtain ⟨fin,rk⟩ := N.rank hc
  have r := rank_points Q hQ hp
  have f1 := Module.Finite.equiv L.symm
  have f2 := r.1.mp f1
  have r2 := r.2 f2
  rw [L.finrank_eq] at r2
  refine ⟨p,flat i0,f2,?_⟩
  omega

end Counting

section Complexes
variable {I X : Type*} [TopologicalSpace X] {C : Cells I X} {K : Set I}

lemma core_open (hK : CellComplex C K) (hR : Realization C K = univ) (hd : ∀ i ∈ K, C.dim i ≤ 2)
    {i : I} (hi : i ∈ K) (h2 : C.dim i = 2) : IsOpen (C.core i) := by
  have e : C.core i = (⋃ j ∈ K \ {i}, closure (C.core j))ᶜ := by
    ext x
    rw [mem_compl_iff,mem_iUnion₂]
    constructor
    · rintro hx ⟨j,⟨hj,ne⟩,m⟩
      rcases (p062_l24 C (hK.2.1 j hj) x).mp m with k | ⟨l,hl,k⟩
      · exact disjoint_left.mp (hK.2.2.2 hi hj (Ne.symm ne)) hx k
      · have lt := ((hK.2.1 j hj).1.2.2.1 l hl).1
        have le := hd j hj
        refine disjoint_left.mp (hK.2.2.2 hi (hK.2.2.1 j hj hl) fun e => ?_) hx k
        rw [e] at h2; omega
    · intro hn
      obtain ⟨j,⟨hj,hx⟩,-⟩ := (p064_l16 C hK x).mp (hR ▸ mem_univ x)
      by_cases e : j = i
      · exact e ▸ hx
      · exact (hn ⟨j,⟨hj,e⟩,subset_closure hx⟩).elim
  rw [e]
  exact ((hK.1.sdiff).isClosed_biUnion fun _ _ => isClosed_closure).isOpen_compl

lemma face_chart (hK : CellComplex C K) (hR : Realization C K = univ) (hd : ∀ i ∈ K, C.dim i ≤ 2)
    {i : I} (hi : i ∈ K) (h2 : C.dim i = 2) :
    ∃ ψ : ℂ → X, IsOpenEmbedding ψ ∧ range ψ = C.core i := by
  obtain ⟨e⟩ := (hK.2.1 i hi).1.1
  rw [h2] at e
  let l : ℂ ≃L[ℝ] Chapter02.Point 2 := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Chapter02.Point,Chapter02.p013_l25])
  let q : ℂ ≃ₜ C.core i := (l.toHomeomorph.trans Homeomorph.unitBall).trans e.symm
  refine ⟨Subtype.val ∘ q,(core_open hK hR hd hi h2).isOpenEmbedding_subtypeVal.comp
    q.isOpenEmbedding,?_⟩
  rw [range_comp,q.range_coe,image_univ,Subtype.range_coe]

lemma edge_arc [CompactSpace X] [T2Space X] (hK : CellComplex C K) {i : I} (hi : i ∈ K)
    (h1 : C.dim i = 1) : ∃ a : ℝ → X, ContinuousOn a (Icc 0 1) ∧
      (∃ v ∈ K, C.dim v = 0 ∧ a 0 ∈ C.core v) ∧ (∃ v ∈ K, C.dim v = 0 ∧ a 1 ∈ C.core v) ∧
      InjOn a (Ioo 0 1) ∧ a '' Ioo 0 1 = C.core i := by
  have D := hK.2.1 i hi
  have dim (v) (hv : v ∈ C.faces i) : C.dim v = 0 := (p062_l14 C D hv).2.1 h1
  obtain ⟨e⟩ := D.1.1
  rw [h1] at e
  obtain ⟨c,hc⟩ := line_of (interval_disc.trans e.symm)
  have fin : (closure (C.core i) \ C.core i).Finite := by
    rw [D.1.2.2.2]
    refine D.1.2.1.biUnion fun v hv => ?_
    obtain ⟨⟨x,hx⟩,-⟩ := definition_4_1_0 C (hK.2.1 v (hK.2.2.1 i hi hv)) (dim v hv)
    rw [hx]; exact finite_singleton x
  have pick {x : X} (hx : x ∈ closure (C.core i) \ C.core i) :
      ∃ v ∈ K, C.dim v = 0 ∧ x ∈ C.core v := by
    rw [D.1.2.2.2] at hx
    obtain ⟨v,hv,m⟩ := mem_iUnion₂.mp hx
    exact ⟨v,hK.2.2.1 i hi hv,dim v hv,m⟩
  obtain ⟨a,ca,a0,a1,ia,ma⟩ := hc.close fin
  exact ⟨a,ca,pick a0,pick a1,ia,ma⟩

abbrev Layer (C : Cells I X) (K : Set I) (n : ℕ) := {i : I // i ∈ K ∧ C.dim i = n}

lemma layer_finite (hK : CellComplex C K) (n : ℕ) : Finite (Layer C K n) :=
  (hK.1.subset fun i (h : i ∈ K ∧ C.dim i = n) => h.1).to_subtype

lemma layer_card (hK : CellComplex C K) (n : ℕ) [Fintype (Layer C K n)] :
    Fintype.card (Layer C K n) = level C.dim hK.1.toFinset n :=
  Fintype.card_of_subtype _ fun i => by
    rw [Finset.mem_filter,hK.1.mem_toFinset]

/-- The open faces, and the net of vertices and edges, of a complex that fills the space. -/
theorem cells_pieces [CompactSpace X] [T2Space X] (hK : CellComplex C K)
    (hR : Realization C K = univ) (le : ∀ i ∈ K, C.dim i ≤ 2) :
    ∃ (P : Patches (Layer C K 2) X) (N : Net (Layer C K 0) (Layer C K 1) X),
      P.frame = N.carrier := by
  classical
  have same {i j : I} (hi : i ∈ K) (hj : j ∈ K) {x : X} (a : x ∈ C.core i) (b : x ∈ C.core j) :
      i = j := by
    by_contra ne
    exact disjoint_left.mp (hK.2.2.2 hi hj ne) a b
  choose ψ oψ rψ using fun i : Layer C K 2 => face_chart hK hR le i.2.1 i.2.2
  have vertex (v : Layer C K 0) : ∃ x, C.core v.val = {x} :=
    (definition_4_1_0 C (hK.2.1 v v.2.1) v.2.2).1
  choose node hnode using vertex
  choose arc ca s0 s1 ia ma using fun e : Layer C K 1 => edge_arc hK e.2.1 e.2.2
  choose a0 k0 d0 m0 using s0
  choose a1 k1 d1 m1 using s1
  have mn (v : Layer C K 0) : node v ∈ C.core v.val := by rw [hnode]; rfl
  have at_node (v : Layer C K 0) {x : X} (h : x ∈ C.core v.val) : x = node v := by
    rw [hnode] at h; exact h
  have on (e : Layer C K 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : arc e t ∈ C.core e.val :=
    ma e ▸ mem_image_of_mem _ ht
  let P : Patches (Layer C K 2) X := ⟨ψ,oψ,fun i j z w e => Subtype.ext (same i.2.1 j.2.1
    (rψ i ▸ mem_range_self z) (by rw [e]; exact rψ j ▸ mem_range_self w))⟩
  let N : Net (Layer C K 0) (Layer C K 1) X :=
    { node := node
      arc := arc
      start := fun e => ⟨a0 e,k0 e,d0 e⟩
      stop := fun e => ⟨a1 e,k1 e,d1 e⟩
      node_inj := fun v w e => Subtype.ext (same v.2.1 w.2.1 (mn v) (e ▸ mn w))
      arc_cont := ca
      arc_zero := fun e => at_node ⟨a0 e,k0 e,d0 e⟩ (m0 e)
      arc_one := fun e => at_node ⟨a1 e,k1 e,d1 e⟩ (m1 e)
      arc_inj := fun e e' s t hs ht h => by
        have q : e = e' := Subtype.ext (same e.2.1 e'.2.1 (on e hs) (h ▸ on e' ht))
        subst q
        exact ⟨rfl,ia e hs ht h⟩
      arc_node := fun e v s hs h => by
        have q := same e.2.1 v.2.1 (on e hs) (h ▸ mn v)
        have := e.2.2
        rw [q,v.2.2] at this
        exact zero_ne_one this }
  have frame : P.frame = N.carrier := by
    ext x
    obtain ⟨i,⟨hi,hx⟩,-⟩ := (p064_l16 C hK x).mp (hR ▸ mem_univ x)
    have off (h : C.dim i ≠ 2) : x ∈ P.frame := by
      intro m
      obtain ⟨j,hj⟩ := mem_iUnion.mp m
      have hj : x ∈ C.core j.val := rψ j ▸ hj
      exact h (same hi j.2.1 hx hj ▸ j.2.2)
    have := le i hi
    rcases (by omega : C.dim i = 0 ∨ C.dim i = 1 ∨ C.dim i = 2) with h | h | h
    · refine ⟨fun _ => ?_,fun _ => off (by omega)⟩
      rw [at_node ⟨i,hi,h⟩ hx]
      exact N.node_mem ⟨i,hi,h⟩
    · refine ⟨fun _ => ?_,fun _ => off (by omega)⟩
      obtain ⟨t,ht,rfl⟩ := (ma ⟨i,hi,h⟩).symm ▸ hx
      exact N.arc_mem ⟨i,hi,h⟩ (Ioo_subset_Icc_self ht)
    · constructor
      · intro m
        refine (m (mem_iUnion.mpr ⟨⟨i,hi,h⟩,?_⟩)).elim
        change x ∈ range (ψ ⟨i,hi,h⟩)
        rw [rψ]; exact hx
      · have vert (v : Layer C K 0) (e : x = node v) : False := by
          have q := same hi v.2.1 hx (e ▸ mn v)
          have := v.2.2
          rw [← q,h] at this; omega
        rintro (⟨v,e⟩ | m)
        · exact (vert v e.symm).elim
        · obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp m
          rcases Net.ends ht with rfl | rfl | ht
          · exact (vert _ (N.arc_zero e)).elim
          · exact (vert _ (N.arc_one e)).elim
          · have q := same hi e.2.1 hx (on e ht)
            have := e.2.2
            rw [← q,h] at this; omega
  exact ⟨P,N,frame⟩

theorem cells_rank [CompactSpace X] [T2Space X] [PreconnectedSpace X] (hK : CellComplex C K)
    (hR : Realization C K = univ) (hd : HasDimension C K 2) (hX : definition_4_6 1 X) :
    ∃ p : X, Flat p ∧ Module.Finite ℤ (Winding ({p}ᶜ : Set X)) ∧
      CellEuler C K hK = 2-finrank ℤ (Winding ({p}ᶜ : Set X)) := by
  have le : ∀ i ∈ K, C.dim i ≤ 2 := fun i hi => hd.2 (mem_image_of_mem _ hi)
  have (n : ℕ) := layer_finite hK n
  letI (n : ℕ) : Fintype (Layer C K n) := Fintype.ofFinite _
  have : Nonempty (Layer C K 2) := by
    obtain ⟨i,hi,h⟩ := hd.1
    exact ⟨⟨i,hi,h⟩⟩
  obtain ⟨P,N,frame⟩ := cells_pieces hK hR le
  obtain ⟨p,fp,fin,rk⟩ := count_rank P N frame hX
  refine ⟨p,fp,fin,?_⟩
  rw [layer_card hK,layer_card hK,layer_card hK] at rk
  rw [← rk]
  exact p103_l17 C.dim hK.1.toFinset fun i hi => le i (hK.1.mem_toFinset.mp hi)

end Complexes
end
end Kinsey.TopologyOfSurfaces.Chapter05.Angles

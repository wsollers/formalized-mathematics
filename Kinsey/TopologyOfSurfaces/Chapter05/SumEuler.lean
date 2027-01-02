import Kinsey.TopologyOfSurfaces.Chapter05.SplitSeams
import Kinsey.TopologyOfSurfaces.Chapter05.SumTable

/-!
Exercise 5.11(1): the Euler characteristic of a connected sum. Complexes are cut along open and
closed parts, so the surfaces need not be connected.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words Set Topology Function Metric
noncomputable section
universe u v

section Pull
variable {I X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Cells seen in a part of the space. -/
def pullCells (C : Cells I X) (j : Y → X) : Cells I Y where
  dim := C.dim
  core i := j ⁻¹' C.core i
  faces := C.faces

/-- The cells which lie in an open and closed part. -/
def heldCells (C : Cells I X) (K : Set I) (j : Y → X) : Set I := {i ∈ K | C.core i ⊆ range j}

variable {C : Cells I X} {K : Set I} {j : Y → X}

lemma pull_data (hj : IsOpenEmbedding j) {i : I} (h : CellData C i) (s : C.core i ⊆ range j) :
    CellData (pullCells C j) i := by
  obtain ⟨⟨e⟩,f,d,b⟩ := h
  refine ⟨⟨(hj.toIsEmbedding.homeomorphImage _).trans
    ((Homeomorph.setCongr (image_preimage_eq_iff.mpr s)).trans e)⟩,f,d,?_⟩
  change closure (j ⁻¹' C.core i) \ j ⁻¹' C.core i = ⋃ k ∈ C.faces i, j ⁻¹' C.core k
  rw [← hj.isOpenMap.preimage_closure_eq_closure_preimage hj.continuous,← preimage_sdiff,b]
  simp only [preimage_iUnion]

omit [TopologicalSpace Y] in
lemma held_faces (cj : IsClosed (range j)) (hK : CellComplex C K) {i f : I}
    (hi : i ∈ heldCells C K j) (hf : f ∈ C.faces i) : f ∈ heldCells C K j := by
  refine ⟨hK.2.2.1 i hi.1 hf,fun x hx => ?_⟩
  have : x ∈ closure (C.core i) \ C.core i := by
    rw [(hK.2.1 i hi.1).1.2.2.2]; exact mem_iUnion₂.mpr ⟨f,hf,hx⟩
  exact closure_minimal hi.2 cj this.1

lemma pull_complex (hj : IsOpenEmbedding j) (cj : IsClosed (range j)) (hK : CellComplex C K) :
    CellComplex (pullCells C j) (heldCells C K j) :=
  ⟨hK.1.subset fun _ h => h.1,fun i hi => ⟨pull_data hj (hK.2.1 i hi.1).1 hi.2,
    fun f hf => pull_data hj ((hK.2.1 i hi.1).2.1 f hf) (held_faces cj hK hi hf).2,
    fun _ hf _ hg ne => ((hK.2.1 i hi.1).2.2 hf hg ne).preimage _⟩,
    fun _ hi _ hf => held_faces cj hK hi hf,
    fun _ hi _ hk ne => (hK.2.2.2 hi.1 hk.1 ne).preimage _⟩

lemma core_connected {i : I} (h : CellData C i) : IsPreconnected (C.core i) := by
  obtain ⟨e⟩ := h.1
  have : PreconnectedSpace (Disc (C.dim i)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball 0 1).isPreconnected
  exact isPreconnected_iff_preconnectedSpace.mpr
    (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)

omit [TopologicalSpace Y] in
lemma core_held (cj : IsClopen (range j)) (hK : CellComplex C K) {i : I} (hi : i ∈ K) {x : X}
    (hx : x ∈ C.core i) (m : x ∈ range j) : i ∈ heldCells C K j :=
  ⟨hi,(core_connected (hK.2.1 i hi).1).subset_isClopen cj ⟨x,hx,m⟩⟩

lemma pull_fills (cj : IsClopen (range j)) (hK : CellComplex C K)
    (hR : Realization C K = univ) : Realization (pullCells C j) (heldCells C K j) = univ := by
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨i,⟨hi,hy⟩,-⟩ := (p064_l16 C hK (j y)).mp (hR ▸ mem_univ _)
  exact mem_iUnion₂.mpr ⟨i,core_held cj hK hi hy ⟨y,rfl⟩,subset_closure hy⟩

end Pull

/-- Some finite complex with cells of dimension at most two fills `X` and has characteristic `c`. -/
def Counts (X : Type*) [TopologicalSpace X] (c : ℤ) : Prop :=
  ∃ (I : Type u) (C : Cells I X) (K : Set I) (hK : CellComplex C K),
    Realization C K = univ ∧ (∀ i ∈ K, C.dim i ≤ 2) ∧ CellEuler C K hK = c

lemma Counts.congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {c : ℤ}
    (h : Counts.{u} X c) (e : Y ≃ₜ X) : Counts.{u} Y c := by
  obtain ⟨I,C,K,hK,hR,le,rfl⟩ := h
  have r : range e = univ := e.surjective.range_eq
  have same : heldCells C K e = K := by
    ext i; exact ⟨fun h => h.1,fun h => ⟨h,by rw [r]; exact subset_univ _⟩⟩
  have cl : IsClopen (range e) := r ▸ isClopen_univ
  refine ⟨I,pullCells C e,heldCells C K e,pull_complex e.isOpenEmbedding cl.1 hK,
    pull_fills cl hK hR,fun i hi => le i hi.1,?_⟩
  change alternating C.dim _ = alternating C.dim _
  congr 1
  ext i; simp [same]

lemma Counts.of {X V : Type*} {I : Type u} [TopologicalSpace X] [TopologicalSpace V] {C : Cells I V}
    {K : Set I} (hK : CellComplex C K) (hd : HasDimension C K 2) (f : X ≃ₜ Realization C K) :
    Counts.{u} X (CellEuler C K hK) :=
  Counts.congr ⟨I,insideCells C K,K,complex_inside hK,whole_inside,
    fun _ hi => hd.2 (mem_image_of_mem _ hi),rfl⟩ f

/-- A complex on two separate parts is a complex on each. -/
lemma Counts.split {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {c : ℤ} (h : Counts.{u} Z c) (e : Z ≃ₜ X ⊕ Y) :
    ∃ a b, c = a + b ∧ Counts.{u} X a ∧ Counts.{u} Y b := by
  classical
  obtain ⟨I,C,K,hK,hR,le,rfl⟩ := h.congr e.symm
  have cl : IsClopen (range (Sum.inl : X → X ⊕ Y)) := isClopen_range_inl
  have cr : IsClopen (range (Sum.inr : Y → X ⊕ Y)) := isClopen_range_inr
  let hA := pull_complex .inl cl.1 hK
  let hB := pull_complex .inr cr.1 hK
  refine ⟨_,_,?_,⟨I,_,_,hA,pull_fills cl hK hR,fun i hi => le i hi.1,rfl⟩,
    ⟨I,_,_,hB,pull_fills cr hK hR,fun i hi => le i hi.1,rfl⟩⟩
  have full : hK.1.toFinset = hA.1.toFinset ∪ hB.1.toFinset := by
    ext i
    rw [Finset.mem_union,hK.1.mem_toFinset,hA.1.mem_toFinset,hB.1.mem_toFinset]
    refine ⟨fun hi => ?_,fun h => h.elim And.left And.left⟩
    obtain ⟨x,hx⟩ := core_nonempty C (hK.2.1 i hi)
    rcases x with x | y
    · exact .inl (core_held cl hK hi hx ⟨x,rfl⟩)
    · exact .inr (core_held cr hK hi hx ⟨y,rfl⟩)
  have apart : Disjoint hA.1.toFinset hB.1.toFinset := by
    refine Finset.disjoint_left.mpr fun i a b => ?_
    rw [hA.1.mem_toFinset] at a
    rw [hB.1.mem_toFinset] at b
    obtain ⟨x,hx⟩ := core_nonempty C (hK.2.1 i a.1)
    obtain ⟨y,rfl⟩ := a.2 hx
    obtain ⟨z,k⟩ := b.2 hx
    exact Sum.inr_ne_inl k
  change alternating C.dim hK.1.toFinset = alternating C.dim hA.1.toFinset + alternating C.dim hB.1.toFinset
  rw [full]
  exact Finset.sum_union apart

/-- On a compact surface the count does not depend on the complex. -/
theorem Counts.unique {X : Type*} [TopologicalSpace X] [CompactSpace X] (hX : Surface X) {a b : ℤ}
    (h : Counts.{u} X a) (h' : Counts.{v} X b) : a = b := by
  have := hX.1
  obtain ⟨I,C,K,hK,hR,le,rfl⟩ := h
  obtain ⟨J,D,L,hL,hS,le',rfl⟩ := h'
  have (n : ℕ) := Angles.layer_finite hK n
  have (n : ℕ) := Angles.layer_finite hL n
  letI (n : ℕ) : Fintype (Angles.Layer C K n) := Fintype.ofFinite _
  letI (n : ℕ) : Fintype (Angles.Layer D L n) := Fintype.ofFinite _
  obtain ⟨P,N,f⟩ := Angles.cells_pieces hK hR le
  obtain ⟨Q,M,g⟩ := Angles.cells_pieces hL hS le'
  have k := Angles.count_same (fun x => .inl (hX.2 x)) P N f Q M g
  simp only [Angles.layer_card hK,Angles.layer_card hL] at k
  exact (p103_l17 C.dim hK.1.toFinset fun i hi => le i (hK.1.mem_toFinset.mp hi)).trans
    (k.trans (p103_l17 D.dim hL.1.toFinset fun i hi => le' i (hL.1.mem_toFinset.mp hi)).symm)

lemma Counts.normal {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (h : Surface X) {a : Normal} (ha : a.holes = 0) (e : X ≃ₜ Pasted [a.word]) :
    Counts.{0} X a.chi := by
  have := h.1
  obtain ⟨m,n,_,⟨T⟩⟩ := surface_triangulable h
  refine ⟨_,_,_,simplex_complex T,simplex_fills T,fun s hs => simplex_flat T hs,?_⟩
  rw [simplex_euler,triangulated_chi T (closed_incidence T h) ha e]

lemma sum_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] (hX : Surface X) (hY : Surface Y) (p : Patch X) (q : Patch Y)
    (φ : Circle ≃ₜ Circle) : CompactSpace (ConnectedSum hX hY p q φ) := by
  have : CompactSpace p.rest :=
    isCompact_iff_compactSpace.mp p.openCore.isClosed_compl.isCompact
  have : CompactSpace q.rest :=
    isCompact_iff_compactSpace.mp q.openCore.isClosed_compl.isCompact
  exact (summed hX hY p q φ).quot.surjective.compactSpace (summed hX hY p q φ).quot.continuous

lemma part_split {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClopen A) :
    Nonempty (X ≃ₜ (Aᶜ : Set X) ⊕ A) :=
  ⟨(Chapter04.joined hA.compl.isOpen.isOpenEmbedding_subtypeVal hA.isOpen.isOpenEmbedding_subtypeVal
    (fun b c h => b.2 (h ▸ c.2)) fun y => by
      by_cases h : y ∈ A
      · exact .inr ⟨⟨y,h⟩,rfl⟩
      · exact .inl ⟨⟨y,h⟩,rfl⟩).symm⟩

/-- Exercise 5.11(1) (p. 107, PDF 113). The Euler characteristic of a connected sum of two
surfaces is the sum of their characteristics less two, whichever finite two-complexes are used to
compute the three numbers. The surfaces are compact, as surfaces made of finitely many polygons
are, but they need not be connected. -/
theorem exercise_5_11_1 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [CompactSpace Y] (hX : Surface X) (hY : Surface Y) (p : Patch X) (q : Patch Y)
    (φ : Circle ≃ₜ Circle)
    {I J L U V W : Type*} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    {C : Cells I U} {K : Set I} (hK : CellComplex C K) (dK : HasDimension C K 2)
    (f : X ≃ₜ Realization C K)
    {D : Cells J V} {M : Set J} (hM : CellComplex D M) (dM : HasDimension D M 2)
    (g : Y ≃ₜ Realization D M)
    {E : Cells L W} {N : Set L} (hN : CellComplex E N) (dN : HasDimension E N 2)
    (h : ConnectedSum hX hY p q φ ≃ₜ Realization E N) :
    CellEuler E N hN = CellEuler C K hK + CellEuler D M hM - 2 := by
  have := hX.1
  have := hY.1
  let A := connectedComponent (p.map (Chapter01.rim 1))
  let B := connectedComponent (q.map (Chapter01.rim 1))
  have cA : IsClopen A := part_clopen hX _
  have cB : IsClopen B := part_clopen hY _
  have hA : Surface A := open_part hX cA.isOpen
  have hB : Surface B := open_part hY cB.isOpen
  have hA' : Surface (Aᶜ : Set X) := open_part hX cA.compl.isOpen
  have hB' : Surface (Bᶜ : Set Y) := open_part hY cB.compl.isOpen
  have hp : range p.map ⊆ A := disc_inside p _
  have hq : range q.map ⊆ B := disc_inside q _
  have : CompactSpace A := isCompact_iff_compactSpace.mp cA.isClosed.isCompact
  have : CompactSpace B := isCompact_iff_compactSpace.mp cB.isClosed.isCompact
  have : CompactSpace (Aᶜ : Set X) := isCompact_iff_compactSpace.mp cA.compl.isClosed.isCompact
  have : CompactSpace (Bᶜ : Set Y) := isCompact_iff_compactSpace.mp cB.compl.isClosed.isCompact
  have : ConnectedSpace A := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have : ConnectedSpace B := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨s⟩ := part_split cA
  obtain ⟨t⟩ := part_split cB
  obtain ⟨a',a,ha,a1,a2⟩ := (Counts.of hK dK f).split s
  obtain ⟨b',b,hb,b1,b2⟩ := (Counts.of hM dM g).split t
  obtain ⟨k⟩ := sum_part cA hX hA hY p q φ hp
  obtain ⟨c',c,hc,c1,c2⟩ := (Counts.of hN dN h).split k
  obtain ⟨k⟩ := sum_comm hA hY (p.within hp) q φ
  obtain ⟨l⟩ := sum_part cB hY hB hA q (p.within hp) φ.symm hq
  obtain ⟨d',d,hd,d1,d2⟩ := c2.split (k.trans l)
  obtain ⟨m,m0,⟨x⟩⟩ := surface_normal hA
  obtain ⟨n,n0,⟨y⟩⟩ := surface_normal hB
  obtain ⟨z⟩ := sum_type hB hA n0 m0 y x (q.within hq) (p.within hp) φ.symm
  have := sum_compact hB hA (q.within hq) (p.within hp) φ.symm
  have := sum_connected hB hA (q.within hq) (p.within hp) φ.symm
  have hS := exercise_4_7_surface hB hA (q.within hq) (p.within hp) φ.symm
  have e0 : (n.add m).holes = 0 := by
    cases n; cases m; unfold Normal.add; split_ifs <;> rfl
  have q1 := a1.unique hA' c1
  have q2 := b1.unique hB' d1
  have q3 := a2.unique hA (Counts.normal hA m0 x)
  have q4 := b2.unique hB (Counts.normal hB n0 y)
  have q5 := d2.unique hS (Counts.normal hS e0 z)
  rw [Normal.add_chi n0 m0] at q5
  omega
abbrev ConnectedSumCharacteristic := @exercise_5_11_1

end
end Kinsey.TopologyOfSurfaces.Chapter05

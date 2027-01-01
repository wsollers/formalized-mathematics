import Kinsey.TopologyOfSurfaces.Chapter05.AngleTotals
import Kinsey.TopologyOfSurfaces.Chapter07.Covering

/-! Theorem 7.19. The open faces, edges and vertices of any finite complex downstairs are lifted one
sheet at a time, without the small subdivision that the book assumes. -/

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Set Topology Chapter04 Chapter05 Chapter05.Angles
noncomputable section

section Lifts
variable {X Y V E F : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}

abbrev Over (p : X → Y) {J : Type*} (c : J → Y) := Σ j, ↥(p ⁻¹' {c j})

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma over_card {J : Type*} [Fintype J] {n : ℕ} (hn : ∀ y, Nonempty (↥(p ⁻¹' {y}) ≃ Fin n))
    (c : J → Y) : Finite (Over p c) ∧ Nat.card (Over p c) = n*Fintype.card J := by
  have a (j : J) : ↥(p ⁻¹' {c j}) ≃ Fin n := (hn (c j)).some
  let e : Over p c ≃ J × Fin n := (Equiv.sigmaCongrRight a).trans (Equiv.sigmaEquivProd _ _)
  exact ⟨Finite.of_equiv _ e.symm,by
    rw [Nat.card_congr e,Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_fin,mul_comm]⟩

theorem patches_lift (hp : IsCoveringMap p) (P : Patches F Y) :
    ∃ Q : Patches (Over p fun i => P.face i 0) X, Q.frame = p ⁻¹' P.frame := by
  have lift (i : F) (z : ℂ) (x : X) (h : p x = P.face i z) :
      ∃ L : C(ℂ,X), L z = x ∧ p ∘ L = P.face i :=
    (hp.existsUnique_continuousMap_lifts ⟨P.face i,(P.emb i).continuous⟩ z x h).exists
  choose L L0 hL using fun j : Over p fun i => P.face i 0 => lift j.1 0 j.2.val j.2.2
  let Q : Patches (Over p fun i => P.face i 0) X := ⟨fun j => L j,fun j =>
      hp.isLocalHomeomorph.isOpenEmbedding_of_comp (by rw [hL]; exact P.emb j.1) (L j).continuous,
    fun i j z w e => by
      have q : P.face i.1 z = P.face j.1 w := by
        rw [← hL i,← hL j]; exact congrArg p e
      obtain ⟨i,x⟩ := i
      obtain ⟨j,y⟩ := j
      obtain rfl : i = j := P.apart _ _ _ _ q
      obtain rfl := (P.emb i).injective q
      have same := hp.eq_of_comp_eq (L ⟨i,x⟩).continuous (L ⟨i,y⟩).continuous
        ((hL ⟨i,x⟩).trans (hL ⟨i,y⟩).symm) z e
      exact congrArg (Sigma.mk i) (Subtype.ext
        ((L0 ⟨i,x⟩).symm.trans ((congrFun same 0).trans (L0 ⟨i,y⟩))))⟩
  refine ⟨Q,Set.ext fun x => not_congr ?_⟩
  rw [mem_iUnion,mem_iUnion]
  constructor
  · rintro ⟨j,z,rfl⟩
    exact ⟨j.1,z,(congrFun (hL j) z).symm⟩
  · rintro ⟨i,z,h⟩
    obtain ⟨M,Mz,hM⟩ := lift i z x h.symm
    let j : Over p fun i => P.face i 0 := ⟨i,M 0,congrFun hM 0⟩
    have same := hp.eq_of_comp_eq (L j).continuous M.continuous ((hL j).trans hM.symm) 0 (L0 j)
    exact ⟨j,z,(congrFun same z).trans Mz⟩

theorem net_lift (hp : IsCoveringMap p) (N : Net V E Y) :
    ∃ M : Net (Over p N.node) (Over p fun e => N.arc e 0) X, M.carrier = p ⁻¹' N.carrier := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  let g (e : E) : C(ℝ,Y) := ⟨fun t => N.arc e (projIcc 0 1 zero_le_one t),
    (continuousOn_iff_continuous_restrict.mp (N.arc_cont e)).comp
      (continuous_projIcc (h := zero_le_one))⟩
  have hg (e : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : g e t = N.arc e t := by
    change N.arc e (projIcc 0 1 zero_le_one t) = _
    rw [projIcc_of_mem _ ht]
  have lift (e : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : X) (h : p x = N.arc e t) :
      ∃ L : C(ℝ,X), L t = x ∧ p ∘ L = g e :=
    (hp.existsUnique_continuousMap_lifts (g e) t x (h.trans (hg e ht).symm)).exists
  choose L L0 hL using fun j : Over p fun e => N.arc e 0 => lift j.1 h0 j.2.val j.2.2
  have at_ (j) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : p (L j t) = N.arc j.1 t :=
    (congrFun (hL j) t).trans (hg _ ht)
  let M : Net (Over p N.node) (Over p fun e => N.arc e 0) X :=
    { node := fun v => v.2.val
      arc := fun j => L j
      start := fun j => ⟨N.start j.1,j.2.val,(show p j.2.val = _ from j.2.2).trans (N.arc_zero _)⟩
      stop := fun j => ⟨N.stop j.1,L j 1,(at_ j h1).trans (N.arc_one _)⟩
      node_inj := by
        rintro ⟨v,x,hx⟩ ⟨w,y,hy⟩ (rfl : x = y)
        obtain rfl : v = w := N.node_inj ((show p x = _ from hx).symm.trans hy)
        rfl
      arc_cont := fun j => (L j).continuous.continuousOn
      arc_zero := fun j => L0 j
      arc_one := fun j => rfl
      arc_inj := fun i j s t hs ht e => by
        have q : N.arc i.1 s = N.arc j.1 t := by
          rw [← at_ i (Ioo_subset_Icc_self hs),← at_ j (Ioo_subset_Icc_self ht)]
          exact congrArg p e
        obtain ⟨i,x⟩ := i
        obtain ⟨j,y⟩ := j
        obtain ⟨a,rfl⟩ := N.arc_inj _ _ _ _ hs ht q
        obtain rfl : i = j := a
        have same := hp.eq_of_comp_eq (L ⟨i,x⟩).continuous (L ⟨i,y⟩).continuous
          ((hL ⟨i,x⟩).trans (hL ⟨i,y⟩).symm) s e
        exact ⟨congrArg (Sigma.mk i) (Subtype.ext
          ((L0 ⟨i,x⟩).symm.trans ((congrFun same 0).trans (L0 ⟨i,y⟩)))),rfl⟩
      arc_node := fun j v s hs e => N.arc_node j.1 v.1 s hs
        ((at_ j (Ioo_subset_Icc_self hs)).symm.trans ((congrArg p e).trans v.2.2)) }
  refine ⟨M,Set.ext fun x => ⟨?_,?_⟩⟩
  · rintro (⟨v,rfl⟩ | m)
    · change p v.2.val ∈ N.carrier
      rw [show p v.2.val = N.node v.1 from v.2.2]
      exact N.node_mem v.1
    · obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp m
      change p (L j t) ∈ N.carrier
      rw [at_ j ht]
      exact N.arc_mem j.1 ht
  · rintro (⟨v,h⟩ | m)
    · exact .inl ⟨⟨v,x,h.symm⟩,rfl⟩
    · obtain ⟨e,t,ht,h⟩ := mem_iUnion.mp m
      obtain ⟨K,Kt,hK⟩ := lift e ht x h.symm
      let j : Over p fun e => N.arc e 0 := ⟨e,K 0,(congrFun hK 0).trans (hg e h0)⟩
      have same := hp.eq_of_comp_eq (L j).continuous K.continuous ((hL j).trans hK.symm) 0 (L0 j)
      have q := M.arc_mem j ht
      rwa [show M.arc j t = x from (congrFun same t).trans Kt] at q

end Lifts

variable {I J X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}

/-- Boundaries allowed; neither space need be connected. -/
theorem theorem_7_19_boundary (hp : IsCoveringMap p) (n : ℕ)
    (hn : ∀ y, Nonempty (↥(p ⁻¹' {y}) ≃ Fin n)) [CompactSpace X] [T2Space X] [CompactSpace Y]
    [T2Space Y] (hX : definition_4_6 1 X)
    {C : Cells I X} {K : Set I} (hK : CellComplex C K) (rK : Realization C K = univ)
    (dK : ∀ i ∈ K, C.dim i ≤ 2)
    {D : Cells J Y} {L : Set J} (hL : CellComplex D L) (rL : Realization D L = univ)
    (dL : ∀ i ∈ L, D.dim i ≤ 2) :
    CellEuler C K hK = n * CellEuler D L hL := by
  have fK := layer_finite hK
  have fL := layer_finite hL
  letI (k : ℕ) : Fintype (Layer C K k) := Fintype.ofFinite _
  letI (k : ℕ) : Fintype (Layer D L k) := Fintype.ofFinite _
  obtain ⟨P,N,h⟩ := cells_pieces hK rK dK
  obtain ⟨P',N',h'⟩ := cells_pieces hL rL dL
  obtain ⟨Q,hQ⟩ := patches_lift hp P'
  obtain ⟨M,hM⟩ := net_lift hp N'
  have a := over_card hn N'.node
  have b := over_card hn fun e => N'.arc e 0
  have c := over_card hn fun i => P'.face i 0
  haveI := a.1
  haveI := b.1
  haveI := c.1
  letI := Fintype.ofFinite (Over p N'.node)
  letI := Fintype.ofFinite (Over p fun e => N'.arc e 0)
  letI := Fintype.ofFinite (Over p fun i => P'.face i 0)
  have r := count_same hX P N h Q M (hQ.trans ((congrArg _ h').trans hM.symm))
  rw [← Nat.card_eq_fintype_card (α := Over p N'.node),a.2,
    ← Nat.card_eq_fintype_card (α := Over p fun e => N'.arc e 0),b.2,
    ← Nat.card_eq_fintype_card (α := Over p fun i => P'.face i 0),c.2,
    layer_card hK,layer_card hK,layer_card hK,layer_card hL,layer_card hL,layer_card hL] at r
  have u : CellEuler C K hK = _ :=
    p103_l17 C.dim hK.1.toFinset fun i hi => dK i (hK.1.mem_toFinset.mp hi)
  have v : CellEuler D L hL = _ :=
    p103_l17 D.dim hL.1.toFinset fun i hi => dL i (hL.1.mem_toFinset.mp hi)
  rw [u,v]
  unfold euler
  push_cast at r ⊢
  linear_combination r
abbrev EulerOfFiniteCoverWithBoundary := @theorem_7_19_boundary

/-- Theorem 7.19, for surfaces in the sense of Definition 7.15 and any finite complexes on them. -/
theorem theorem_7_19 (h : definition_7_15 2 p) (n : ℕ)
    (hn : ∀ y, Nonempty (↥(p ⁻¹' {y}) ≃ Fin n)) [CompactSpace X] [CompactSpace Y]
    {C : Cells I X} {K : Set I} (hK : CellComplex C K) (rK : Realization C K = univ)
    (dK : ∀ i ∈ K, C.dim i ≤ 2)
    {D : Cells J Y} {L : Set J} (hL : CellComplex D L) (rL : Realization D L = univ)
    (dL : ∀ i ∈ L, D.dim i ≤ 2) :
    CellEuler C K hK = n * CellEuler D L hL := by
  haveI := h.1.1
  haveI := h.2.1.1
  exact theorem_7_19_boundary (p168_l16_charts h) n hn (fun x => .inl (h.1.2 x)) hK rK dK hL rL dL
abbrev EulerOfFiniteCover := @theorem_7_19

end
end Kinsey.TopologyOfSurfaces.Chapter07

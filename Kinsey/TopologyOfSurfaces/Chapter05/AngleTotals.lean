import Kinsey.TopologyOfSurfaces.Chapter05.AngleCells
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.TotallyDisconnected

/-! The Euler number of a compact surface that need not be connected, component by component. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Angles
open Set Topology Filter Module Chapter04
noncomputable section

variable {V E F X : Type*} [TopologicalSpace X]

/-- No finite net of arcs contains a piece of the plane. -/
lemma net_thin [Finite V] [Finite E] [T2Space X] (N : Net V E X) {ψ : ℂ → X}
    (hc : Continuous ψ) (hi : Function.Injective ψ) (h : range ψ ⊆ N.carrier) : False := by
  have big (S : Set ℂ) (hS : S.Finite) : IsConnected Sᶜ :=
    hS.countable.isConnected_compl_of_one_lt_rank (by
      rw [← finrank_eq_rank,Complex.finrank_real_complex]; norm_num)
  let S : Set ℂ := ψ ⁻¹' range N.node
  have hS : S.Finite := (finite_range _).preimage hi.injOn
  obtain ⟨b,hb⟩ := (big S hS).nonempty
  have inn (z : ℂ) (hz : z ∉ S) : ∃ e, ∃ t ∈ Ioo (0 : ℝ) 1, N.arc e t = ψ z := by
    rcases h (mem_range_self z) with k | k
    · exact (hz k).elim
    · obtain ⟨e,t,ht,q⟩ := mem_iUnion.mp k
      rcases Net.ends ht with rfl | rfl | ht
      · exact (hz ⟨_,(N.arc_zero e).symm.trans q⟩).elim
      · exact (hz ⟨_,(N.arc_one e).symm.trans q⟩).elim
      · exact ⟨e,t,ht,q⟩
  obtain ⟨e,-,-,-⟩ := inn b hb
  have closedArc (e : E) : IsCompact (N.arc e '' Icc 0 1) := isCompact_Icc.image_of_continuousOn (N.arc_cont e)
  -- The whole plane, off the nodes, lies on one arc.
  have one : ∃ e, ∀ z ∉ S, ∃ t ∈ Ioo (0 : ℝ) 1, N.arc e t = ψ z := by
    obtain ⟨e,t,ht,q⟩ := inn b hb
    refine ⟨e,fun z hz => ?_⟩
    by_contra hn
    let A : Set ℂ := ψ ⁻¹' (N.arc e '' Icc 0 1)
    let B : Set ℂ := ψ ⁻¹' ⋃ e' ∈ ({e}ᶜ : Set E), N.arc e' '' Icc 0 1
    have cA : IsClosed A := (closedArc e).isClosed.preimage hc
    have cB : IsClosed B := ((toFinite _).isClosed_biUnion fun _ _ => (closedArc _).isClosed).preimage hc
    have cover : Sᶜ ⊆ A ∪ B := by
      intro w hw
      obtain ⟨e',s,hs,k⟩ := inn w hw
      by_cases ee : e' = e
      · exact .inl ⟨s,Ioo_subset_Icc_self hs,ee ▸ k⟩
      · exact .inr (mem_iUnion₂.mpr ⟨e',ee,s,Ioo_subset_Icc_self hs,k⟩)
    obtain ⟨e',s,hs,k⟩ := inn z hz
    have ne : e' ≠ e := fun ee => hn ⟨s,hs,ee ▸ k⟩
    obtain ⟨w,hw,⟨s1,h1,k1⟩,m⟩ := isPreconnected_closed_iff.mp (big S hS).isPreconnected A B cA cB
      cover ⟨b,hb,⟨t,Ioo_subset_Icc_self ht,q⟩⟩
      ⟨z,hz,mem_iUnion₂.mpr ⟨e',ne,s,Ioo_subset_Icc_self hs,k⟩⟩
    obtain ⟨e2,ne2,s2,h2,k2⟩ := mem_iUnion₂.mp m
    have h1 : s1 ∈ Ioo (0 : ℝ) 1 := by
      rcases Net.ends h1 with rfl | rfl | h
      · exact (hw ⟨_,(N.arc_zero e).symm.trans k1⟩).elim
      · exact (hw ⟨_,(N.arc_one e).symm.trans k1⟩).elim
      · exact h
    have h2 : s2 ∈ Ioo (0 : ℝ) 1 := by
      rcases Net.ends h2 with rfl | rfl | h
      · exact (hw ⟨_,(N.arc_zero e2).symm.trans k2⟩).elim
      · exact (hw ⟨_,(N.arc_one e2).symm.trans k2⟩).elim
      · exact h
    exact ne2 (N.arc_inj _ _ _ _ h2 h1 (k2.trans k1.symm)).1
  obtain ⟨e,he⟩ := one
  choose! g hg eg using he
  have ig : InjOn g Sᶜ := fun z hz w hw q => hi (by rw [← eg z hz,← eg w hw,q])
  -- The parameter is continuous, being the inverse of a continuous map on a compact arc.
  have cg : ContinuousOn g Sᶜ := by
    refine continuousOn_iff_isClosed.mpr fun C hC => ?_
    refine ⟨ψ ⁻¹' (N.arc e '' (C ∩ Icc 0 1)),
      ((isCompact_Icc.inter_left hC).image_of_continuousOn
        ((N.arc_cont e).mono inter_subset_right)).isClosed.preimage hc,?_⟩
    ext z; constructor
    · rintro ⟨m,hz⟩
      exact ⟨⟨g z,⟨m,Ioo_subset_Icc_self (hg z hz)⟩,eg z hz⟩,hz⟩
    · rintro ⟨⟨t,⟨m,ht⟩,q⟩,hz⟩
      refine ⟨?_,hz⟩
      have ht : t ∈ Ioo (0 : ℝ) 1 := by
        rcases Net.ends ht with rfl | rfl | h
        · exact (hz ⟨_,(N.arc_zero e).symm.trans q⟩).elim
        · exact (hz ⟨_,(N.arc_one e).symm.trans q⟩).elim
        · exact h
      change g z ∈ C
      rw [← (N.arc_inj _ _ _ _ ht (hg z hz) (q.trans (eg z hz).symm)).2]
      exact m
  -- Three points have a middle one; taking it away separates the line but not the plane.
  obtain ⟨c,hc'⟩ := (big (S ∪ {b}) (hS.union (finite_singleton b))).nonempty
  have hcS : c ∈ Sᶜ := fun m => hc' (.inl m)
  have bc : b ≠ c := fun m => hc' (.inr m.symm)
  have key : ∀ b ∈ Sᶜ, ∀ c ∈ Sᶜ, g b < g c → False := by
    intro b hb c hc lt
    obtain ⟨m,hm⟩ := exists_between lt
    have im := ((big S hS).isPreconnected.image g cg).Icc_subset (mem_image_of_mem g hb)
      (mem_image_of_mem g hc) ⟨hm.1.le,hm.2.le⟩
    obtain ⟨d,hd,rfl⟩ := im
    have sub : (S ∪ {d})ᶜ ⊆ Sᶜ := compl_subset_compl.mpr subset_union_left
    have mem {x} (hx : x ∈ Sᶜ) (n : g x ≠ g d) : x ∈ (S ∪ {d})ᶜ := by
      rintro (k | k)
      · exact hx k
      · exact n (congrArg g k)
    obtain ⟨x,hx,q⟩ := ((big (S ∪ {d}) (hS.union (finite_singleton d))).isPreconnected.image g
      (cg.mono sub)).Icc_subset (mem_image_of_mem g (mem hb hm.1.ne))
      (mem_image_of_mem g (mem hc hm.2.ne')) ⟨hm.1.le,hm.2.le⟩
    exact hx (.inr (ig (sub hx) hd q))
  rcases lt_trichotomy (g b) (g c) with h | h | h
  · exact key b hb c hcS h
  · exact bc (ig hb hcS h)
  · exact key c hcS b hb h

section Components

lemma boundary_clopen {Z : Set X} (hZ : IsClopen Z) (h : definition_4_6 1 X) :
    definition_4_6 1 Z := by
  have lift {T : Type} [TopologicalSpace T] [PreconnectedSpace T] {U : Set X} (oU : IsOpen U)
      (e : U ≃ₜ T) {z : Z} (hz : z.val ∈ U) : ∃ O : Set Z, IsOpen O ∧ z ∈ O ∧ Nonempty (O ≃ₜ T) := by
    have : PreconnectedSpace U := e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
    have sub : U ⊆ Z := (isPreconnected_iff_preconnectedSpace.mpr this).subset_isClopen hZ
      ⟨z.val,hz,z.2⟩
    refine ⟨Subtype.val ⁻¹' U,oU.preimage continuous_subtype_val,hz,
      ⟨((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr ?_)).trans e⟩⟩
    rw [Subtype.image_preimage_coe,inter_eq_right.mpr sub]
  intro z
  rcases h z.val with ⟨U,oU,hU,⟨e⟩⟩ | ⟨r,hr,U,oU,hU,⟨e⟩⟩
  · haveI : PreconnectedSpace (Disc (1+1)) :=
      Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
    exact .inl (lift oU e hU)
  · haveI : PreconnectedSpace (half 1 r) := by
      refine Subtype.preconnectedSpace (Convex.isPreconnected ?_)
      have : half 1 r = Metric.ball (0 : Chapter02.Point 2) r ∩
          {p | 0 ≤ EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 1) p} := by
        refine Set.ext fun p => ?_
        rw [mem_inter_iff,mem_ball_zero_iff]; rfl
      rw [this]
      exact (convex_ball _ _).inter (convex_halfSpace_ge (LinearMap.isLinear
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 1)).toLinearMap) 0)
    exact .inr ⟨r,hr,lift oU e hU⟩

lemma component_open (h : definition_4_6 1 X) (x : X) : IsOpen (connectedComponent x) := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  obtain ⟨U,O,oU,yU,sub,co,-⟩ := flat_core h y
  have c : IsPreconnected (U ∪ O) := co.subset_closure subset_union_right
    (union_subset sub subset_closure)
  rw [connectedComponent_eq hy]
  exact mem_of_superset (oU.mem_nhds yU) fun z hz => c.subset_connectedComponent (.inl yU) (.inl hz)

abbrev part (K : ConnectedComponents X) : Set X := ConnectedComponents.mk ⁻¹' {K}

lemma part_eq (x : X) : part (ConnectedComponents.mk x) = connectedComponent x :=
  connectedComponents_preimage_singleton

lemma part_clopen (h : definition_4_6 1 X) (K : ConnectedComponents X) : IsClopen (part K) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe K
  rw [part_eq]
  exact ⟨isClosed_connectedComponent,component_open h x⟩

lemma part_connected (K : ConnectedComponents X) : PreconnectedSpace (part K) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe K
  rw [part_eq]
  exact Subtype.preconnectedSpace isPreconnected_connectedComponent

lemma parts_finite [CompactSpace X] (h : definition_4_6 1 X) : Finite (ConnectedComponents X) := by
  haveI : DiscreteTopology (ConnectedComponents X) := discreteTopology_iff_isOpen_singleton.mpr
    fun K => ConnectedComponents.isQuotientMap_coe.isOpen_preimage.mp (part_clopen h K).2
  exact finite_of_compact_of_discrete

/-- The patches whose center lies in a clopen part. -/
def Patches.cut (P : Patches F X) {Z : Set X} (hZ : IsClopen Z) :
    {Q : Patches {i // P.face i 0 ∈ Z} Z // ∀ i z, (Q.face i z).val = P.face i.val z} := by
  have sub (i : {i // P.face i 0 ∈ Z}) (z : ℂ) : P.face i.val z ∈ Z :=
    (isPreconnected_range (P.emb i.val).continuous).subset_isClopen hZ ⟨_,mem_range_self 0,i.2⟩
      (mem_range_self z)
  refine ⟨⟨fun i z => ⟨P.face i.val z,sub i z⟩,fun i => ?_,fun i j z w e =>
    Subtype.ext (P.apart _ _ z w (congrArg Subtype.val e))⟩,fun _ _ => rfl⟩
  exact hZ.2.isOpenEmbedding_subtypeVal.of_comp (f := fun z => (⟨P.face i.val z,sub i z⟩ : Z))
    (P.emb i.val)

def Net.cut (N : Net V E X) {Z : Set X} (hZ : IsClopen Z) :
    {Q : Net {v // N.node v ∈ Z} {e // N.node (N.start e) ∈ Z} Z //
      (∀ v, (Q.node v).val = N.node v.val) ∧
      ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, (Q.arc e t).val = N.arc e.val t} := by
  have sub (e : {e // N.node (N.start e) ∈ Z}) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      N.arc e.val t ∈ Z :=
    (isPreconnected_Icc.image _ (N.arc_cont e.val)).subset_isClopen hZ
      ⟨_,⟨0,left_mem_Icc.mpr zero_le_one,rfl⟩,N.arc_zero e.val ▸ e.2⟩ ⟨t,ht,rfl⟩
  let a (e : {e // N.node (N.start e) ∈ Z}) (t : ℝ) : Z :=
    ⟨N.arc e.val (projIcc 0 1 zero_le_one t),sub e (projIcc 0 1 zero_le_one t).2⟩
  have ha (e) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (a e t).val = N.arc e.val t := by
    change N.arc e.val (projIcc 0 1 zero_le_one t) = _
    rw [projIcc_of_mem _ ht]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨⟨fun v => ⟨N.node v.val,v.2⟩,a,fun e => ⟨N.start e.val,e.2⟩,
    fun e => ⟨N.stop e.val,N.arc_one e.val ▸ sub e h1⟩,
    fun v w e => Subtype.ext (N.node_inj (congrArg Subtype.val e)),fun e => ?_,
    fun e => Subtype.ext ((ha e 0 h0).trans (N.arc_zero _)),
    fun e => Subtype.ext ((ha e 1 h1).trans (N.arc_one _)),fun e e' s t hs ht q => ?_,
    fun e v s hs q => ?_⟩,fun _ => rfl,ha⟩
  · refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact (continuousOn_iff_continuous_restrict.mp (N.arc_cont e.val)).comp continuous_projIcc
  · have q := congrArg Subtype.val q
    rw [ha e s (Ioo_subset_Icc_self hs),ha e' t (Ioo_subset_Icc_self ht)] at q
    have r := N.arc_inj _ _ _ _ hs ht q
    exact ⟨Subtype.ext r.1,r.2⟩
  · have q := congrArg Subtype.val q
    rw [ha e s (Ioo_subset_Icc_self hs)] at q
    exact N.arc_node _ _ _ hs q

lemma cut_frame (P : Patches F X) (N : Net V E X) (h : P.frame = N.carrier) {Z : Set X}
    (hZ : IsClopen Z) : (P.cut hZ).val.frame = (N.cut hZ).val.carrier := by
  obtain ⟨Q,hQ⟩ := P.cut hZ
  obtain ⟨M,hM,aM⟩ := N.cut hZ
  change Q.frame = M.carrier
  have l (x : Z) : x ∈ Q.frame ↔ x.val ∈ P.frame := by
    refine not_congr ?_
    rw [mem_iUnion,mem_iUnion]
    constructor
    · rintro ⟨i,z,rfl⟩; exact ⟨i.val,z,(hQ i z).symm⟩
    · rintro ⟨i,z,e⟩
      have m : P.face i 0 ∈ Z :=
        (isPreconnected_range (P.emb i).continuous).subset_isClopen hZ
          ⟨_,mem_range_self z,e ▸ x.2⟩ (mem_range_self 0)
      exact ⟨⟨i,m⟩,z,Subtype.ext ((hQ _ z).trans e)⟩
  have r (x : Z) : x ∈ M.carrier ↔ x.val ∈ N.carrier := by
    constructor
    · rintro (⟨v,rfl⟩ | m)
      · rw [hM]; exact N.node_mem _
      · obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp m
        rw [aM e t ht]; exact N.arc_mem _ ht
    · rintro (⟨v,e⟩ | m)
      · exact .inl ⟨⟨v,e ▸ x.2⟩,Subtype.ext ((hM _).trans e)⟩
      · obtain ⟨e,t,ht,q⟩ := mem_iUnion.mp m
        have m : N.node (N.start e) ∈ Z := N.arc_zero e ▸
          (isPreconnected_Icc.image _ (N.arc_cont e)).subset_isClopen hZ
            ⟨_,⟨t,ht,rfl⟩,q ▸ x.2⟩ ⟨0,left_mem_Icc.mpr zero_le_one,rfl⟩
        exact M.arc_mem ⟨e,m⟩ ht |> fun k => by
          rwa [show M.arc ⟨e,m⟩ t = x from Subtype.ext ((aM _ t ht).trans q)] at k
  ext x
  rw [l,r,h]

/-- On a nonempty connected surface some face exists, so the counts give the rank. -/
lemma connected_rank [CompactSpace X] [T2Space X] [PreconnectedSpace X] [Nonempty X]
    [Fintype V] [Fintype E] [Fintype F] (P : Patches F X) (N : Net V E X)
    (h : P.frame = N.carrier) (hX : definition_4_6 1 X) :
    ∃ p : X, Flat p ∧ Module.Finite ℤ (Winding ({p}ᶜ : Set X)) ∧
      (Fintype.card V : ℤ)-Fintype.card E+Fintype.card F =
        2-finrank ℤ (Winding ({p}ᶜ : Set X)) := by
  have : Nonempty F := by
    by_contra hn
    obtain ⟨U,O,oU,xU,sub,-,fl⟩ := flat_core hX (Classical.arbitrary X)
    obtain ⟨y,-,yO⟩ := mem_closure_iff.mp (sub xU) U oU xU
    obtain ⟨ψ,hψ,-⟩ := fl y yO
    refine net_thin N hψ.continuous hψ.injective fun z _ => h ▸ ?_
    intro m
    obtain ⟨i,-⟩ := mem_iUnion.mp m
    exact hn ⟨i⟩
  exact count_rank P N h hX

lemma split_card {A : Type*} [Fintype A] [Fintype (ConnectedComponents X)]
    (f : A → X) [∀ K, Fintype {a // f a ∈ part K}] : (Fintype.card A : ℤ) =
      ∑ K : ConnectedComponents X, (Fintype.card {a // f a ∈ part K} : ℤ) := by
  rw [← Nat.cast_sum,← Fintype.card_sigma]
  exact congrArg _ (Fintype.card_congr
    (Equiv.sigmaFiberEquiv fun a => ConnectedComponents.mk (f a)).symm)

variable {V' E' F' : Type*}

theorem count_same [CompactSpace X] [T2Space X] [Fintype V] [Fintype E] [Fintype F]
    [Fintype V'] [Fintype E'] [Fintype F'] (hX : definition_4_6 1 X)
    (P : Patches F X) (N : Net V E X) (h : P.frame = N.carrier)
    (P' : Patches F' X) (N' : Net V' E' X) (h' : P'.frame = N'.carrier) :
    (Fintype.card V : ℤ)-Fintype.card E+Fintype.card F =
      (Fintype.card V' : ℤ)-Fintype.card E'+Fintype.card F' := by
  classical
  haveI := parts_finite hX
  letI : Fintype (ConnectedComponents X) := Fintype.ofFinite _
  rw [split_card N.node,split_card fun e => N.node (N.start e),split_card fun i => P.face i 0,
    split_card N'.node,split_card fun e => N'.node (N'.start e),split_card fun i => P'.face i 0,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hZ := part_clopen hX K
  haveI := part_connected K
  haveI : CompactSpace (part K) := isCompact_iff_compactSpace.mp hZ.1.isCompact
  haveI : Nonempty (part K) := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe K
    exact ⟨⟨x,rfl⟩⟩
  have hY := boundary_clopen hZ hX
  obtain ⟨p,fp,finp,rp⟩ := connected_rank _ _ (cut_frame P N h hZ) hY
  obtain ⟨q,fq,-,rq⟩ := connected_rank _ _ (cut_frame P' N' h' hZ) hY
  rw [rp,rq,(rank_anywhere fp fq (bond_all hY fp fq)).2 finp]

end Components

end
end Kinsey.TopologyOfSurfaces.Chapter05.Angles

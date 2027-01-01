import Kinsey.TopologyOfSurfaces.Chapter04.Wedges
import Kinsey.TopologyOfSurfaces.Chapter04.RimCones
import Kinsey.TopologyOfSurfaces.Chapter04.VertexDiscs

/-!
The edge and vertex conditions of Definition 4.16 give a surface with boundary in the sense of
Definition 4.6. Its boundary points are the points on the exposed edges.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Function Topology
noncomputable section

variable {I V : Type*} [DecidableEq V] {L : I → Finset V}
  (three : ∀ i, (L i).card = 3) (unique : Injective L)
  (edges : ∀ e : Finset V, e.card = 2 → (edgeStar L e).Nonempty →
    BoundaryEdge L e ∨ ∃ i j, i ≠ j ∧ edgeStar L e = {i,j})
  (stars : ∀ v, (incident L v).Nonempty → cyclicStar L v ∨ openStar L v)

omit [DecidableEq V] in
private lemma once {e : Finset V} {i j : I} (h : BoundaryEdge L e) (hi : e ⊆ L i) (hj : e ⊆ L j) : i = j := by
  obtain ⟨_,k,hk⟩ := h
  have a : i ∈ edgeStar L e := hi
  have b : j ∈ edgeStar L e := hj
  rw [hk] at a b
  exact a.trans b.symm

include three edges in
/-- The triangles of an open star, in order. -/
theorem wedge_of_star {v : V} (h : openStar L v) : ∃ K x, Wedge L v K x := by
  obtain rfl : ‹DecidableEq V› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have two := open_two three edges h
  obtain ⟨l,i,j,a,b,nodup,all,chain,first,last,ra,rb,ab⟩ := h
  set K := l.length with hK
  have l0 : l ≠ [] := by rintro rfl; simp at first
  have K0 : 0 < K := List.length_pos_iff.mpr l0
  let c : ℕ → I := fun t => l.getD t i
  have cl (t) (ht : t < K) : c t = l[t] := by
    simp only [c,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht,Option.getD_some]
  have at_v (t) (ht : t < K) : v ∈ L (c t) := by rw [cl t ht]; exact (all _).mp (List.getElem_mem ht)
  have far {s t : ℕ} (hs : s < K) (ht : t < K) (q : c s = c t) : s = t := by
    rw [cl s hs,cl t ht] at q; exact nodup.getElem_inj_iff.mp q
  have c0 : c 0 = i := by
    rw [cl 0 K0]
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem K0] at first
    exact Option.some.inj first
  have cK : c (K-1) = j := by
    rw [cl _ (by omega)]
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at last
    exact Option.some.inj last
  have key (t) : ∃ p : Pair V, v ∈ p.val ∧ (t < K → p.val ⊆ L (c t)) ∧
      (∀ s, s+1 = t → s < K → p.val ⊆ L (c s)) ∧ (t = 0 → p.val = a) ∧ (t = K → p.val = b) := by
    rcases t with _ | t
    · exact ⟨⟨a,ra.1.1⟩,ra.2.1,fun _ => ra.2.2.trans (congrArg L c0).ge,fun s q => by omega,fun _ => rfl,fun q => by omega⟩
    by_cases ht : t+1 < K
    · have step := List.isChain_iff_getElem.mp chain t ht
      refine ⟨⟨L (c t) ∩ L (c (t+1)),by rw [cl t (by omega),cl _ ht]; exact step⟩,
        Finset.mem_inter.mpr ⟨at_v t (by omega),at_v _ ht⟩,fun _ => Finset.inter_subset_right,
        fun s q _ => ?_,fun q => by omega,fun q => by omega⟩
      obtain rfl : s = t := by omega
      exact Finset.inter_subset_left
    · refine ⟨⟨b,rb.1.1⟩,rb.2.1,fun q => absurd q ht,fun s q hs => ?_,fun q => by omega,fun _ => rfl⟩
      rw [show s = K-1 by omega,cK]; exact rb.2.2
  choose p vp now before start stop using key
  have sheet (t) (ht : t ≤ K) (s) (hs : s < K) (q : (p t).val ⊆ L (c s)) : s = t ∨ s+1 = t := by
    by_contra! no
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · have : BoundaryEdge L (p 0).val := start 0 rfl ▸ ra.1
      exact no.1 (far hs K0 (once this q (now 0 K0)))
    rcases ht.lt_or_eq with lt | rfl
    · refine two_only edges q (now t lt) (before t (t-1) (by omega) (by omega)) ?_ ?_ ?_ <;>
        intro w <;> have := far (by omega) (by omega) w <;> omega
    · have : BoundaryEdge L (p K).val := stop K rfl ▸ rb.1
      have := far hs (by omega) (once this q (before K (K-1) (by omega) (by omega)))
      omega
  have inj (s) (hs : s ≤ K) (t) (ht : t ≤ K) (q : p s = p t) : s = t := by
    wlog st : s < t generalizing s t
    · rcases (not_lt.mp st).lt_or_eq with w | w
      · exact (this t ht s hs q.symm w).symm
      · exact w.symm
    exfalso
    have h1 := sheet t ht s (by omega) (q ▸ now s (by omega))
    have h1 : s+1 = t := h1.resolve_left st.ne
    rcases Nat.eq_zero_or_pos s with rfl | s0
    · by_cases w : t < K
      · have := sheet 0 hs t w (q ▸ now t w); omega
      · exact ab ((start 0 rfl).symm.trans ((congrArg Subtype.val q).trans (stop t (by omega))))
    · have := sheet t ht (s-1) (by omega) (q ▸ before s (s-1) (by omega) (by omega)); omega
  choose x away ep using fun t => pair_at (vp t)
  have tri (t) (ht : t < K) : L (c t) = {v,x t,x (t+1)} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · have h1 := now t ht
      have h2 := before (t+1) t rfl ht
      rw [ep] at h1 h2
      intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact at_v t ht
      · exact h1 (by simp)
      · exact h2 (by simp)
    · have : x t ≠ x (t+1) := fun q => by
        have := inj t ht.le (t+1) ht (Subtype.ext (by rw [ep,ep,q])); omega
      rw [three,Finset.card_insert_of_notMem (by simp [(away t).symm,(away (t+1)).symm]),Finset.card_pair this]
  refine ⟨K,x,K0,fun s hs t ht q => inj s hs t ht (Subtype.ext (by rw [ep,ep,q])),fun t _ => away t,
    fun t ht => ⟨c t,tri t ht⟩,fun k hk => ?_,fun e ve => ?_⟩
  · obtain ⟨t,ht,rfl⟩ := List.mem_iff_getElem.mp ((all k).mpr hk)
    exact ⟨t,ht,cl t ht ▸ tri t ht⟩
  · have e0 : a = {v,x 0} := (start 0 rfl).symm.trans (ep 0)
    have eK : b = {v,x K} := (stop K rfl).symm.trans (ep K)
    rw [← e0,← eK]
    constructor
    · intro he
      obtain ⟨a',b',-,-,-,-,-,only⟩ := two
      have h1 := only ⟨a,ra.1.1⟩ ra.1 ra.2.1
      have h2 := only ⟨b,rb.1.1⟩ rb.1 rb.2.1
      have h3 := only ⟨e,he.1⟩ he ve
      have h4 : (⟨a,ra.1.1⟩ : Pair V) ≠ ⟨b,rb.1.1⟩ := fun q => ab (congrArg Subtype.val q)
      have : (⟨e,he.1⟩ : Pair V) = ⟨a,ra.1.1⟩ ∨ (⟨e,he.1⟩ : Pair V) = ⟨b,rb.1.1⟩ := by grind
      exact this.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      · exact ra.1
      · exact rb.1

include three unique edges stars in
/-- Around a vertex without exposed edges the triangles form a closed fan. -/
theorem inner_fan [Finite V] {v : V} (used : (incident L v).Nonempty)
    (no : ∀ e, BoundaryEdge L e → v ∉ e) : ∃ k u, Words.Fan L v k u := by
  obtain rfl : ‹DecidableEq V› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have closed := coned_closed three unique edges stars
  obtain ⟨i,hi⟩ := used
  obtain ⟨k,u,f⟩ := fan_of_star closed (v := .inl v) ⟨.inl i,old_old.mpr hi⟩
  have old {j} {s : ℕ} (h : coned L j = {.inl v,u s,u (s+1)}) : ∃ i, j = .inl i := by
    rcases j with i | e
    · exact ⟨i,rfl⟩
    · have : .inl v ∈ coned L (.inr e) := by rw [h]; simp
      exact absurd (old_new.mp this) (no _ e.property)
  have k3 := f.three
  have low (s) (hs : s < k) : ∃ w, u s = .inl w := by
    obtain ⟨j,hj⟩ := f.here s hs
    obtain ⟨i,rfl⟩ := old hj
    have : u s ∈ coned L (.inl i) := by rw [hj]; simp
    rcases q : u s with w | c
    · exact ⟨w,rfl⟩
    · rw [q] at this; exact absurd this new_old
  have all (s) (hs : s ≤ k) : ∃ w, u s = .inl w := by
    rcases hs.lt_or_eq with h | rfl
    · exact low s h
    · rw [f.close]; exact low 0 (by omega)
  have : Nonempty V := ⟨v⟩
  choose! w hw using all
  have tri {i} {s} (hs : s < k) (h : coned L (.inl i) = {.inl v,u s,u (s+1)}) : L i = {v,w s,w (s+1)} := by
    ext y
    rw [← old_old,h,hw s hs.le,hw (s+1) hs]
    simp
  refine ⟨k,w,k3,fun s hs t ht q => f.inj s hs t ht (by rw [hw s hs.le,hw t ht.le,q]),?_,
    fun s hs q => f.away s hs (by rw [hw s hs.le,q]),fun s hs => ?_,fun j hj => ?_⟩
  · have := f.close
    rw [hw k le_rfl,hw 0 (by omega)] at this
    exact Sum.inl.inj this
  · obtain ⟨j,hj⟩ := f.here s hs
    obtain ⟨i,rfl⟩ := old hj
    exact ⟨i,tri hs hj⟩
  · obtain ⟨s,hs,h⟩ := f.all (.inl j) (old_old.mpr hj)
    exact ⟨s,hs,tri hs h⟩

variable {X : Type} [TopologicalSpace X]

/-- A closed fan around `v` gives full charts near `v`. -/
lemma fan_round (T : Triangulation I V X) {v : V} {k : ℕ} {u : ℕ → V} (fan : Words.Fan T.labels v k u)
    {y : X} (hy : 0 < coordinate T y v) : RoundAt 2 y := by
  obtain ⟨F,emb,mid,full⟩ := fan_disc T fan
  let j : {w : ℂ | ‖w‖ < 1} → X := fun w => F ⟨w.val,mem_closedBall_zero_iff.mpr (le_of_lt w.property)⟩
  have ie : IsEmbedding j := emb.comp
    (IsEmbedding.codRestrict (e := (Subtype.val : {w : ℂ | ‖w‖ < 1} → ℂ)) IsEmbedding.subtypeVal _
      fun w => mem_closedBall_zero_iff.mpr (le_of_lt w.property))
  have core : range j = {x | 0 < coordinate T x v} := by
    apply Subset.antisymm
    · rintro _ ⟨w,rfl⟩
      change 0 < coordinate T (F _) v
      rw [mid]; exact sub_pos.mpr w.property
    · intro x hx
      obtain ⟨i,hi,hx'⟩ := in_tile T hx
      have : x ∈ range F := by rw [full]; exact mem_iUnion₂.mpr ⟨i,hi,hx'⟩
      obtain ⟨z,rfl⟩ := this
      change 0 < coordinate T (F z) v at hx
      rw [mid] at hx
      exact ⟨⟨z.val,sub_pos.mp hx⟩,rfl⟩
  have ro : IsOpen (range j) := by
    rw [core]; exact isOpen_lt continuous_const (coordinate_cont T v)
  have hy' : y ∈ range j := by rw [core]; exact hy
  obtain ⟨z,rfl⟩ := hy'
  exact round_push ⟨ie,ro⟩ (round_plane (isOpen_lt continuous_norm continuous_const) z)

/-- A point of a triangulated surface with boundary is a boundary point if it lies on an exposed edge,
and has a full chart otherwise. -/
theorem rim_chart [Finite V] (T : Triangulation I V X)
    (edges : ∀ e : Finset V, e.card = 2 → (edgeStar T.labels e).Nonempty →
      BoundaryEdge T.labels e ∨ ∃ i j, i ≠ j ∧ edgeStar T.labels e = {i,j})
    (stars : ∀ v, (incident T.labels v).Nonempty → cyclicStar T.labels v ∨ openStar T.labels v) (y : X) :
    OnRim T y ∧ BoundaryPoint 1 y ∨ ¬ OnRim T y ∧ RoundAt 2 y := by
  obtain ⟨i,hy⟩ := mem_iUnion.mp (T.cover ▸ mem_univ y : y ∈ ⋃ i, range (T.chart i))
  obtain ⟨v,hv,pos⟩ : ∃ v ∈ T.labels i, 0 < coordinate T y v := by
    by_contra! none
    have := Finset.sum_nonpos none
    rw [coordinate_total T hy] at this
    linarith
  by_cases h : ∃ e, BoundaryEdge T.labels e ∧ v ∈ e
  · obtain ⟨e,he,ve⟩ := h
    obtain ⟨K,x,w⟩ := wedge_of_star T.three edges
      (rim_open T.three edges (stars v ⟨i,hv⟩) (e := ⟨e,he.1⟩) he ve)
    obtain ⟨g,emb,core,flat⟩ := w.disc T
    have opened : IsOpen (g '' {z | ‖z.val‖ < 1}) := by
      rw [core]; exact isOpen_lt continuous_const (coordinate_cont T v)
    have : y ∈ g '' {z | ‖z.val‖ < 1} := by rw [core]; exact pos
    obtain ⟨z,hz,rfl⟩ := this
    by_cases q : z.val.im = 0
    · exact .inl ⟨(flat z hz).mp q,flat_boundary emb opened z hz q⟩
    · exact .inr ⟨fun o => q ((flat z hz).mpr o),
        high_round emb opened z hz (lt_of_le_of_ne z.property.2 (Ne.symm q))⟩
  · push Not at h
    obtain ⟨k,u,fan⟩ := inner_fan T.three T.unique edges stars ⟨i,hv⟩ h
    refine .inr ⟨?_,fan_round T fan pos⟩
    rintro ⟨e,he,off⟩
    exact pos.ne' (off v (h e he))

/-- The conditions of Definition 4.16 give a surface with boundary. -/
theorem bordered_surface [Finite V] (T : Triangulation I V X) (h : definition_4_16 T) :
    T2Space X ∧ definition_4_6 1 X := by
  refine ⟨hausdorff T,fun y => ?_⟩
  rcases rim_chart T h.1 h.2.1 y with ⟨_,r,hr,U,hU,hy,e,_⟩ | ⟨_,round⟩
  · exact .inr ⟨r,hr,U,hU,hy,⟨e⟩⟩
  · exact .inl round

end
end Kinsey.TopologyOfSurfaces.Chapter04

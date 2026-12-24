import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Separation
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Pompeiu

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Chapter00.JordanGreen Chapter04 Set Filter Metric Complex MeasureTheory
open scoped Topology Real

namespace BoundaryLoops

variable {γ δ : ℝ → ℂ} {a b c d : ℝ} {S : Set ℂ}

-- The allowed reparametrizations preserve finiteness of the subdivision
-- and nonvanishing of the velocity on each piece.
abbrev start (P : RegularPath) := P.γ P.a
abbrev stop (P : RegularPath) := P.γ P.b
abbrev embedded (P : RegularPath) := InjOn P.γ (Icc P.a P.b)
abbrev middle (P : RegularPath) := P.γ '' Ioo P.a P.b

lemma restrictPieces (path : Pieces γ a b) (ac : a ≤ c) (cd : c < d) (db : d ≤ b) :
    Pieces γ c d := by
  induction path generalizing c d with
  | arc _ v cont speed diff =>
    exact .arc cd v (cont.mono (Icc_subset_Icc ac db))
      (fun t ht => speed t (Icc_subset_Icc ac db ht))
      (fun t ht => diff t (Ioo_subset_Ioo ac db ht))
  | @cut a e b ae eb _ _ left right =>
    rcases le_or_gt d e with h|h
    · exact left ac cd h
    rcases le_or_gt e c with k|k
    · exact right k cd db
    exact .cut k h (left ac k le_rfl) (right le_rfl h db)

lemma congrPieces (path : Pieces γ a b) (same : EqOn δ γ (Icc a b)) : Pieces δ a b := by
  induction path with
  | arc ab v cont speed diff =>
    exact .arc ab v cont speed (fun t ht =>
      (diff t ht).congr_of_eventuallyEq (same.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2)))
  | cut ac cb _ _ left right =>
    exact .cut ac cb (left (same.mono (Icc_subset_Icc_right cb.le)))
      (right (same.mono (Icc_subset_Icc_left ac.le)))

lemma flipPieces (path : Pieces γ a b) : Pieces (fun t => γ (-t)) (-b) (-a) := by
  induction path with
  | @arc a b ab v cont speed diff =>
    have maps : MapsTo (fun t => -t) (Icc (-b) (-a)) (Icc a b) :=
      fun t ht => ⟨by dsimp; linarith [ht.2],by dsimp; linarith [ht.1]⟩
    refine .arc (neg_lt_neg ab) (fun t => -(v (-t)))
      (cont.comp continuousOn_id.neg maps).neg
      (fun t ht => neg_ne_zero.mpr (speed _ (maps ht))) ?_
    intro t ht
    have inner : -t ∈ Ioo a b := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    simpa [Function.comp_def] using (diff _ inner).scomp t (hasDerivAt_id t).neg
  | cut ac cb _ _ l r =>
    exact .cut (neg_lt_neg cb) (neg_lt_neg ac) r l

lemma shiftPieces (path : Pieces γ a b) (k : ℝ) :
    Pieces (fun t => γ (t-k)) (a+k) (b+k) := by
  induction path with
  | @arc a b ab v cont speed diff =>
    have maps : MapsTo (fun t => t-k) (Icc (a+k) (b+k)) (Icc a b) :=
      fun t ht => ⟨by dsimp; linarith [ht.1],by dsimp; linarith [ht.2]⟩
    refine .arc (by linarith) (fun t => v (t-k))
      (cont.comp (continuousOn_id.sub continuousOn_const) maps)
      (fun t ht => speed _ (maps ht)) ?_
    intro t ht
    have inner : t-k ∈ Ioo a b := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simpa [Function.comp_def] using (diff _ inner).scomp t ((hasDerivAt_id t).sub_const k)
  | cut ac cb _ _ l r => exact .cut (by linarith) (by linarith) l r

def part (P : RegularPath) {a b : ℝ} (left : P.a ≤ a) (ab : a < b) (right : b ≤ P.b) :
    RegularPath :=
  ⟨a,b,ab,P.γ,P.cont.mono (Icc_subset_Icc left right),restrictPieces P.pieces left ab right⟩

def reverse (P : RegularPath) : RegularPath :=
  ⟨-P.b,-P.a,neg_lt_neg P.ab,fun t => P.γ (-t),
    P.cont.comp continuousOn_id.neg
      (fun _ h => ⟨by linarith [h.2],by linarith [h.1]⟩),flipPieces P.pieces⟩

lemma reverseFacts (P : RegularPath) (inj : embedded P) :
    embedded (reverse P) ∧ start (reverse P) = stop P ∧ stop (reverse P) = start P ∧
      Trace (reverse P) = Trace P := by
  have maps : MapsTo (fun t => -t) (Icc (-P.b) (-P.a)) (Icc P.a P.b) :=
    fun _ h => ⟨by dsimp; linarith [h.2],by dsimp; linarith [h.1]⟩
  refine ⟨fun t ht s hs h => neg_injective (inj (maps ht) (maps hs) h),
    by simp [start,stop,reverse],by simp [start,stop,reverse],?_⟩
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨-t,maps ht,rfl⟩
  rintro ⟨t,ht,rfl⟩
  exact ⟨-t,⟨neg_le_neg ht.2,neg_le_neg ht.1⟩,by simp [reverse]⟩

lemma join (P Q : RegularPath) (ip : embedded P) (iq : embedded Q)
    (ends : stop P = start Q)
    (apart : ∀ z ∈ Trace P, z ∈ Q.γ '' Ioc Q.a Q.b → z = start P ∧ z = stop Q) :
    ∃ R : RegularPath, Trace R = Trace P ∪ Trace Q ∧ start R = start P ∧
      stop R = stop Q ∧ SimplePath R ∧ (start P ≠ stop Q → embedded R) := by
  let k := P.b-Q.a
  let d := Q.b+k
  have first : Q.a+k = P.b := by unfold k; ring
  have next : P.b < d := by unfold d k; linarith [Q.ab]
  let γ := fun t => if t ≤ P.b then P.γ t else Q.γ (t-k)
  have l : EqOn γ P.γ (Icc P.a P.b) := fun t ht => if_pos ht.2
  have r : EqOn γ (fun t => Q.γ (t-k)) (Icc P.b d) := by
    intro t ht
    rcases ht.1.eq_or_lt with e|e
    · subst t
      simp only [γ,le_refl,if_true,show P.b-k=Q.a by unfold k;ring]
      exact ends
    exact if_neg e.not_ge
  have shift : MapsTo (fun t => t-k) (Icc P.b d) (Icc Q.a Q.b) :=
    fun t ht => ⟨by dsimp;linarith [ht.1],by dsimp;unfold d at ht;linarith [ht.2]⟩
  have cont : ContinuousOn γ (Icc P.a d) := by
    rw [← Icc_union_Icc_eq_Icc P.ab.le next.le]
    exact (P.cont.congr l).union_of_isClosed
      ((Q.cont.comp (continuousOn_id.sub continuousOn_const) shift).congr r)
      isClosed_Icc isClosed_Icc
  have second : Pieces (fun t => Q.γ (t-k)) P.b d := by
    have h := shiftPieces Q.pieces k
    rwa [first] at h
  let R : RegularPath := ⟨P.a,d,P.ab.trans next,γ,cont,.cut P.ab next
    (congrPieces P.pieces l) (congrPieces second r)⟩
  have trace : Trace R = Trace P ∪ Trace Q := by
    ext z
    constructor
    · rintro ⟨t,⟨ht,td⟩,rfl⟩
      rcases le_total t P.b with h|h
      · exact Or.inl ⟨t,⟨ht,h⟩,(l ⟨ht,h⟩).symm⟩
      exact Or.inr ⟨t-k,shift ⟨h,td⟩,(r ⟨h,td⟩).symm⟩
    rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact ⟨t,⟨ht.1,ht.2.trans next.le⟩,l ht⟩
    have m : t+k ∈ Icc P.b d := ⟨by linarith [ht.1],add_le_add_left ht.2 _⟩
    exact ⟨t+k,⟨P.ab.le.trans m.1,m.2⟩,(r m).trans (by simp)⟩
  have equal (s t) (hs : s ∈ Icc P.a d) (ht : t ∈ Icc P.a d) (st : s < t)
      (eq : γ s = γ t) : s = P.a ∧ start P = stop Q := by
    by_cases left : t ≤ P.b
    · rw [l ⟨hs.1,st.le.trans left⟩,l ⟨ht.1,left⟩] at eq
      exact (st.ne (ip ⟨hs.1,st.le.trans left⟩ ⟨ht.1,left⟩ eq)).elim
    have rt : t ∈ Icc P.b d := ⟨le_of_not_ge left,ht.2⟩
    rw [r rt] at eq
    by_cases right : P.b ≤ s
    · have rs : s ∈ Icc P.b d := ⟨right,hs.2⟩
      rw [r rs] at eq
      exact (st.ne (sub_left_inj.mp (iq (shift rs) (shift rt) eq))).elim
    have ls : s ∈ Icc P.a P.b := ⟨hs.1,le_of_not_ge right⟩
    rw [l ls] at eq
    have h := apart (P.γ s) ⟨s,ls,rfl⟩ ⟨t-k,⟨by linarith,(shift rt).2⟩,eq.symm⟩
    exact ⟨ip ls (left_mem_Icc.mpr P.ab.le) h.1,h.1.symm.trans h.2⟩
  refine ⟨R,trace,l (left_mem_Icc.mpr P.ab.le),
    (r (right_mem_Icc.mpr next.le)).trans (by simp [d,stop]),?_,?_⟩
  · intro s hs t ht eq
    rcases lt_trichotomy s t with h|h|h
    · exact (hs.1.ne' (equal s t (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self ht) h eq).1).elim
    · exact h
    exact (ht.1.ne' (equal t s (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self hs) h eq.symm).1).elim
  intro ne s hs t ht eq
  exact le_antisymm (le_of_not_gt fun h => ne (equal t s ht hs h eq.symm).2)
    (le_of_not_gt fun h => ne (equal s t hs ht h eq).2)

lemma traceCompact (P : RegularPath) : IsCompact (Trace P) :=
  isCompact_Icc.image_of_continuousOn P.cont

lemma traceConnected (P : RegularPath) : IsPreconnected (Trace P) :=
  isPreconnected_Icc.image _ P.cont

lemma startMem (P : RegularPath) : start P ∈ Trace P :=
  ⟨P.a,left_mem_Icc.mpr P.ab.le,rfl⟩

lemma stopMem (P : RegularPath) : stop P ∈ Trace P :=
  ⟨P.b,right_mem_Icc.mpr P.ab.le,rfl⟩

-- Keep both endpoints of every arc in a finite subcover. Each point
-- of the frontier is interior to at least one of these arcs.
def Charts (S E : Set ℂ) :=
  ∀ x ∈ S, ∃ P : RegularPath, embedded P ∧ Trace P ⊆ S ∧ x ∈ middle P ∧
    Trace P ∈ 𝓝[S] x ∧ start P ∈ E ∧ stop P ∈ E

lemma finiteAtlas {U : Set ℂ} (bounded : Bornology.IsBounded U)
    (regular : PiecewiseRegularBoundary U) :
    ∃ E : Set ℂ, E.Finite ∧ Charts (frontier U) E := by
  classical
  have compact := bounded.isCompact_closure.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure (s := U))
  choose W Q opened member inj trace using
    fun x : frontier U => (regular.2 x x.property).2
  obtain ⟨indices,cover⟩ := compact.elim_finite_subcover W opened
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,member _⟩)
  refine ⟨_,(indices.finite_toSet.image (fun j => start (Q j))).union
    (indices.finite_toSet.image (fun j => stop (Q j))),?_⟩
  intro x hx
  obtain ⟨i,hi,near⟩ := mem_iUnion₂.mp (cover hx)
  have small : middle (Q i) ⊆ Trace (Q i) := image_mono Ioo_subset_Icc_self
  have part : middle (Q i) ⊆ frontier U := (trace i).symm.subset.trans inter_subset_left
  have full : Trace (Q i) ⊆ frontier U := by
    have cont := (Q i).cont
    rw [Trace,p204_l23,← closure_Ioo (Q i).ab.ne]
    rw [← closure_Ioo (Q i).ab.ne] at cont
    exact cont.image_closure.trans (closure_minimal part isClosed_frontier)
  refine ⟨Q i,inj i,full,(trace i).subset ⟨hx,near⟩,?_,
    Or.inl ⟨i,hi,rfl⟩,Or.inr ⟨i,hi,rfl⟩⟩
  refine mem_of_superset (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((opened i).mem_nhds near))) ?_
  exact (trace i).subset.trans small

lemma tailIn (P : RegularPath) (sub : Trace P ⊆ S) {T : Set ℂ} (near : T ∈ 𝓝[S] (stop P)) :
    ∃ d ∈ Ioo P.a P.b, P.γ '' Ioo d P.b ⊆ T := by
  have maps : MapsTo P.γ (Icc P.a P.b) S := (mapsTo_image _ _).mono_right sub
  have h := ((P.cont P.b (right_mem_Icc.mpr P.ab.le)).tendsto_nhdsWithin maps).eventually
    (eventually_mem_set.mpr near)
  obtain ⟨r,hr,good⟩ := Metric.mem_nhdsWithin_iff.mp h
  obtain ⟨d,hd,db⟩ := exists_between (max_lt P.ab (sub_lt_self P.b hr))
  refine ⟨d,⟨(le_max_left _ _).trans_lt hd,db⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  refine good ⟨mem_ball.mpr ?_,⟨((le_max_left _ _).trans_lt hd).le.trans ht.1.le,ht.2.le⟩⟩
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
  linarith [(le_max_right _ _).trans_lt hd,ht.1]

lemma unusedSide (P Q : RegularPath) (ip : embedded P) (iq : embedded Q)
    (x : stop P ∈ middle Q) {d} (hd : d ∈ Ioo P.a P.b)
    (fits : P.γ '' Ioo d P.b ⊆ Trace Q) :
    ∃ R : RegularPath, embedded R ∧ Trace R ⊆ Trace Q ∧ start R = stop P ∧
      (stop R = start Q ∨ stop R = stop Q) ∧ Disjoint (P.γ '' Ioo d P.b) (Trace R) := by
  obtain ⟨t,ht,eq⟩ := x
  let L := part Q le_rfl ht.1 ht.2.le
  let R := part Q ht.1.le ht.2 le_rfl
  have left : Icc Q.a t ⊆ Icc Q.a Q.b := Icc_subset_Icc_right ht.2.le
  have right : Icc t Q.b ⊆ Icc Q.a Q.b := Icc_subset_Icc_left ht.1.le
  have il : embedded L := iq.mono left
  have ir : embedded R := iq.mono right
  by_cases free : Disjoint (P.γ '' Ioo d P.b) (Trace R)
  · exact ⟨R,ir,image_mono right,eq,Or.inr rfl,free⟩
  obtain ⟨inj,starts,stops,trace⟩ := reverseFacts L il
  refine ⟨reverse L,inj,trace.subset.trans (image_mono left),starts.trans eq,Or.inl stops,?_⟩
  rw [trace]
  by_contra hit
  have tail : IsPreconnected (P.γ '' Ioo d P.b) :=
    isPreconnected_Ioo.image _ (P.cont.mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hd.1.le)))
  have cover : Trace Q ⊆ Trace L ∪ Trace R := by
    rintro _ ⟨u,hu,rfl⟩
    rcases le_total u t with h|h
    · exact Or.inl ⟨u,⟨hu.1,h⟩,rfl⟩
    exact Or.inr ⟨u,⟨h,hu.2⟩,rfl⟩
  obtain ⟨z,⟨s,hs,e⟩,⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ :=
    isPreconnected_closed_iff.mp tail _ _ (traceCompact L).isClosed (traceCompact R).isClosed
      (fits.trans cover) (not_disjoint_iff_nonempty_inter.mp hit)
      (not_disjoint_iff_nonempty_inter.mp free)
  have same := iq (left hu) (right hv) (eu.trans ev.symm)
  have ut : u = t := le_antisymm hu.2 (same.symm ▸ (show t ≤ v from hv.1))
  have image : P.γ s = P.γ P.b := e.trans (eu.symm.trans ((congrArg Q.γ ut).trans eq))
  exact hs.2.ne (ip ⟨hd.1.le.trans hs.1.le,hs.2.le⟩ (right_mem_Icc.mpr P.ab.le) image)

-- Follow the unused side until the first return to the old arc. If
-- there is no return, a new chart endpoint has been reached.
lemma grow {E : Set ℂ} (P R : RegularPath) (ip : embedded P) (ir : embedded R)
    (link : start R = stop P) (target : stop R ∈ E)
    {d} (hd : d ∈ Ioo P.a P.b) (free : Disjoint (P.γ '' Ioo d P.b) (Trace R)) :
    (∃ Q, SimplePath Q ∧ ClosedPath Q ∧ Trace Q ⊆ Trace P ∪ Trace R) ∨
    ∃ Q, embedded Q ∧ Trace Q = Trace P ∪ Trace R ∧ ∃ z ∈ E, z ∈ Trace Q ∧ z ∉ Trace P := by
  let K := P.γ '' Icc P.a d
  have initial : Icc P.a d ⊆ Icc P.a P.b := Icc_subset_Icc_right hd.2.le
  have compact : IsCompact K := isCompact_Icc.image_of_continuousOn (P.cont.mono initial)
  have misses : start R ∉ K := by
    rintro ⟨s,hs,e⟩
    exact hd.2.not_ge ((ip (initial hs) (right_mem_Icc.mpr P.ab.le) (e.trans link)) ▸ hs.2)
  have early (s) (hs : s ∈ Ioc R.a R.b) (member : R.γ s ∈ Trace P) : R.γ s ∈ K := by
    obtain ⟨t,ht,eq⟩ := member
    rcases le_or_gt t d with h|h
    · exact ⟨t,⟨ht.1,h⟩,eq⟩
    rcases ht.2.eq_or_lt with k|k
    · subst t
      exact (hs.1.ne (ir (left_mem_Icc.mpr R.ab.le) (Ioc_subset_Icc_self hs)
        (link.trans eq))).elim
    exact (disjoint_left.mp free ⟨t,⟨h,k⟩,eq⟩ ⟨s,Ioc_subset_Icc_self hs,rfl⟩).elim
  let hit := Icc R.a R.b ∩ R.γ ⁻¹' K
  by_cases h : hit.Nonempty
  · left
    have finite : IsCompact hit := isCompact_Icc.of_isClosed_subset
      (R.cont.preimage_isClosed_of_isClosed isClosed_Icc compact.isClosed) inter_subset_left
    obtain ⟨t,⟨ht,s,hs,eq⟩,first⟩ := finite.exists_isMinOn h continuous_id.continuousOn
    have at' : R.a < t := lt_of_le_of_ne ht.1 (by
      intro same; subst t; exact misses ⟨s,hs,eq⟩)
    have sb := hs.2.trans_lt hd.2
    let A := part P hs.1 sb le_rfl
    let B := part R le_rfl at' ht.2
    have subA : Icc s P.b ⊆ Icc P.a P.b := Icc_subset_Icc_left hs.1
    have subB : Icc R.a t ⊆ Icc R.a R.b := Icc_subset_Icc_right ht.2
    have apart (z) (hz : z ∈ Trace A) (right : z ∈ B.γ '' Ioc B.a B.b) :
        z = start A ∧ z = stop B := by
      obtain ⟨v,hv,rfl⟩ := right
      have meet := early v ⟨hv.1,hv.2.trans ht.2⟩ (image_mono subA hz)
      have vt : v = t := le_antisymm hv.2 (first ⟨subB (Ioc_subset_Icc_self hv),meet⟩)
      subst v
      exact ⟨eq.symm,rfl⟩
    obtain ⟨Q,trace,began,ended,simple,_⟩ :=
      join A B (ip.mono subA) (ir.mono subB) link.symm apart
    exact ⟨Q,simple,began.trans (eq.trans ended.symm),
      trace.subset.trans (union_subset_union (image_mono subA) (image_mono subB))⟩
  right
  have off (s) (hs : s ∈ Ioc R.a R.b) (member : R.γ s ∈ Trace P) : False :=
    h ⟨s,Ioc_subset_Icc_self hs,early s hs member⟩
  have distinct : stop R ∉ Trace P := off R.b (right_mem_Ioc.mpr R.ab)
  obtain ⟨Q,trace,_,_,_,extension⟩ := join P R ip ir link.symm (by
    rintro _ member ⟨s,hs,rfl⟩; exact (off s hs member).elim)
  exact ⟨Q,extension (ne_of_mem_of_not_mem (startMem P) distinct),trace,stop R,target,
    trace.symm.subset (Or.inr (stopMem R)),distinct⟩

-- Maximize the set of chart endpoints met by an embedded arc in a
-- component. Growth at the final point must then produce a loop.
lemma findLoop {E : Set ℂ} (finite : E.Finite) (charts : Charts S E)
    (x : ℂ) (hx : x ∈ S) :
    ∃ P, SimplePath P ∧ ClosedPath P ∧ Trace P ⊆ connectedComponentIn S x := by
  classical
  let C := connectedComponentIn S x
  have entire (Q : RegularPath) (sub : Trace Q ⊆ S) {z : ℂ} (hz : z ∈ C)
      (member : z ∈ middle Q) : Trace Q ⊆ C := by
    unfold C
    rw [connectedComponentIn_eq hz]
    exact (traceConnected Q).subset_connectedComponentIn (image_mono Ioo_subset_Icc_self member) sub
  let arcs := {P : RegularPath | embedded P ∧ Trace P ⊆ C}
  obtain ⟨A,iA,sA,mA,_⟩ := charts x hx
  have existsArc : arcs.Nonempty := ⟨A,iA,entire A sA (mem_connectedComponentIn hx) mA⟩
  have count : ((fun P => E ∩ Trace P) '' arcs).Finite := finite.powerset.subset
    (by rintro _ ⟨P,_,rfl⟩; exact inter_subset_left)
  obtain ⟨P,⟨ip,sub⟩,maximal⟩ := count.exists_maximalFor' _ _ existsArc
  have last : stop P ∈ C := sub (stopMem P)
  obtain ⟨Q,iq,sq,mq,near,first,final⟩ := charts _ (connectedComponentIn_subset S x last)
  obtain ⟨d,hd,fits⟩ := tailIn P (sub.trans (connectedComponentIn_subset S x)) near
  obtain ⟨R,ir,sr,link,side,free⟩ := unusedSide P Q ip iq mq hd fits
  have target : stop R ∈ E := side.elim (fun h => h.symm ▸ first) (fun h => h.symm ▸ final)
  have contains : Trace P ∪ Trace R ⊆ C := union_subset sub (sr.trans (entire Q sq last mq))
  rcases grow P R ip ir link target hd free with ⟨T,simple,closed,inside⟩|⟨T,it,tr,z,ez,tz,out⟩
  · exact ⟨T,simple,closed,inside.trans contains⟩
  have larger : T ∈ arcs := ⟨it,tr.subset.trans contains⟩
  have reverse := maximal larger (inter_subset_inter_right E (subset_union_left.trans tr.symm.subset))
  exact (out (reverse ⟨ez,tz⟩).2).elim

def Wing (A : Set ℂ) (x : ℂ) :=
  IsPreconnected A ∧ x ∈ A ∧ ∃ y ∈ A, y ≠ x

lemma wings (P : RegularPath) (closed : ClosedPath P) (simple : SimplePath P)
    (sub : Trace P ⊆ S) {x : ℂ} (hx : x ∈ Trace P)
    {T : Set ℂ} (near : T ∈ 𝓝[S] x) :
    ∃ A B, Wing A x ∧ Wing B x ∧ A ⊆ Trace P ∩ T ∧ B ⊆ Trace P ∩ T ∧
      ∀ w ∈ A, w ∈ B → w = x := by
  have maps : MapsTo P.γ (Icc P.a P.b) S := (mapsTo_image _ _).mono_right sub
  have point : ∃ t ∈ Ioc P.a P.b, P.γ t = x := by
    obtain ⟨t,ht,eq⟩ := hx
    rcases ht.1.eq_or_lt with h|h
    · exact ⟨P.b,right_mem_Ioc.mpr P.ab,closed.symm.trans ((congrArg P.γ h).trans eq)⟩
    exact ⟨t,⟨h,ht.2⟩,eq⟩
  obtain ⟨t,ht,eq⟩ := point
  let m := (P.a+t)/2
  have am : P.a < m := by unfold m; linarith [ht.1]
  have mt : m < t := by unfold m; linarith [ht.1]
  have right : ∃ s ∈ Ico P.a P.b, P.γ s = x ∧ (s=t ∨ s=P.a) := by
    rcases ht.2.eq_or_lt with h|h
    · exact ⟨P.a,⟨le_rfl,P.ab⟩,closed.trans ((congrArg P.γ h.symm).trans eq),Or.inr rfl⟩
    exact ⟨t,⟨ht.1.le,h⟩,eq,Or.inl rfl⟩
  obtain ⟨s,hs,es,side⟩ := right
  have radius (u) (hu : u ∈ Icc P.a P.b) (e : P.γ u = x) :
      ∃ r > 0, ∀ v ∈ Icc P.a P.b, dist v u < r → P.γ v ∈ T := by
    have h := (P.cont u hu).tendsto_nhdsWithin maps
    rw [e] at h
    obtain ⟨r,hr,good⟩ := Metric.mem_nhdsWithin_iff.mp (h.eventually (eventually_mem_set.mpr near))
    exact ⟨r,hr,fun _ hv close => good ⟨close,hv⟩⟩
  obtain ⟨r,hr,left⟩ := radius t (Ioc_subset_Icc_self ht) eq
  obtain ⟨q,hq,right⟩ := radius s (Ico_subset_Icc_self hs) es
  obtain ⟨a,ha,at'⟩ := exists_between (max_lt mt (sub_lt_self t hr))
  obtain ⟨b,sb,hb⟩ := exists_between (lt_min (lt_min hs.2 (lt_add_of_pos_right s hq))
    (lt_add_of_pos_right s (sub_pos.mpr am)))
  have ma := (le_max_left _ _).trans_lt ha
  have aa := am.trans ma
  have bb := (hb.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have la : Icc a t ⊆ Icc P.a P.b := Icc_subset_Icc aa.le ht.2
  have rb : Icc s b ⊆ Icc P.a P.b := Icc_subset_Icc hs.1 bb.le
  refine ⟨P.γ '' Icc a t,P.γ '' Icc s b,⟨isPreconnected_Icc.image _ (P.cont.mono la),
    ⟨t,right_mem_Icc.mpr at'.le,eq⟩,P.γ a,mem_image_of_mem _ (left_mem_Icc.mpr at'.le),?_⟩,
    ⟨isPreconnected_Icc.image _ (P.cont.mono rb),⟨s,left_mem_Icc.mpr sb.le,es⟩,P.γ b,
      mem_image_of_mem _ (right_mem_Icc.mpr sb.le),?_⟩,?_,?_,?_⟩
  · exact fun e => at'.ne (simple ⟨aa,at'.le.trans ht.2⟩ ht (e.trans eq.symm))
  · intro e
    have same := simple ⟨hs.1.trans_lt sb,bb.le⟩ ht (e.trans eq.symm)
    rcases side with h|h <;> linarith [hb.trans_le (min_le_right _ _)]
  · rintro _ ⟨u,hu,rfl⟩
    refine ⟨⟨u,la hu,rfl⟩,left u (la hu) ?_⟩
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2)]
    linarith [hu.1,(le_max_right _ _).trans_lt ha]
  · rintro _ ⟨u,hu,rfl⟩
    refine ⟨⟨u,rb hu,rfl⟩,right u (rb hu) ?_⟩
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith [hu.2,(hb.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)]
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,ev⟩
  rcases hv.1.eq_or_lt with e|e
  · exact ev.symm.trans ((congrArg P.γ e.symm).trans es)
  have vu := simple ⟨hs.1.trans_lt e,(rb hv).2⟩ ⟨aa.trans_le hu.1,(la hu).2⟩ ev
  rcases side with h|h <;> exfalso <;>
    linarith [hv.2,hu.1,hu.2,hb.trans_le (min_le_right _ _)]

lemma intermediate (Q : RegularPath) (iq : embedded Q) (conn : IsPreconnected S)
    (sub : S ⊆ Trace Q) {s t u : ℝ} (hs : s ∈ Icc Q.a Q.b) (ht : t ∈ Icc Q.a Q.b)
    (first : Q.γ s ∈ S) (last : Q.γ t ∈ S) (hu : u ∈ Icc s t) : Q.γ u ∈ S := by
  have ac := hs.1.trans hu.1
  have cb := hu.2.trans ht.2
  have left : Icc Q.a u ⊆ Icc Q.a Q.b := Icc_subset_Icc_right cb
  have right : Icc u Q.b ⊆ Icc Q.a Q.b := Icc_subset_Icc_left ac
  have cover : S ⊆ Q.γ '' Icc Q.a u ∪ Q.γ '' Icc u Q.b := by
    rw [← image_union,Icc_union_Icc_eq_Icc ac cb]
    exact sub
  obtain ⟨w,member,⟨v,hv,e⟩,⟨z,hz,h⟩⟩ := isPreconnected_closed_iff.mp conn _ _
    (isCompact_Icc.image_of_continuousOn (Q.cont.mono left)).isClosed
    (isCompact_Icc.image_of_continuousOn (Q.cont.mono right)).isClosed cover
    ⟨_,first,s,⟨hs.1,hu.1⟩,rfl⟩ ⟨_,last,t,⟨hu.2,ht.2⟩,rfl⟩
  have vz := iq (left hv) (right hz) (e.trans h.symm)
  rw [show u = v by linarith [hv.2,hz.1],e]
  exact member

-- Simplicity forces the two branches at a point of the loop to lie on
-- opposite sides in local coordinates. The loop is thus relatively open.
lemma neighborhood {E : Set ℂ} (charts : Charts S E) (P : RegularPath)
    (closed : ClosedPath P) (simple : SimplePath P) (sub : Trace P ⊆ S) :
    ∀ x ∈ Trace P, Trace P ∈ 𝓝[S] x := by
  intro x hx
  obtain ⟨Q,iq,_,⟨t,ht,eq⟩,near,_⟩ := charts x (sub hx)
  obtain ⟨A,B,⟨ca,xa,y,hy,ny⟩,⟨cb,xb,z,hz,nz⟩,sa,sb,only⟩ :=
    wings P closed simple sub hx near
  obtain ⟨s,hs,eys⟩ := (sa hy).2
  obtain ⟨u,hu,ezu⟩ := (sb hz).2
  have memA := eys.symm ▸ hy
  have memB := ezu.symm ▸ hz
  have aa := sa.trans inter_subset_right
  have bb := sb.trans inter_subset_right
  have middleA := eq.symm ▸ xa
  have middleB := eq.symm ▸ xb
  have tt := Ioo_subset_Icc_self ht
  have st : s ≠ t := by rintro rfl; exact ny (eys.symm.trans eq)
  have ut : u ≠ t := by rintro rfl; exact nz (ezu.symm.trans eq)
  have distinct (v) (hv : v ∈ Icc Q.a Q.b) (va : Q.γ v ∈ A) (vb : Q.γ v ∈ B) :
      v = t := iq hv tt ((only _ va vb).trans eq.symm)
  have covered : ∃ l r, t ∈ Ioo l r ∧ Q.γ '' Ioo l r ⊆ Trace P := by
    rcases lt_or_gt_of_ne st with h|h <;> rcases lt_or_gt_of_ne ut with k|k
    · rcases le_total s u with m|m
      · exact (ut (distinct u hu (intermediate Q iq ca aa hs tt memA middleA ⟨m,k.le⟩)
          memB)).elim
      exact (st (distinct s hs memA (intermediate Q iq cb bb hu tt memB middleB ⟨m,h.le⟩))).elim
    · refine ⟨s,u,⟨h,k⟩,?_⟩
      rintro _ ⟨v,hv,rfl⟩
      rcases le_total v t with m|m
      · exact (sa (intermediate Q iq ca aa hs tt memA middleA ⟨hv.1.le,m⟩)).1
      exact (sb (intermediate Q iq cb bb tt hu middleB memB ⟨m,hv.2.le⟩)).1
    · refine ⟨u,s,⟨k,h⟩,?_⟩
      rintro _ ⟨v,hv,rfl⟩
      rcases le_total v t with m|m
      · exact (sb (intermediate Q iq cb bb hu tt memB middleB ⟨hv.1.le,m⟩)).1
      exact (sa (intermediate Q iq ca aa tt hs middleA memA ⟨m,hv.2.le⟩)).1
    rcases le_total s u with m|m
    · exact (st (distinct s hs memA (intermediate Q iq cb bb tt hu middleB memB ⟨h.le,m⟩))).elim
    exact (ut (distinct u hu (intermediate Q iq ca aa tt hs middleA memA ⟨k.le,m⟩) memB)).elim
  obtain ⟨l,r,included,cover⟩ := covered
  let K := Q.γ '' (Icc Q.a Q.b ∩ (Ioo l r)ᶜ)
  have compact : IsCompact K := (isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
    ).image_of_continuousOn (Q.cont.mono inter_subset_left)
  have off : x ∉ K := by
    rintro ⟨v,⟨hv,no⟩,e⟩
    exact no ((iq hv tt (e.trans eq.symm)).symm ▸ included)
  filter_upwards [near,mem_nhdsWithin_of_mem_nhds (compact.isClosed.isOpen_compl.mem_nhds off)]
    with w hw outside
  obtain ⟨v,hv,rfl⟩ := hw
  exact cover ⟨v,Classical.byContradiction fun no => outside ⟨v,⟨hv,no⟩,rfl⟩,rfl⟩

lemma components (S : Set ℂ) {E : Set ℂ} (finite : E.Finite) (charts : Charts S E) :
    ∃ Γ : Cycle, (∀ j, SimplePath (Γ.path j)) ∧
      Pairwise (fun i j => Disjoint (Trace (Γ.path i)) (Trace (Γ.path j))) ∧
      (Contour.ofCycle Γ).K = S := by
  classical
  let D := connectedComponentIn S '' S
  have few : D.Finite := (finite.image (connectedComponentIn S)).subset (by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨P,_,sub,member,_,first,_⟩ := charts x hx
    have contained := (traceConnected P).subset_connectedComponentIn
      (image_mono Ioo_subset_Icc_self member) sub
    exact ⟨_,first,(connectedComponentIn_eq (contained (startMem P))).symm⟩)
  letI := few.fintype
  have loops (C : D) : ∃ P, SimplePath P ∧ ClosedPath P ∧ Trace P = C.val := by
    obtain ⟨x,hx,h⟩ := C.property
    obtain ⟨P,simple,closed,sub⟩ := findLoop finite charts x hx
    refine ⟨P,simple,closed,?_⟩
    rw [← h]
    apply Subset.antisymm sub
    have along := sub.trans (connectedComponentIn_subset S x)
    intro z hz
    by_contra missing
    obtain ⟨w,_,member,edge⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_connectedComponentIn (F := S) (x := x)) _ _
      (traceCompact P).isClosed (isClosed_closure (s := S \ Trace P))
      (fun y hy => (em (y ∈ Trace P)).imp_right
        (fun no => subset_closure ⟨connectedComponentIn_subset S x hy,no⟩))
      ⟨_,sub (startMem P),startMem P⟩
      ⟨_,hz,subset_closure ⟨connectedComponentIn_subset S x hz,missing⟩⟩
    obtain ⟨r,pos,inside⟩ := Metric.mem_nhdsWithin_iff.mp
      (neighborhood charts P closed simple along w member)
    obtain ⟨y,hy,inSet,notIn⟩ := mem_closure_iff_nhds.mp edge _ (ball_mem_nhds w pos)
    exact notIn (inside ⟨hy,inSet⟩)
  choose P simple closed trace using loops
  let e := (Fintype.equivFin D).symm
  let Γ : Cycle := ⟨_,fun j => P (e j),fun j => closed (e j)⟩
  refine ⟨Γ,fun j => simple (e j),?_,?_⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro z zi zj
    obtain ⟨x,_,hx⟩ := (e i).property
    obtain ⟨y,_,hy⟩ := (e j).property
    have ix : z ∈ connectedComponentIn S x := (hx.trans (trace (e i)).symm).symm.subset zi
    have iy : z ∈ connectedComponentIn S y := (hy.trans (trace (e j)).symm).symm.subset zj
    exact ne (e.injective (Subtype.ext (hx.symm.trans ((connectedComponentIn_eq ix).trans
      ((connectedComponentIn_eq iy).symm.trans hy)))))
  change (⋃ j, Trace (P (e j))) = S
  ext z
  constructor
  · intro hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    obtain ⟨x,_,hx⟩ := (e j).property
    exact connectedComponentIn_subset S x ((hx.trans (trace (e j)).symm).symm.subset hj)
  intro hz
  obtain ⟨j,hj⟩ := e.surjective ⟨_,⟨z,hz,rfl⟩⟩
  exact mem_iUnion.mpr ⟨j,by rw [trace,hj]; exact mem_connectedComponentIn hz⟩

variable {Γ : Cycle} {U : Set ℂ}

structure Loops (U : Set ℂ) (Γ : Cycle) : Prop where
  simple : ∀ j, SimplePath (Γ.path j)
  apart : Pairwise (fun i j => Disjoint (Trace (Γ.path i)) (Trace (Γ.path j)))
  trace : (Contour.ofCycle Γ).K = frontier U

lemma onFrontier (h : Loops U Γ) (i) : Trace (Γ.path i) ⊆ frontier U := by
  rw [← h.trace]; exact subset_iUnion (fun j => Trace (Γ.path j)) i

-- Equal indices at two points would make the logarithm of their
-- quotient single-valued on every loop. Glue these logarithms on the
-- disjoint traces and extend over U, contradicting the large-circle test.
lemma distinguish (h : Loops U Γ) (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    {a b : ℂ} (inside : a ∈ U) (outside : b ∉ closure U)
    (same : ∀ i, Winding (Γ.path i) a = Winding (Γ.path i) b) : False := by
  classical
  have localLog (i) : ∃ D : ℂ → ℂ, Continuous D ∧ ∀ w ∈ Trace (Γ.path i),
      exp (D w) * (w-b) = w-a := by
    let P := Γ.path i
    have ha : a ∉ Trace P := fun edge => (onFrontier h i edge).2 (opened.interior_eq.symm ▸ inside)
    have hb : b ∉ Trace P := fun edge => outside (onFrontier h i edge).1
    obtain ⟨L,cL,l,left⟩ := pathLog P ha
    obtain ⟨R,cR,r,right⟩ := pathLog P hb
    have ends : L P.a - R P.a = L P.b - R P.b := by
      rw [show Winding P a = Winding P b from same i,right] at left
      linear_combination left
    obtain ⟨D,cD,matchPath⟩ := descend P (h.simple i) (Γ.closed i) (cL.sub cR) ends
    refine ⟨D,cD,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    change exp (D (P.γ t)) * (P.γ t-b) = _
    rw [matchPath t ht,Pi.sub_apply,exp_sub,l t ht,r t ht,
      div_mul_cancel₀ _ (sub_ne_zero.mpr (fun e => hb ⟨t,ht,e⟩))]
  choose D cD identity using localLog
  have separate (i : Fin Γ.n) : ∃ ρ : C(ℂ,ℝ), EqOn ρ 1 (Trace (Γ.path i)) ∧
      ∀ j, j ≠ i → EqOn ρ 0 (Trace (Γ.path j)) := by
    let K := ⋃ j : {j // j ≠ i}, Trace (Γ.path j.val)
    have closed : IsClosed K := isClosed_iUnion_of_finite fun _ => (traceCompact _).isClosed
    have disjoint : Disjoint K (Trace (Γ.path i)) := by
      apply disjoint_left.mpr
      intro w hw hi
      obtain ⟨j,hj⟩ := mem_iUnion.mp hw
      exact disjoint_left.mp (h.apart j.property) hj hi
    obtain ⟨ρ,zero,one,_⟩ := exists_continuous_zero_one_of_isClosed closed
      (traceCompact _).isClosed disjoint
    exact ⟨ρ,one,fun j hj _ hw => zero (mem_iUnion.mpr ⟨⟨j,hj⟩,hw⟩)⟩
  choose ρ one zero using separate
  let F (w : ℂ) := ∑ i, (ρ i w : ℂ) * D i w
  have cont : Continuous F := by unfold F; fun_prop
  let G := U.piecewise (fun w => exp (F w) * (w-b)) (fun w => w-a)
  have continuous : Continuous G := by
    refine Continuous.piecewise ?_ (cont.cexp.mul (continuous_id.sub continuous_const))
      (continuous_id.sub continuous_const)
    intro w hw
    rw [← h.trace] at hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show w ∈ ⋃ j, Trace (Γ.path j) from hw)
    have eq : F w = D i w := by
      unfold F
      rw [Finset.sum_eq_single i]
      · simp [one i hi]
      · intro j _ distinct; simp [zero j i distinct.symm hi]
      simp
    rw [eq,identity i w hi]
  refine largeCircle (a := a) bounded continuous ?_ (fun z hz => by simp [G,hz])
  intro z
  by_cases hz : z ∈ U
  · simp only [G,piecewise_eq_of_mem _ _ _ hz]
    exact mul_ne_zero (exp_ne_zero _) (sub_ne_zero.mpr (ne_of_mem_of_not_mem (subset_closure hz) outside))
  simp only [G,piecewise_eq_of_notMem _ _ _ hz]
  exact sub_ne_zero.mpr (ne_of_mem_of_not_mem inside hz).symm

lemma reverseLoop (P : RegularPath) (closed : ClosedPath P) (simple : SimplePath P) :
    ClosedPath (reverse P) ∧ SimplePath (reverse P) ∧ Trace (reverse P) = Trace P ∧
      ∀ z ∉ Trace P, Winding (reverse P) z = -Winding P z := by
  have ends : ClosedPath (reverse P) := by
    simpa [ClosedPath,p205_l02,reverse] using (show P.γ P.b = P.γ P.a from closed.symm)
  have trace : Trace (reverse P) = Trace P := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      change t ∈ Icc (-P.b) (-P.a) at ht
      exact ⟨-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,rfl⟩
    rintro ⟨t,ht,rfl⟩
    exact ⟨-t,⟨neg_le_neg ht.2,neg_le_neg ht.1⟩,by simp [reverse]⟩
  have inj : InjOn P.γ (Ico P.a P.b) := by
    intro s hs t ht e
    rcases hs.1.eq_or_lt with h|h <;> rcases ht.1.eq_or_lt with k|k
    · exact h.symm.trans k
    · subst s
      exact (ht.2.ne (simple ⟨k,ht.2.le⟩ (right_mem_Ioc.mpr P.ab) (e.symm.trans closed))).elim
    · subst t
      exact (hs.2.ne (simple ⟨h,hs.2.le⟩ (right_mem_Ioc.mpr P.ab) (e.trans closed))).elim
    exact simple ⟨h,hs.2.le⟩ ⟨k,ht.2.le⟩ e
  refine ⟨ends,?_,trace,?_⟩
  · intro s hs t ht e
    change s ∈ Ioc (-P.b) (-P.a) at hs
    change t ∈ Ioc (-P.b) (-P.a) at ht
    exact neg_injective (inj ⟨by linarith [hs.2],by linarith [hs.1]⟩
      ⟨by linarith [ht.2],by linarith [ht.1]⟩ e)
  intro z hz
  obtain ⟨L,cL,logarithm,increment⟩ := pathLog P hz
  have changeLog := branchIntegral (reverse P).pieces (reverse P).cont (z := z)
    (cL.comp continuous_neg) (by
      intro t ht
      change t ∈ Icc (-P.b) (-P.a) at ht
      exact logarithm (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  apply mul_left_cancel₀ period_ne
  rw [mul_neg,increment]
  unfold Winding p205_l28 LineIntegral p204_l26
  rw [mul_inv_cancel_left₀ period_ne,changeLog]
  simp [reverse]

lemma othersNear (h : Loops U Γ) (i : Fin Γ.n) {x} (hx : x ∈ Trace (Γ.path i)) :
    ∀ᶠ w in 𝓝 x, ∀ j, j ≠ i → Winding (Γ.path j) w = Winding (Γ.path j) (start (Γ.path i)) := by
  rw [eventually_all]
  intro j
  by_cases eq : j = i
  · exact Eventually.of_forall fun _ ne => (ne eq).elim
  have sub : Trace (Γ.path i) ⊆ (Trace (Γ.path j))ᶜ := fun _ hz =>
    disjoint_left.mp (h.apart (Ne.symm eq)) hz
  have same := p205_l37_component (Γ.path j) (Γ.closed j) (sub (startMem _))
    ((traceConnected _).subset_connectedComponentIn (startMem _) sub hx)
  filter_upwards [(loop (Γ.path j) (Γ.closed j)).index_near (sub hx)] with w hw
  exact fun _ => hw.trans same

lemma twoValues (P : RegularPath) (closed : ClosedPath P) (simple : SimplePath P) :
    ∃ k : ℂ, (k = 1 ∨ k = -1) ∧ ∀ z ∉ Trace P, Winding P z = 0 ∨ Winding P z = k := by
  obtain ⟨a,inside⟩ := Separation.interior P closed simple
  refine ⟨_,p205_l53_interior P closed simple inside,fun z off => ?_⟩
  by_cases hz : Bornology.IsBounded (connectedComponentIn (Trace P)ᶜ z)
  · right
    apply p205_l37_component P closed inside.1
    rw [Separation.sameInterior P closed simple inside (show InBoundedComponent P z from ⟨off,hz⟩)]
    exact mem_connectedComponentIn off
  exact Or.inl (p205_l53_exterior P closed ⟨off,hz⟩)

def indicator (U : Set ℂ) := U.indicator (fun _ => (1:ℂ))

-- Near a loop all other indices are fixed. Points of U and points
-- outside its closure must therefore have distinct values on this
-- loop. Orient it so that passing from outside to U adds one.
lemma orient (h : Loops U Γ) (regular : PiecewiseRegularBoundary U)
    (bounded : Bornology.IsBounded U) (i : Fin Γ.n) :
    ∃ Q, ClosedPath Q ∧ SimplePath Q ∧ Trace Q = Trace (Γ.path i) ∧
      ∀ x ∈ Trace Q, ∃ c, ∀ᶠ w in 𝓝 x, w ∉ frontier U → Winding Q w - indicator U w = c := by
  let P := Γ.path i
  have opened := regular.1
  have edge := onFrontier h i (startMem _)
  have neighborhood := othersNear h i (startMem _)
  obtain ⟨a,inside,left⟩ := ((mem_closure_iff_frequently.mp edge.1).and_eventually neighborhood).exists
  obtain ⟨b,outside,right⟩ := ((mem_closure_iff_frequently.mp (regular.2 _ edge).1
    ).and_eventually neighborhood).exists
  have aOff : a ∉ frontier U := fun m => m.2 (opened.interior_eq.symm ▸ inside)
  have bOff : b ∉ frontier U := fun m => outside m.1
  have apart : Winding P a ≠ Winding P b := by
    intro same
    apply distinguish h opened bounded inside outside
    intro j
    by_cases eq : j = i
    · subst j; exact same
    exact (left j eq).trans (right j eq).symm
  obtain ⟨k,sign,values⟩ := twoValues P (Γ.closed i) (h.simple i)
  have va := values a (mt (@onFrontier _ _ h i _) aOff)
  have vb := values b (mt (@onFrontier _ _ h i _) bOff)
  have jump : Winding P a - Winding P b = 1 ∨ Winding P a - Winding P b = -1 := by
    rcases va with fa|fa <;> rcases vb with fb|fb <;> rcases sign with s|s <;>
      simp [fa,fb,s] at apart ⊢
  have choose : ∃ Q, ClosedPath Q ∧ SimplePath Q ∧ Trace Q = Trace P ∧
      Winding Q a - Winding Q b = 1 ∧
      ∀ y ∉ Trace P, ∀ z ∉ Trace P, Winding P y = Winding P z → Winding Q y = Winding Q z := by
    rcases jump with pos|neg
    · exact ⟨P,Γ.closed i,h.simple i,rfl,pos,fun _ _ _ _ e => e⟩
    obtain ⟨closed,simple,trace,flip⟩ := reverseLoop P (Γ.closed i) (h.simple i)
    refine ⟨reverse P,closed,simple,trace,?_,?_⟩
    · rw [flip a (mt (@onFrontier _ _ h i _) aOff),flip b (mt (@onFrontier _ _ h i _) bOff)]
      linear_combination -neg
    intro y hy z hz eq
    rw [flip y hy,flip z hz,eq]
  obtain ⟨Q,closed,simple,trace,step,agree⟩ := choose
  refine ⟨Q,closed,simple,trace,fun x hx => ⟨Winding Q b,?_⟩⟩
  filter_upwards [othersNear h i (trace.subset hx)] with w same
  intro off
  have hw : w ∉ Trace P := mt (@onFrontier _ _ h i _) off
  have compare : Winding P w = Winding P a ∨ Winding P w = Winding P b := by
    rcases values w hw with ew|ew <;> rcases va with fa|fa <;> rcases vb with fb|fb <;>
      simp [ew,fa,fb] at apart ⊢
  rcases compare with first|second
  · have member : w ∈ U := by
      by_contra no
      apply distinguish h opened bounded inside (show w ∉ closure U from
        fun m => off ⟨m,fun h => no (interior_subset h)⟩)
      intro j
      by_cases eq : j = i
      · subst j; exact first.symm
      exact (left j eq).trans (same j eq).symm
    rw [agree w hw a (mt (@onFrontier _ _ h i _) aOff) first,indicator,indicator_of_mem member]
    linear_combination step
  have no : w ∉ U := by
    intro member
    apply distinguish h opened bounded member outside
    intro j
    by_cases eq : j = i
    · subst j; exact second
    exact (same j eq).trans (right j eq).symm
  rw [agree w hw b (mt (@onFrontier _ _ h i _) bOff) second,indicator,indicator_of_notMem no,sub_zero]

-- The oriented winding sum minus the characteristic function has no
-- jump at any loop. It therefore extends as a locally constant function
-- on the plane, and vanishes far from the bounded set.
lemma total (h : Loops U Γ) (opened : IsOpen U) (bounded : Bornology.IsBounded U)
    (jump : ∀ i, ∀ x ∈ Trace (Γ.path i), ∃ c,
      ∀ᶠ w in 𝓝 x, w ∉ frontier U → Winding (Γ.path i) w - indicator U w = c) :
    PositiveBoundary U Γ := by
  classical
  have locally (x : ℂ) : ∃ c, ∀ᶠ w in 𝓝 x, w ∉ frontier U →
      CycleIndex Γ w - indicator U w = c := by
    by_cases edge : x ∈ frontier U
    · rw [← h.trace] at edge
      obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ j, Trace (Γ.path j) from edge)
      obtain ⟨c,near⟩ := jump i x hi
      refine ⟨c + ∑ j ∈ Finset.univ.erase i, Winding (Γ.path j) (start (Γ.path i)),?_⟩
      filter_upwards [near,othersNear h i hi] with w hw same
      intro off
      rw [CycleIndex,p205_l39,← Finset.add_sum_erase _ _ (Finset.mem_univ i),add_sub_right_comm]
      exact congrArg₂ (· + ·) (hw off) (Finset.sum_congr rfl fun j hj =>
        same j (Finset.mem_erase.mp hj).1)
    have constant : ∀ᶠ w in 𝓝 x, indicator U w = indicator U x := by
      by_cases inside : x ∈ U
      · filter_upwards [opened.mem_nhds inside] with w hw
        simp [indicator,inside,hw]
      have outside : x ∉ closure U := fun m => edge ⟨m,fun v => inside (interior_subset v)⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds outside] with w hw
      simp [indicator,inside,show w ∉ U from fun m => hw (subset_closure m)]
    refine ⟨CycleIndex Γ x - indicator U x,?_⟩
    filter_upwards [constant,(Contour.ofCycle Γ).index_near (by rw [h.trace]; exact edge)]
      with w hw same
    rw [Contour.index_cycle,Contour.index_cycle] at same
    exact fun _ => congrArg₂ (· - ·) same hw
  choose g near using locally
  have constant : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(near x).eventually_nhds] with y hy
    have often : ∃ᶠ w in 𝓝 y, w ∉ frontier U := by
      by_cases edge : y ∈ frontier U
      · exact (mem_closure_iff_frequently.mp edge.1).mono fun _ inSet hit =>
          hit.2 (opened.interior_eq.symm ▸ inSet)
      exact (show ∀ᶠ w in 𝓝 y, w ∉ frontier U from isClosed_frontier.isOpen_compl.mem_nhds edge).frequently
    obtain ⟨w,off,first,second⟩ := (often.and_eventually (hy.and (near y))).exists
    exact (second off).symm.trans (first off)
  obtain ⟨R,pos,inside⟩ := bounded.isCompact_closure.isBounded.exists_pos_norm_lt
  have small : closure U ⊆ ball (0:ℂ) R := fun z hz => by
    simpa only [mem_ball,dist_zero_right] using inside z hz
  have far : (R:ℂ) ∉ ball (0:ℂ) R := by simp [abs_of_pos pos]
  have outside : (R:ℂ) ∉ closure U := fun hz => far (small hz)
  have zero := (Contour.ofCycle Γ).index_ball (a := 0) (r := R)
    (by rw [h.trace]; exact frontier_subset_closure.trans small) far
  rw [Contour.index_cycle] at zero
  have vanish := (near R).self_of_nhds (fun m => outside m.1)
  rw [zero,indicator,indicator_of_notMem (show (R:ℂ) ∉ U from
    fun m => outside (subset_closure m)),sub_zero] at vanish
  have formula (z) (off : z ∉ frontier U) : CycleIndex Γ z = indicator U z :=
    sub_eq_zero.mp (((near z).self_of_nhds off).trans
      ((constant.apply_eq_of_preconnectedSpace z R).trans vanish.symm))
  refine ⟨h.trace,fun z hz => ?_,fun z hz => ?_⟩
  · rw [formula z (fun m => m.2 (opened.interior_eq.symm ▸ hz)),indicator,indicator_of_mem hz]
  rw [formula z (fun m => hz m.1),indicator,indicator_of_notMem (fun m => hz (subset_closure m))]

end BoundaryLoops

/-- Appendix B, page 205. From local boundary arcs choose a finite disjoint
family of simple closed paths with the prescribed total winding. -/
theorem p205_l55 {U : Set ℂ} (bounded : Bornology.IsBounded U)
    (regular : PiecewiseRegularBoundary U) :
    ∃ Γ : Cycle, (∀ j, SimplePath (Γ.path j)) ∧
      Pairwise (fun i j => Disjoint (Trace (Γ.path i)) (Trace (Γ.path j))) ∧
      PositiveBoundary U Γ := by
  obtain ⟨E,finite,charts⟩ := BoundaryLoops.finiteAtlas bounded regular
  obtain ⟨Γ,simple,apart,trace⟩ := BoundaryLoops.components (frontier U) finite charts
  have loops : BoundaryLoops.Loops U Γ := ⟨simple,apart,trace⟩
  choose P closed isSimple same jump using BoundaryLoops.orient loops regular bounded
  let Ω : Cycle := ⟨Γ.n,P,closed⟩
  have oriented : BoundaryLoops.Loops U Ω := by
    refine ⟨isSimple,?_,?_⟩
    · intro i j ne
      change Disjoint (Trace (P i)) (Trace (P j))
      rw [same,same]
      exact apart ne
    change (⋃ j, Trace (P j)) = frontier U
    simp only [same]
    exact trace
  exact ⟨Ω,isSimple,oriented.apart,BoundaryLoops.total oriented regular.1 bounded jump⟩

abbrev PositiveBoundaryDecomposition := @p205_l55

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB

import Kinsey.TopologyOfSurfaces.Chapter04.Rims

/-! Each circuit of exposed edges is filled with a cone. The result is a closed list of
triangles. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set
noncomputable section
open scoped Classical

/-- Triangles in the cyclic order of a periodic sequence form a cyclic star. -/
lemma star_of_sequence {I V : Type*} [DecidableEq V] {L : I → Finset V} {v : V} {k : ℕ} (k0 : 0 < k) (e : ℕ → I)
    (close : e k = e 0) (inj : ∀ s < k, ∀ t < k, e s = e t → s = t)
    (all : ∀ j, (∃ t < k, e t = j) ↔ v ∈ L j) (next : ∀ t < k, adjacent L (e t) (e (t+1))) :
    cyclicStar L v := by
  obtain ⟨k,rfl⟩ : ∃ r, k = r+1 := ⟨k-1,by omega⟩
  have whole : (List.range (k+1)).map e = e 0 :: (List.range k).map (fun t => e (t+1)) := by
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]; rfl
  refine ⟨e 0,(List.range k).map fun t => e (t+1),?_,fun j => ?_,?_⟩
  · rw [← whole]
    exact List.Nodup.map_on (fun s hs t ht => inj s (List.mem_range.mp hs) t (List.mem_range.mp ht))
      List.nodup_range
  · rw [← whole,← all]
    simp only [List.mem_map,List.mem_range]
  · have : e 0 :: ((List.range k).map (fun t => e (t+1)) ++ [e 0]) = (List.range (k+1+1)).map e := by
      rw [← List.cons_append,← whole,List.range_succ (n := k+1),List.map_append,List.map_singleton,close]
    rw [this,List.isChain_iff_getElem]
    intro t ht
    simp only [List.length_map,List.length_range] at ht
    simp only [List.getElem_map,List.getElem_range]
    exact next t (by omega)

variable {I V : Type*} {L : I → Finset V}

/-- The graph of the exposed edges. -/
def rimGraph (L : I → Finset V) : SimpleGraph V where
  Adj v w := v ≠ w ∧ BoundaryEdge L {v,w}
  symm := ⟨fun v w h => ⟨h.1.symm,by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun v h => h.1 rfl⟩

abbrev Rim (L : I → Finset V) := {e : Pair V // BoundaryEdge L e.val}

lemma Rim.some_end (e : Rim L) : ∃ v, v ∈ e.val.val :=
  Finset.card_pos.mp (by rw [e.val.property]; norm_num)

/-- The circuit of an exposed edge. -/
def circuit (e : Rim L) : (rimGraph L).ConnectedComponent :=
  (rimGraph L).connectedComponentMk e.some_end.choose

lemma circuit_at {e : Rim L} {v : V} (hv : v ∈ e.val.val) :
    (rimGraph L).connectedComponentMk v = circuit e := by
  have hw := e.some_end.choose_spec
  by_cases q : v = e.some_end.choose
  · exact congrArg _ q
  refine SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨q,?_⟩)
  have : ({v,e.some_end.choose} : Finset V) = e.val.val :=
    Finset.eq_of_subset_of_card_le (by intro x; simp only [Finset.mem_insert,Finset.mem_singleton]
                                       rintro (rfl | rfl) <;> assumption)
      (by rw [e.val.property,Finset.card_pair q])
  rw [this]; exact e.property

/-- The circuits that contain an edge. -/
abbrev Circuit (L : I → Finset V) := Set.range (circuit (L := L))

/-- The triangles together with a cone over every circuit. -/
def coned (L : I → Finset V) : I ⊕ Rim L → Finset (V ⊕ Circuit L)
  | .inl i => (L i).disjSum ∅
  | .inr e => e.val.val.disjSum {⟨circuit e,e,rfl⟩}

@[simp] lemma old_old {v : V} {i : I} : .inl v ∈ coned L (.inl i) ↔ v ∈ L i := by simp [coned]
@[simp] lemma old_new {v : V} {e : Rim L} : .inl v ∈ coned L (.inr e) ↔ v ∈ e.val.val := by
  simp [coned]
@[simp] lemma new_old {c : Circuit L} {i : I} : ¬ .inr c ∈ coned L (.inl i) := by simp [coned]
@[simp] lemma new_new {c : Circuit L} {e : Rim L} : .inr c ∈ coned L (.inr e) ↔ c.val = circuit e := by
  simp [coned,Subtype.ext_iff]

variable (three : ∀ i, (L i).card = 3) (unique : Function.Injective L)
  (edges : ∀ e : Finset V, e.card = 2 → (edgeStar L e).Nonempty →
    BoundaryEdge L e ∨ ∃ i j, i ≠ j ∧ edgeStar L e = {i,j})
  (stars : ∀ v, (incident L v).Nonempty → cyclicStar L v ∨ openStar L v)

include three edges stars in
lemma rim_star {v : V} {e : Rim L} (ve : v ∈ e.val.val) : openStar L v := by
  obtain ⟨k,hk⟩ := e.property.2
  have ek : e.val.val ⊆ L k := (Set.ext_iff.mp hk k).mpr rfl
  exact rim_open three edges (stars v ⟨k,ek ve⟩) e.property ve

include three edges stars in
lemma rim_two {v : V} {e : Rim L} (ve : v ∈ e.val.val) : ∃ a b : Rim L, a ≠ b ∧ v ∈ a.val.val ∧
    v ∈ b.val.val ∧ ∀ d : Rim L, v ∈ d.val.val → d = a ∨ d = b := by
  obtain ⟨a,b,ab,ha,va,hb,vb,only⟩ := open_two three edges (rim_star three edges stars ve)
  refine ⟨⟨a,ha⟩,⟨b,hb⟩,fun q => ab (congrArg Subtype.val q),va,vb,fun d hd => ?_⟩
  exact (only d.val d.property hd).imp (fun q => Subtype.ext q) (fun q => Subtype.ext q)

include three edges stars in
lemma rim_cycles : (rimGraph L).IsCycles := by
  rintro v ⟨w,vw,hw⟩
  have at_e {x} (h : v ≠ x ∧ BoundaryEdge L {v,x}) :
      v ∈ (⟨⟨{v,x},Finset.card_pair h.1⟩,h.2⟩ : Rim L).val.val := by simp
  obtain ⟨a,b,ab,va,vb,only⟩ := rim_two three edges stars (at_e ⟨vw,hw⟩)
  obtain ⟨x,xv,ea⟩ := pair_at va
  obtain ⟨y,yv,eb⟩ := pair_at vb
  refine Set.ncard_eq_two.mpr ⟨x,y,?_,?_⟩
  · rintro rfl
    exact ab (Subtype.ext (Subtype.ext (ea.trans eb.symm)))
  ext z
  simp only [SimpleGraph.mem_neighborSet,mem_insert_iff,mem_singleton_iff]
  constructor
  · intro h
    have vz : v ≠ z := h.1
    rcases only _ (at_e h) with q | q
    · have : ({v,z} : Finset V) = {v,x} := (congrArg (fun r : Rim L => r.val.val) q).trans ea
      have : z ∈ ({v,x} : Finset V) := this ▸ by simp
      simp [vz.symm] at this; exact .inl this
    · have : ({v,z} : Finset V) = {v,y} := (congrArg (fun r : Rim L => r.val.val) q).trans eb
      have : z ∈ ({v,y} : Finset V) := this ▸ by simp
      simp [vz.symm] at this; exact .inr this
  · rintro (rfl | rfl)
    · exact ⟨xv.symm,ea ▸ a.property⟩
    · exact ⟨yv.symm,eb ▸ b.property⟩

include three in
lemma coned_three (j) : (coned L j).card = 3 := by
  rcases j with i | e
  · simp [coned,three]
  · simp [coned,e.val.property]

include unique in
lemma coned_unique : Function.Injective (coned L) := by
  have key {i j} (h : coned L i = coned L j) (x) : x ∈ coned L i ↔ x ∈ coned L j := by rw [h]
  rintro (i | e) (j | d) h
  · refine congrArg _ (unique (Finset.ext fun v => ?_))
    simpa using key h (.inl v)
  · have := key h (.inr ⟨circuit d,d,rfl⟩)
    simp at this
  · have := key h (.inr ⟨circuit e,e,rfl⟩)
    simp at this
  · refine congrArg _ (Subtype.ext (Subtype.ext (Finset.ext fun v => ?_)))
    simpa using key h (.inl v)

include three edges stars in
lemma coned_edges (s : Finset (V ⊕ Circuit L)) (hs : s.card = 2)
    (ne : (edgeStar (coned L) s).Nonempty) : ∃ i j, i ≠ j ∧ edgeStar (coned L) s = {i,j} := by
  obtain ⟨j,hj⟩ := ne
  by_cases cone : ∃ c, Sum.inr c ∈ s
  · obtain ⟨c,hc⟩ := cone
    obtain ⟨y,yc,rfl⟩ : ∃ y ≠ Sum.inr c, s = {.inr c,y} := by
      obtain ⟨p,q,pq,rfl⟩ := Finset.card_eq_two.mp hs
      rcases Finset.mem_insert.mp hc with h | h
      · exact ⟨q,h ▸ pq.symm,by rw [h]⟩
      · rw [Finset.mem_singleton] at h
        exact ⟨p,h ▸ pq,by rw [h,Finset.pair_comm]⟩
    clear hc
    have hc : Sum.inr c ∈ coned L j := hj (by simp)
    have hy : y ∈ coned L j := hj (by simp)
    rcases j with i | e
    · exact absurd hc new_old
    rcases y with v | d
    swap
    · rw [new_new] at hc hy
      exact absurd (congrArg Sum.inr (Subtype.ext (hy.trans hc.symm))) yc
    rw [old_new] at hy
    rw [new_new] at hc
    obtain ⟨a,b,ab,va,vb,only⟩ := rim_two three edges stars hy
    refine ⟨.inr a,.inr b,fun q => ab (Sum.inr.inj q),?_⟩
    ext x
    simp only [edgeStar,mem_setOf_eq,Finset.insert_subset_iff,Finset.singleton_subset_iff,
      mem_insert_iff,mem_singleton_iff]
    rcases x with i | x
    · simp
    · rw [new_new,old_new,Sum.inr.injEq,Sum.inr.injEq]
      constructor
      · exact fun h => only x h.2
      · rintro (rfl | rfl)
        · exact ⟨by rw [hc,← circuit_at hy,circuit_at va],va⟩
        · exact ⟨by rw [hc,← circuit_at hy,circuit_at vb],vb⟩
  · obtain ⟨t,rfl⟩ : ∃ t : Finset V, s = t.disjSum ∅ := by
      refine ⟨s.toLeft,Finset.ext fun x => ?_⟩
      rcases x with v | c
      · simp
      · simpa using fun h => cone ⟨c,h⟩
    have ht : t.card = 2 := by simpa using hs
    have sub (i : I) : t.disjSum ∅ ⊆ coned L (.inl i) ↔ t ⊆ L i := by
      constructor
      · intro h v hv
        exact old_old.mp (h (by simpa using hv))
      · rintro h (v | c) hv
        · exact old_old.mpr (h (by simpa using hv))
        · simp at hv
    have sub' (e : Rim L) : t.disjSum ∅ ⊆ coned L (.inr e) ↔ t = e.val.val := by
      constructor
      · intro h
        refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [ht,e.val.property])
        exact old_new.mp (h (by simpa using hv))
      · rintro rfl (v | c) hv
        · exact old_new.mpr (by simpa using hv)
        · simp at hv
    have some : (edgeStar L t).Nonempty := by
      rcases j with i | e
      · exact ⟨i,(sub i).mp hj⟩
      · obtain ⟨k,hk⟩ := e.property.2
        exact ⟨k,(sub' e).mp hj ▸ (Set.ext_iff.mp hk k).mpr rfl⟩
    have put (x : I ⊕ Rim L) : x ∈ edgeStar (coned L) (t.disjSum ∅) ↔
        (∃ i, x = .inl i ∧ i ∈ edgeStar L t) ∨ ∃ e, x = .inr e ∧ t = e.val.val := by
      rcases x with i | e
      · simpa [edgeStar] using sub i
      · simpa [edgeStar] using sub' e
    rcases edges t ht some with h | ⟨a,b,ab,h⟩
    · obtain ⟨k,hk⟩ := h.2
      refine ⟨.inl k,.inr ⟨⟨t,ht⟩,h⟩,by simp,?_⟩
      ext x
      rw [put,hk]
      rcases x with i | e
      · simp
      · simp only [mem_insert_iff,mem_singleton_iff,reduceCtorEq,false_and,exists_false,false_or,
          Sum.inr.injEq]
        exact ⟨fun ⟨a,q,w⟩ => q.trans (Subtype.ext (Subtype.ext w.symm)),
          fun q => ⟨e,rfl,(congrArg (fun r : Rim L => r.val.val) q).symm⟩⟩
    · refine ⟨.inl a,.inl b,fun q => ab (Sum.inl.inj q),?_⟩
      ext x
      rw [put,h]
      rcases x with i | e
      · simp
      · have : t ≠ e.val.val := by
          rintro rfl
          obtain ⟨_,k,hk⟩ := e.property
          have ha : a ∈ ({k} : Set I) := hk ▸ h ▸ by simp
          have hb : b ∈ ({k} : Set I) := hk ▸ h ▸ by simp
          exact ab (ha.trans hb.symm)
        simp [this]

lemma adjacent_old {i j : I} (h : adjacent L i j) : adjacent (coned L) (.inl i) (.inl j) := by
  have : coned L (.inl i) ∩ coned L (.inl j) = (L i ∩ L j).disjSum ∅ := by
    ext (v | c) <;> simp
  change (coned L (.inl i) ∩ coned L (.inl j)).card = 2
  rw [this,Finset.card_disjSum,Finset.card_empty]
  exact h

lemma adjacent_side {e : Rim L} {i : I} (h : e.val.val ⊆ L i) :
    adjacent (coned L) (.inl i) (.inr e) := by
  have : coned L (.inl i) ∩ coned L (.inr e) = e.val.val.disjSum ∅ := by
    ext (v | c)
    · simpa using @h v
    · simp
  change (coned L (.inl i) ∩ coned L (.inr e)).card = 2
  rw [this,Finset.card_disjSum,Finset.card_empty]
  exact e.val.property

lemma adjacent_cone {a b : Rim L} {v : V} (ab : a ≠ b) (ha : v ∈ a.val.val) (hb : v ∈ b.val.val) :
    adjacent (coned L) (.inr a) (.inr b) := by
  have cc : circuit a = circuit b := (circuit_at ha).symm.trans (circuit_at hb)
  have : coned L (.inr a) ∩ coned L (.inr b) = {.inl v,.inr ⟨circuit a,a,rfl⟩} := by
    ext (w | c)
    · simp only [Finset.mem_inter,old_new,Finset.mem_insert,Finset.mem_singleton,Sum.inl.injEq,
        reduceCtorEq,or_false]
      refine ⟨fun h => ?_,fun h => h ▸ ⟨ha,hb⟩⟩
      by_contra n
      have full (x : Rim L) (h1 : v ∈ x.val.val) (h2 : w ∈ x.val.val) : {v,w} = x.val.val :=
        Finset.eq_of_subset_of_card_le
          (by intro y; simp only [Finset.mem_insert,Finset.mem_singleton]
              rintro (rfl | rfl) <;> assumption)
          (by rw [x.val.property,Finset.card_pair (Ne.symm n)])
      exact ab (Subtype.ext (Subtype.ext ((full a ha h.1).symm.trans (full b hb h.2))))
    · simp [Subtype.ext_iff,cc]
  change (coned L (.inr a) ∩ coned L (.inr b)).card = 2
  rw [this]
  exact Finset.card_pair (by simp)

include three edges stars in
/-- The star of an old vertex closes up. -/
lemma coned_old {v : V} (h : (incident (coned L) (.inl v)).Nonempty) :
    cyclicStar (coned L) (.inl v) := by
  by_cases rim : ∃ e : Rim L, v ∈ e.val.val
  · obtain ⟨e,ve⟩ := rim
    obtain ⟨l,i,j,a,b,nodup,all,chain,first,last,ra,rb,ab⟩ := rim_star three edges stars ve
    let a' : Rim L := ⟨⟨a,ra.1.1⟩,ra.1⟩
    let b' : Rim L := ⟨⟨b,rb.1.1⟩,rb.1⟩
    have ne : a' ≠ b' := fun q => ab (congrArg (fun r : Rim L => r.val.val) q)
    have only (d : Rim L) (hd : v ∈ d.val.val) : d = a' ∨ d = b' := by
      obtain ⟨p,q,pq,vp,vq,o⟩ := rim_two three edges stars ve
      have h1 := o a' ra.2.1
      have h2 := o b' rb.2.1
      have h3 := o d hd
      grind
    obtain ⟨m,rfl⟩ : ∃ m, l = i :: m := by
      rcases l with _ | ⟨x,m⟩
      · simp at first
      · exact ⟨m,by rw [Option.some.inj first]⟩
    refine ⟨.inl i,m.map .inl ++ [.inr b',.inr a'],?_,fun x => ?_,?_⟩
    · have : (Sum.inl i :: (m.map .inl ++ [.inr b',.inr a']) : List (I ⊕ Rim L)) =
          (i :: m).map .inl ++ [.inr b',.inr a'] := by simp
      rw [this,List.nodup_append]
      refine ⟨nodup.map Sum.inl_injective,by simp [ne.symm],?_⟩
      intro x hx y hy q
      subst q
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      simp at hy
    · rcases x with x | x
      · rw [old_old,← all]; simp
      · rw [old_new]
        have : Sum.inr x ∈ (Sum.inl i :: (m.map .inl ++ [.inr b',.inr a']) : List (I ⊕ Rim L)) ↔
            x = b' ∨ x = a' := by simp
        rw [this]
        refine ⟨?_,fun h => (only x h).symm⟩
        rintro (rfl | rfl)
        · exact rb.2.1
        · exact ra.2.1
    · have : (Sum.inl i :: (m.map .inl ++ [.inr b',.inr a'] ++ [.inl i]) : List (I ⊕ Rim L)) =
          (i :: m).map .inl ++ [.inr b',.inr a',.inl i] := by simp
      rw [this,List.isChain_append]
      refine ⟨?_,?_,?_⟩
      · rw [List.isChain_map]
        exact chain.imp fun _ _ => adjacent_old
      · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]
        exact ⟨adjacent_cone ne.symm rb.2.1 ra.2.1,
          (adjacent_comm _ _ _).mp (adjacent_side (e := a') ra.2.2)⟩
      · intro x hx y hy
        rw [List.getLast?_map,last] at hx
        simp only [Option.map_some,Option.mem_def,Option.some.injEq,List.head?_cons] at hx hy
        subst hx hy
        exact adjacent_side (e := b') rb.2.2
  · have old : (incident L v).Nonempty := by
      obtain ⟨i | e,h⟩ := h
      · exact ⟨i,old_old.mp h⟩
      · exact absurd ⟨e,old_new.mp h⟩ rim
    rcases stars v old with ⟨i,l,nodup,all,chain⟩ | ⟨_,_,_,a,_,_,_,_,_,_,ra,_⟩
    swap
    · exact absurd ⟨⟨⟨a,ra.1.1⟩,ra.1⟩,ra.2.1⟩ rim
    refine ⟨.inl i,l.map .inl,?_,fun x => ?_,?_⟩
    · rw [← List.map_cons]; exact nodup.map Sum.inl_injective
    · rcases x with x | x
      · rw [old_old,← all]; simp
      · rw [old_new]
        simpa using fun h => rim ⟨x,h⟩
    · have : (Sum.inl i :: (l.map .inl ++ [.inl i]) : List (I ⊕ Rim L)) =
          (i :: (l ++ [i])).map .inl := by simp
      rw [this,List.isChain_map]
      exact chain.imp fun _ _ => adjacent_old

include three edges stars in
/-- The cones over one circuit close up around its new vertex. -/
lemma coned_new [Finite V] (c : Circuit L) : cyclicStar (coned L) (.inr c) := by
  have := Fintype.ofFinite V
  obtain ⟨c,e,rfl⟩ := c
  obtain ⟨v,ve⟩ := e.some_end
  have cycles := rim_cycles three edges stars
  have vc : v ∈ (circuit e).supp := circuit_at ve
  have near : ((rimGraph L).neighborSet v).Nonempty := by
    obtain ⟨y,yv,ea⟩ := pair_at ve
    exact ⟨y,yv.symm,ea ▸ e.property⟩
  obtain ⟨p,hp,verts⟩ := cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp vc near
  have len := hp.three_le_length
  have adj (t) (ht : t < p.length) : (rimGraph L).Adj (p.getVert t) (p.getVert (t+1)) :=
    p.adj_getVert_succ ht
  let g (t : ℕ) : V := p.getVert (t%p.length)
  have g0 : p.getVert p.length = p.getVert 0 := by simp
  have gs (t) (ht : t ≤ p.length) : g t = p.getVert t := by
    rcases ht.lt_or_eq with h | rfl
    · simp only [g,Nat.mod_eq_of_lt h]
    · simp only [g,Nat.mod_self,g0]
  have step (t) : (rimGraph L).Adj (g t) (g (t+1)) := by
    have h := adj (t%p.length) (Nat.mod_lt _ (by omega))
    have : g (t+1) = p.getVert (t%p.length+1) := by
      rw [← gs _ (Nat.mod_lt t (show 0 < p.length by omega))]
      change _ = p.getVert ((t%p.length+1)%p.length)
      rw [Nat.mod_add_mod]
    rw [this]; exact h
  have inj {s t} (h : g s = g t) : s%p.length = t%p.length := by
    have hs := Nat.mod_lt s (show 0 < p.length by omega)
    have ht := Nat.mod_lt t (show 0 < p.length by omega)
    exact hp.getVert_injOn' (by simp only [mem_setOf_eq]; omega) (by simp only [mem_setOf_eq]; omega) h
  let side (t : ℕ) : Rim L := ⟨⟨{g t,g (t+1)},Finset.card_pair (step t).1⟩,(step t).2⟩
  have l1 (t) : g t ∈ (side t).val.val := by simp [side]
  have l2 (t) : g (t+1) ∈ (side t).val.val := by simp [side]
  have g2 (t) : g (t+2) ≠ g t := fun h => by
    have := inj h
    have h1 := Nat.mod_lt t (show 0 < p.length by omega)
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show 2 < p.length by omega)] at this
    by_cases w : t%p.length+2 < p.length
    · rw [Nat.mod_eq_of_lt w] at this; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at this; omega
  have apart (t) : side t ≠ side (t+1) := fun h => by
    have m : g (t+2) ∈ (side t).val.val := h ▸ l2 (t+1)
    simp only [side,Finset.mem_insert,Finset.mem_singleton] at m
    exact m.elim (g2 t) (step (t+1)).1.symm
  refine star_of_sequence (k := p.length) (by omega) (fun t => Sum.inr (side t)) ?_ ?_ ?_
    fun t _ => adjacent_cone (apart t) (l2 t) (l1 (t+1))
  · refine congrArg Sum.inr (Subtype.ext (Subtype.ext ?_))
    change ({g p.length,g (p.length+1)} : Finset V) = {g 0,g (0+1)}
    have a : g p.length = g 0 := by simp [g]
    have b : g (p.length+1) = g (0+1) := by simp [g]
    rw [a,b]
  · intro s hs t ht h
    have q : ({g s,g (s+1)} : Finset V) = {g t,g (t+1)} :=
      congrArg (fun r : Rim L => r.val.val) (Sum.inr.inj h)
    have h1 : g s ∈ ({g t,g (t+1)} : Finset V) := q ▸ by simp
    have h2 : g (s+1) ∈ ({g t,g (t+1)} : Finset V) := q ▸ by simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1
    · simpa [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ht] using inj h1
    rcases h2 with h2 | h2
    · exfalso
      refine g2 t ?_
      rw [← h2]
      have := inj h1
      simp only [g]
      rw [show t+2 = t+1+1 by rfl,Nat.add_mod,← this,← Nat.add_mod]
    · exact absurd (h1.trans h2.symm) (step s).1
  · rintro (i | d)
    · simp
    · rw [new_new]
      constructor
      · rintro ⟨t,_,h⟩
        rw [← Sum.inr.inj h,← circuit_at (l1 t)]
        have : g t ∈ p.toSubgraph.verts := by
          rw [SimpleGraph.Walk.mem_verts_toSubgraph]; exact p.getVert_mem_support _
        rw [verts] at this
        exact this.symm
      · intro h
        obtain ⟨x,xd⟩ := d.some_end
        obtain ⟨y,yx,ed⟩ := pair_at xd
        have xc : x ∈ p.toSubgraph.verts := by
          rw [verts]; exact (circuit_at xd).trans h.symm
        have := (hp.adj_toSubgraph_iff_of_isCycles cycles xc y).mpr ⟨yx.symm,ed ▸ d.property⟩
        obtain ⟨t,q,ht⟩ := p.toSubgraph_adj_iff.mp this
        refine ⟨t,ht,congrArg Sum.inr (Subtype.ext (Subtype.ext ?_))⟩
        change ({g t,g (t+1)} : Finset V) = d.val.val
        rw [ed,gs t ht.le,gs (t+1) ht]
        rcases Sym2.eq_iff.mp q with ⟨a,b⟩ | ⟨a,b⟩
        · rw [a,b]
        · rw [a,b,Finset.pair_comm]

include three unique edges stars in
/-- Filling the circuits gives a list that closes up everywhere. -/
theorem coned_closed [Finite V] : ClosedSurfaceIncidence (coned L) := by
  refine ⟨coned_three three,coned_unique unique,coned_edges three edges stars,?_⟩
  rintro (v | c) h
  · exact coned_old three edges stars h
  · exact coned_new three edges stars c

end
end Kinsey.TopologyOfSurfaces.Chapter04

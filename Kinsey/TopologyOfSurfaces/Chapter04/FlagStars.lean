import Kinsey.TopologyOfSurfaces.Chapter04.Boundary

/-! Barycentric subdivision of a list of triangles whose edges lie in at most two triangles and
whose vertex stars are fans. The new list has the same properties, and no inner edge of it joins
two boundary vertices. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Function
noncomputable section
open scoped Classical

abbrev Pair (V : Type*) := {e : Finset V // e.card = 2}

/-- The chains vertex < edge < triangle of a list, named by `J`. -/
structure Flags {I V : Type*} (L : I → Finset V) (J : Type*) where
  v : J → V
  e : J → Pair V
  f : J → I
  mem : ∀ p, v p ∈ (e p).val
  sub : ∀ p, (e p).val ⊆ L (f p)
  find : ∀ (x : V) (a : Pair V) (i : I), x ∈ a.val → a.val ⊆ L i →
    ∃ p, v p = x ∧ e p = a ∧ f p = i
  same : ∀ p q, v p = v q → e p = e q → f p = f q → p = q

variable {I V J : Type*} {L : I → Finset V} (P : Flags L J)

def Flags.names (p : J) : Finset (NewPoint V (Pair V) I) :=
  {.inl (P.v p),.inr (.inl (P.e p)),.inr (.inr (P.f p))}

variable {P}

lemma Flags.at_v {p : J} {x : V} : .inl x ∈ P.names p ↔ P.v p = x := by
  simp [Flags.names,eq_comm]
lemma Flags.at_e {p : J} {x : Pair V} : .inr (.inl x) ∈ P.names p ↔ P.e p = x := by
  simp only [Flags.names,Finset.mem_insert,Finset.mem_singleton,reduceCtorEq,Sum.inr.injEq,
    Sum.inl.injEq,false_or,or_false,eq_comm]
lemma Flags.at_f {p : J} {x : I} : .inr (.inr x) ∈ P.names p ↔ P.f p = x := by
  simp [Flags.names,eq_comm]

lemma Flags.card (p : J) : (P.names p).card = 3 := by
  rw [Flags.names,Finset.card_insert_of_notMem (by simp),Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

lemma Flags.adj_v {p q : J} (e : P.e p = P.e q) (f : P.f p = P.f q) (v : P.v p ≠ P.v q) :
    adjacent P.names p q := by
  have : P.names p ∩ P.names q = {.inr (.inl (P.e p)),.inr (.inr (P.f p))} := by
    ext x
    rcases x with x | x | x <;>
      simp only [Finset.mem_inter,Flags.at_v,Flags.at_e,Flags.at_f] <;> grind
  rw [adjacent,this,Finset.card_pair (by simp)]

lemma Flags.adj_e {p q : J} (v : P.v p = P.v q) (f : P.f p = P.f q) (e : P.e p ≠ P.e q) :
    adjacent P.names p q := by
  have : P.names p ∩ P.names q = {.inl (P.v p),.inr (.inr (P.f p))} := by
    ext x
    rcases x with x | x | x <;>
      simp only [Finset.mem_inter,Flags.at_v,Flags.at_e,Flags.at_f] <;> grind
  rw [adjacent,this,Finset.card_pair (by simp)]

lemma Flags.adj_f {p q : J} (v : P.v p = P.v q) (e : P.e p = P.e q) (f : P.f p ≠ P.f q) :
    adjacent P.names p q := by
  have : P.names p ∩ P.names q = {.inl (P.v p),.inr (.inl (P.e p))} := by
    ext x
    rcases x with x | x | x <;>
      simp only [Finset.mem_inter,Flags.at_v,Flags.at_e,Flags.at_f] <;> grind
  rw [adjacent,this,Finset.card_pair (by simp)]

/-- An edge of the subdivision leaves out one of the three names of a flag. -/
lemma Flags.shape {p : J} {s : Finset (NewPoint V (Pair V) I)} (c : s.card = 2)
    (h : s ⊆ P.names p) : s = {.inl (P.v p),.inr (.inl (P.e p))} ∨
      s = {.inl (P.v p),.inr (.inr (P.f p))} ∨
      s = {.inr (.inl (P.e p)),.inr (.inr (P.f p))} := by
  have d : (P.names p \ s).card = 1 := by rw [Finset.card_sdiff_of_subset h,P.card,c]
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp d
  have hs : s = P.names p \ {x} := by rw [← hx,Finset.sdiff_sdiff_eq_self h]
  have m : x ∈ P.names p := (Finset.mem_sdiff.mp (hx.ge (Finset.mem_singleton_self x))).1
  rw [hs]
  rcases x with x | x | x
  · rw [P.at_v] at m
    refine .inr (.inr ?_)
    ext y; simp [Flags.names,← m]; grind
  · rw [P.at_e] at m
    refine .inr (.inl ?_)
    ext y; simp [Flags.names,← m]; grind
  · rw [P.at_f] at m
    refine .inl ?_
    ext y; simp [Flags.names,← m]; grind

lemma pair_at {a : Pair V} {x : V} (h : x ∈ a.val) : ∃ y ≠ x, a.val = {x,y} := by
  obtain ⟨y,z,n,e⟩ := Finset.card_eq_two.mp a.property
  rw [e] at h ⊢
  rcases Finset.mem_insert.mp h with rfl | h
  · exact ⟨z,n.symm,rfl⟩
  · rw [Finset.mem_singleton] at h
    subst h
    exact ⟨y,n,Finset.pair_comm _ _⟩

lemma third (three : ∀ i, (L i).card = 3) {a : Pair V} {i : I} {x y : V} (e : a.val = {x,y})
    (h : a.val ⊆ L i) : ∃ z, z ≠ x ∧ z ≠ y ∧ L i = {x,y,z} := by
  have d : (L i \ a.val).card = 1 := by rw [Finset.card_sdiff_of_subset h,three,a.property]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp d
  have m := Finset.mem_sdiff.mp (hz.ge (Finset.mem_singleton_self z))
  have u : L i = a.val ∪ {z} := by rw [← hz,Finset.union_sdiff_of_subset h]
  have n : z ∉ ({x,y} : Finset V) := e ▸ m.2
  refine ⟨z,fun h => n (by simp [h]),fun h => n (by simp [h]),?_⟩
  rw [u,e]
  ext t; simp [or_assoc]

/-- Each corner of a triangle is on two of its edges. -/
lemma other_edge (three : ∀ i, (L i).card = 3) {a : Pair V} {i : I} {x : V} (hx : x ∈ a.val)
    (h : a.val ⊆ L i) : ∃ b : Pair V, b ≠ a ∧ x ∈ b.val ∧ b.val ⊆ L i ∧
      ∀ d : Pair V, x ∈ d.val → d.val ⊆ L i → d = a ∨ d = b := by
  obtain ⟨y,ny,ea⟩ := pair_at hx
  obtain ⟨z,zx,zy,el⟩ := third three ea h
  refine ⟨⟨{x,z},Finset.card_pair zx.symm⟩,?_,by simp,?_,?_⟩
  · intro e
    have : z ∈ a.val := e ▸ by simp
    rw [ea] at this
    simp [zx,zy] at this
  · rw [el]; intro t; simp; grind
  · intro d hd hs
    obtain ⟨t,nt,ed⟩ := pair_at hd
    have : t ∈ L i := hs (by rw [ed]; simp)
    rw [el] at this
    simp [nt] at this
    rcases this with rfl | rfl
    · exact .inl (Subtype.ext (ed.trans ea.symm))
    · exact .inr (Subtype.ext ed)

lemma shared {i j : I} {c a : Pair V} (e : c.val = L i ∩ L j) (hi : a.val ⊆ L i)
    (hj : a.val ⊆ L j) : a = c :=
  Subtype.ext (Finset.eq_of_subset_of_card_le (e.symm ▸ Finset.subset_inter hi hj)
    (c.property.trans a.property.symm).le)

variable (three : ∀ i, (L i).card = 3)
  (edges : ∀ e : Finset V, e.card = 2 → (edgeStar L e).Nonempty →
    BoundaryEdge L e ∨ ∃ i j, i ≠ j ∧ edgeStar L e = {i,j})

include edges in
lemma two_only {a : Pair V} {i j k : I} (hi : a.val ⊆ L i) (hj : a.val ⊆ L j) (hk : a.val ⊆ L k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : False := by
  have hi' : i ∈ edgeStar L a.val := hi
  have hj' : j ∈ edgeStar L a.val := hj
  have hk' : k ∈ edgeStar L a.val := hk
  rcases edges a.val a.property ⟨i,hi⟩ with ⟨_,x,hx⟩ | ⟨x,y,_,hx⟩ <;>
    rw [hx] at hi' hj' hk' <;> simp at hi' hj' hk' <;> grind

include three in
/-- An edge of the subdivision ending at the center of a triangle is in two new triangles. -/
lemma Flags.inner {p : J} {s : Finset (NewPoint V (Pair V) I)} (c : s.card = 2)
    (h : s ⊆ P.names p) {i : I} (hi : .inr (.inr i) ∈ s) :
    ∃ q, p ≠ q ∧ edgeStar P.names s = {p,q} := by
  rcases P.shape c h with rfl | rfl | rfl
  · simp at hi
  · obtain ⟨b,nb,xb,bs,all⟩ := other_edge three (P.mem p) (P.sub p)
    obtain ⟨q,qv,qe,qf⟩ := P.find _ b _ xb bs
    refine ⟨q,fun e => nb (by rw [← qe,e]),Set.ext fun k => ?_⟩
    simp only [edgeStar,Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_setOf_eq,
      Flags.at_v,Flags.at_f,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨kv,kf⟩
      rcases all (P.e k) (kv ▸ P.mem k) (kf ▸ P.sub k) with e | e
      · exact .inl (P.same _ _ kv e kf)
      · exact .inr (P.same _ _ (kv.trans qv.symm) (e.trans qe.symm) (kf.trans qf.symm))
    · rintro (rfl | rfl)
      exacts [⟨rfl,rfl⟩,⟨qv,qf⟩]
  · obtain ⟨y,ny,e⟩ := pair_at (P.mem p)
    obtain ⟨q,qv,qe,qf⟩ := P.find y (P.e p) _ (by rw [e]; simp) (P.sub p)
    refine ⟨q,fun e => ny (by rw [← qv,e]),Set.ext fun k => ?_⟩
    simp only [edgeStar,Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_setOf_eq,
      Flags.at_e,Flags.at_f,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨ke,kf⟩
      have m := P.mem k
      rw [ke,e] at m
      simp at m
      rcases m with m | m
      · exact .inl (P.same _ _ m ke kf)
      · exact .inr (P.same _ _ (m.trans qv.symm) (ke.trans qe.symm) (kf.trans qf.symm))
    · rintro (rfl | rfl)
      exacts [⟨rfl,rfl⟩,⟨qe,qf⟩]

/-- Half of an old edge lies in as many new triangles as the old edge in old ones. -/
lemma Flags.half_rim {p : J} (h : edgeStar L (P.e p).val = {P.f p}) :
    BoundaryEdge P.names {.inl (P.v p),.inr (.inl (P.e p))} := by
  refine ⟨Finset.card_pair (by simp),p,Set.ext fun k => ?_⟩
  simp only [edgeStar,Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_setOf_eq,
    Flags.at_v,Flags.at_e,Set.mem_singleton_iff]
  constructor
  · rintro ⟨kv,ke⟩
    have : P.f k ∈ edgeStar L (P.e p).val := ke ▸ P.sub k
    rw [h] at this
    exact P.same _ _ kv ke this
  · rintro rfl; exact ⟨rfl,rfl⟩

include three edges in
theorem Flags.new_edges (s : Finset (NewPoint V (Pair V) I)) (c : s.card = 2)
    (h : (edgeStar P.names s).Nonempty) :
    BoundaryEdge P.names s ∨ ∃ i j, i ≠ j ∧ edgeStar P.names s = {i,j} := by
  obtain ⟨p,hp⟩ := h
  have hp' : s ⊆ P.names p := hp
  have inner {i} (hi : .inr (.inr i) ∈ s) : ∃ i j, i ≠ j ∧ edgeStar P.names s = {i,j} := by
    obtain ⟨q,n,e⟩ := P.inner three c hp' hi
    exact ⟨p,q,n,e⟩
  rcases P.shape c hp' with e | e | e
  · have m : P.f p ∈ edgeStar L (P.e p).val := P.sub p
    rcases edges _ (P.e p).property ⟨_,m⟩ with ⟨_,i,hi⟩ | ⟨i,j,ij,hi⟩
    · rw [hi] at m
      left
      rw [e]
      exact P.half_rim (hi.trans (by rw [show P.f p = i from m]))
    · right
      have both (k) : (P.e p).val ⊆ L k ↔ k = i ∨ k = j := Set.ext_iff.mp hi k
      obtain ⟨a,av,ae,af⟩ := P.find _ _ i (P.mem p) ((both i).mpr (.inl rfl))
      obtain ⟨b,bv,be,bf⟩ := P.find _ _ j (P.mem p) ((both j).mpr (.inr rfl))
      refine ⟨a,b,fun h => ij (by rw [← af,← bf,h]),Set.ext fun k => ?_⟩
      rw [e]
      simp only [edgeStar,Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_setOf_eq,
        Flags.at_v,Flags.at_e,Set.mem_insert_iff,Set.mem_singleton_iff]
      constructor
      · rintro ⟨kv,ke⟩
        rcases (both (P.f k)).mp (ke ▸ P.sub k) with h | h
        · exact .inl (P.same _ _ (kv.trans av.symm) (ke.trans ae.symm) (h.trans af.symm))
        · exact .inr (P.same _ _ (kv.trans bv.symm) (ke.trans be.symm) (h.trans bf.symm))
      · rintro (rfl | rfl)
        exacts [⟨av,ae⟩,⟨bv,be⟩]
  · exact .inr (inner (i := P.f p) (by rw [e]; simp))
  · exact .inr (inner (i := P.f p) (by rw [e]; simp))

include three in
lemma Flags.rim_shape {s : Finset (NewPoint V (Pair V) I)} (h : BoundaryEdge P.names s) :
    ∃ q, edgeStar P.names s = {q} ∧ s = {.inl (P.v q),.inr (.inl (P.e q))} := by
  obtain ⟨c,q,hq⟩ := h
  have hs : s ⊆ P.names q := hq.ge (mem_singleton q)
  refine ⟨q,hq,?_⟩
  have no {i} (hi : .inr (.inr i) ∈ s) : False := by
    obtain ⟨r,n,e⟩ := P.inner three c hs hi
    have : r ∈ edgeStar P.names s := e ▸ by simp
    rw [hq] at this
    exact n this.symm
  rcases P.shape c hs with e | e | e
  · exact e
  · exact (no (i := P.f q) (by rw [e]; simp)).elim
  · exact (no (i := P.f q) (by rw [e]; simp)).elim

include three in
theorem Flags.new_chords : noChord P.names := by
  rintro s c ⟨p,hp⟩ rim
  have hp' : s ⊆ P.names p := hp
  have no {i} (hi : .inr (.inr i) ∈ s) : False := by
    obtain ⟨t,ht,m⟩ := rim _ hi
    obtain ⟨q,_,e⟩ := P.rim_shape three ht
    rw [e] at m
    simp at m
  rcases P.shape c hp' with e | e | e
  · obtain ⟨t,ht,m⟩ := rim (.inr (.inl (P.e p))) (by rw [e]; simp)
    obtain ⟨q,hq,e'⟩ := P.rim_shape three ht
    have pq : P.e p = P.e q := by rw [e'] at m; simpa using m
    have face (k) (hk : P.e k = P.e q) : P.f k = P.f q := by
      obtain ⟨r,rv,re,rf⟩ := P.find _ _ (P.f k) (P.mem q) (hk ▸ P.sub k)
      have : r ∈ edgeStar P.names t := by
        change t ⊆ _
        rw [e']
        simp [Finset.insert_subset_iff,Flags.at_v,Flags.at_e,rv,re]
      rw [hq] at this
      rw [← rf,show r = q from this]
    refine ⟨c,p,Set.ext fun k => ?_⟩
    rw [e]
    simp only [edgeStar,Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_setOf_eq,
      Flags.at_v,Flags.at_e,Set.mem_singleton_iff]
    constructor
    · rintro ⟨kv,ke⟩
      exact P.same _ _ kv ke ((face k (ke.trans pq)).trans (face p pq).symm)
    · rintro rfl; exact ⟨rfl,rfl⟩
  · exact (no (i := P.f p) (by rw [e]; simp)).elim
  · exact (no (i := P.f p) (by rw [e]; simp)).elim

include three in
/-- The six new triangles around the center of an old one. -/
lemma Flags.center {i : I} (h : (incident P.names (.inr (.inr i))).Nonempty) :
    cyclicStar P.names (.inr (.inr i)) := by
  obtain ⟨p,hp⟩ := h
  have pi : P.f p = i := P.at_f.mp hp
  obtain ⟨y,ny,ea⟩ := pair_at (P.mem p)
  have sub := P.sub p
  rw [pi] at sub
  obtain ⟨z,zx,zy,el⟩ := third three ea sub
  generalize P.v p = x at *
  generalize P.e p = a at *
  let b : Pair V := ⟨{y,z},Finset.card_pair zy.symm⟩
  let c : Pair V := ⟨{x,z},Finset.card_pair zx.symm⟩
  have bs : b.val ⊆ L i := by rw [el]; intro t; simp [b]; grind
  have cs : c.val ⊆ L i := by rw [el]; intro t; simp [c]; grind
  have ab : a ≠ b := fun e => by
    have : x ∈ b.val := e ▸ (by rw [ea]; simp)
    simp [b,ny.symm,zx.symm] at this
  have bc : b ≠ c := fun e => by
    have : y ∈ c.val := e ▸ (by simp [b])
    simp [c,ny,zy.symm] at this
  have ac : a ≠ c := fun e => by
    have : y ∈ c.val := e ▸ (by rw [ea]; simp)
    simp [c,ny,zy.symm] at this
  obtain ⟨p1,v1,e1,f1⟩ := P.find x a i (by rw [ea]; simp) sub
  obtain ⟨p2,v2,e2,f2⟩ := P.find y a i (by rw [ea]; simp) sub
  obtain ⟨p3,v3,e3,f3⟩ := P.find y b i (by simp [b]) bs
  obtain ⟨p4,v4,e4,f4⟩ := P.find z b i (by simp [b]) bs
  obtain ⟨p5,v5,e5,f5⟩ := P.find z c i (by simp [c]) cs
  obtain ⟨p6,v6,e6,f6⟩ := P.find x c i (by simp [c]) cs
  refine ⟨p1,[p2,p3,p4,p5,p6],?_,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true,
      List.nodup_nil,and_true]
    refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩ <;>
      (rintro rfl; grind)
  · intro k
    rw [P.at_f]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
    · intro kf
      obtain ⟨t,nt,et⟩ := pair_at (P.mem k)
      have ks := P.sub k
      have tl : t ∈ L i := kf ▸ ks (by rw [et]; simp)
      have vl : P.v k ∈ L i := kf ▸ ks (P.mem k)
      rw [el] at tl vl
      have same {q : J} (hv : P.v k = P.v q) (he : P.e k = P.e q) (hf : P.f q = i) : k = q :=
        P.same _ _ hv he (kf.trans hf.symm)
      have name (d : Pair V) (h : ({P.v k,t} : Finset V) = d.val) : P.e k = d := Subtype.ext (et.trans h)
      simp only [Finset.mem_insert,Finset.mem_singleton] at tl vl
      rcases vl with hv | hv | hv <;> rcases tl with ht | ht | ht <;>
        first | exact absurd (ht.trans hv.symm) nt | skip
      · exact .inl (same (hv.trans v1.symm) ((name a (by rw [hv,ht,ea])).trans e1.symm) f1)
      · exact .inr (.inr (.inr (.inr (.inr
          (same (hv.trans v6.symm) ((name c (by rw [hv,ht])).trans e6.symm) f6)))))
      · exact .inr (.inl (same (hv.trans v2.symm)
          ((name a (by rw [hv,ht,ea,Finset.pair_comm])).trans e2.symm) f2))
      · exact .inr (.inr (.inl (same (hv.trans v3.symm) ((name b (by rw [hv,ht])).trans e3.symm) f3)))
      · exact .inr (.inr (.inr (.inr (.inl (same (hv.trans v5.symm)
          ((name c (by rw [hv,ht,Finset.pair_comm])).trans e5.symm) f5)))))
      · exact .inr (.inr (.inr (.inl (same (hv.trans v4.symm)
          ((name b (by rw [hv,ht,Finset.pair_comm])).trans e4.symm) f4))))
  · simp only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true]
    refine ⟨P.adj_v ?_ ?_ ?_,P.adj_e ?_ ?_ ?_,P.adj_v ?_ ?_ ?_,P.adj_e ?_ ?_ ?_,P.adj_v ?_ ?_ ?_,
      P.adj_e ?_ ?_ ?_⟩ <;> simp only [v1,v2,v3,v4,v5,v6,e1,e2,e3,e4,e5,e6,f1,f2,f3,f4,f5,f6]
    exacts [ny.symm,ab,zy.symm,bc,zx,ac.symm]

lemma Flags.half_end {p : J} (h : edgeStar L (P.e p).val = {P.f p}) :
    rimEnd P.names (.inl (P.v p)) p {.inl (P.v p),.inr (.inl (P.e p))} ∧
    rimEnd P.names (.inr (.inl (P.e p))) p {.inl (P.v p),.inr (.inl (P.e p))} := by
  have s : ({.inl (P.v p),.inr (.inl (P.e p))} : Finset (NewPoint V (Pair V) I)) ⊆ P.names p := by
    simp [Finset.insert_subset_iff,Flags.at_v,Flags.at_e]
  exact ⟨⟨P.half_rim h,by simp,s⟩,P.half_rim h,by simp,s⟩

include edges in
/-- The two or four new triangles around the midpoint of an old edge. -/
lemma Flags.midpoint {a : Pair V} (h : (incident P.names (.inr (.inl a))).Nonempty) :
    cyclicStar P.names (.inr (.inl a)) ∨ openStar P.names (.inr (.inl a)) := by
  obtain ⟨p,hp⟩ := h
  have pa : P.e p = a := P.at_e.mp hp
  subst pa
  obtain ⟨y,ny,ea⟩ := pair_at (P.mem p)
  have ends (k : J) (hk : P.e k = P.e p) : P.v k = P.v p ∨ P.v k = y := by
    have := P.mem k
    rw [hk,ea] at this
    simpa using this
  have hy : y ∈ (P.e p).val := by rw [ea]; simp
  rcases edges _ (P.e p).property ⟨_,P.sub p⟩ with ⟨_,i,hi⟩ | ⟨i,j,ij,hi⟩
  · have only (k) (hk : P.e k = P.e p) : P.f k = P.f p := by
      have a : P.f k ∈ edgeStar L (P.e p).val := hk ▸ P.sub k
      have b : P.f p ∈ edgeStar L (P.e p).val := P.sub p
      rw [hi] at a b
      exact (show P.f k = i from a).trans (show P.f p = i from b).symm
    obtain ⟨q,qv,qe,qf⟩ := P.find y _ _ hy (P.sub p)
    have hp' : edgeStar L (P.e p).val = {P.f p} := by
      have b : P.f p ∈ edgeStar L (P.e p).val := P.sub p
      rw [hi] at b ⊢
      rw [show P.f p = i from b]
    have rp := (P.half_end hp').2
    have rq := (P.half_end (p := q) (by rw [qe,qf]; exact hp')).2
    rw [qe] at rq
    refine .inr ⟨[p,q],p,q,_,_,?_,fun k => ?_,?_,rfl,rfl,rp,rq,?_⟩
    · simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,
        List.nodup_nil,and_true]
      rintro rfl
      exact ny qv.symm
    · rw [P.at_e]
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro (rfl | rfl)
        exacts [rfl,qe]
      · intro hk
        rcases ends k hk with h | h
        · exact .inl (P.same _ _ h hk (only k hk))
        · exact .inr (P.same _ _ (h.trans qv.symm) (hk.trans qe.symm) ((only k hk).trans qf.symm))
    · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact P.adj_v qe.symm qf.symm (by rw [qv]; exact ny.symm)
    · intro e
      have : (.inl (P.v p) : NewPoint V (Pair V) I) ∈
          ({.inl (P.v q),.inr (.inl (P.e p))} : Finset _) := e ▸ by simp
      simp [qv,ny.symm] at this
  · have both (k) : (P.e p).val ⊆ L k ↔ k = i ∨ k = j := Set.ext_iff.mp hi k
    have si := (both i).mpr (.inl rfl)
    have sj := (both j).mpr (.inr rfl)
    obtain ⟨p1,v1,e1,f1⟩ := P.find _ _ i (P.mem p) si
    obtain ⟨p2,v2,e2,f2⟩ := P.find y _ i hy si
    obtain ⟨p3,v3,e3,f3⟩ := P.find y _ j hy sj
    obtain ⟨p4,v4,e4,f4⟩ := P.find _ _ j (P.mem p) sj
    refine .inl ⟨p1,[p2,p3,p4],?_,fun k => ?_,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true,
        List.nodup_nil,and_true]
      refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> (rintro rfl; grind)
    · rw [P.at_e]
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> assumption
      · intro hk
        have hf := (both (P.f k)).mp (hk ▸ P.sub k)
        have same {q : J} (hv : P.v k = P.v q) (he : P.e q = P.e p) (hf : P.f k = P.f q) : k = q :=
          P.same _ _ hv (hk.trans he.symm) hf
        rcases ends k hk with h | h <;> rcases hf with g | g
        · exact .inl (same (h.trans v1.symm) e1 (g.trans f1.symm))
        · exact .inr (.inr (.inr (same (h.trans v4.symm) e4 (g.trans f4.symm))))
        · exact .inr (.inl (same (h.trans v2.symm) e2 (g.trans f2.symm)))
        · exact .inr (.inr (.inl (same (h.trans v3.symm) e3 (g.trans f3.symm))))
    · simp only [List.cons_append,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true]
      refine ⟨P.adj_v ?_ ?_ ?_,P.adj_f ?_ ?_ ?_,P.adj_v ?_ ?_ ?_,P.adj_f ?_ ?_ ?_⟩ <;>
        simp only [v1,v2,v3,v4,e1,e2,e3,e4,f1,f2,f3,f4]
      exacts [ny.symm,ij,ny,ij.symm]

include three edges in
/-- Following a fan of old triangles around a vertex passes through its new triangles. -/
lemma Flags.thread {x : V} (l : List I) : ∀ (i : I) (a : Pair V), (i :: l).Nodup →
    (∀ j ∈ i :: l, x ∈ L j) → (i :: l).IsChain (adjacent L) → x ∈ a.val → a.val ⊆ L i →
    (∀ j ∈ l.head?, ¬ a.val ⊆ L j) →
    ∃ (m : List J) (p q : J) (j : I), m.Nodup ∧ (∀ k, k ∈ m ↔ P.v k = x ∧ P.f k ∈ i :: l) ∧
      m.IsChain (adjacent P.names) ∧ m.head? = some p ∧ m.getLast? = some q ∧
      (i :: l).getLast? = some j ∧ P.v p = x ∧ P.e p = a ∧ P.f p = i ∧
      P.v q = x ∧ P.f q = j ∧ 1 < m.length ∧
      ∀ d : Pair V, x ∈ d.val → d.val ⊆ L j → d ≠ P.e q → (l = [] ∧ d = a) ∨
        ∃ k ∈ i :: l, k ≠ j ∧ d.val ⊆ L k ∧ (2 ≤ l.length → k ≠ i) := by
  induction l with
  | nil =>
    intro i a _ _ _ hx hs _
    obtain ⟨b,nb,xb,bs,all⟩ := other_edge three hx hs
    obtain ⟨p,pv,pe,pf⟩ := P.find x a i hx hs
    obtain ⟨q,qv,qe,qf⟩ := P.find x b i xb bs
    refine ⟨[p,q],p,q,i,?_,fun k => ?_,?_,rfl,rfl,rfl,pv,pe,pf,qv,qf,by simp,?_⟩
    · simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,not_false_eq_true,
        List.nodup_nil,and_true]
      rintro rfl
      exact nb (qe.symm.trans pe)
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro (rfl | rfl)
        exacts [⟨pv,pf⟩,⟨qv,qf⟩]
      · rintro ⟨kv,kf⟩
        rcases all (P.e k) (kv ▸ P.mem k) (kf ▸ P.sub k) with e | e
        · exact .inl (P.same _ _ (kv.trans pv.symm) (e.trans pe.symm) (kf.trans pf.symm))
        · exact .inr (P.same _ _ (kv.trans qv.symm) (e.trans qe.symm) (kf.trans qf.symm))
    · simp only [List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact P.adj_e (pv.trans qv.symm) (pf.trans qf.symm) (by rw [pe,qe]; exact nb.symm)
    · intro d hd ds n
      exact .inl ⟨rfl,(all d hd ds).resolve_right (qe ▸ n)⟩
  | cons j l ih =>
    intro i a nd mem ch hx hs away
    obtain ⟨adj,ch'⟩ := List.isChain_cons_cons.mp ch
    have nd' := (List.nodup_cons.mp nd)
    have ij : i ≠ j := fun e => nd'.1 (by simp [e])
    let c : Pair V := ⟨L i ∩ L j,adj⟩
    have xc : x ∈ c.val := Finset.mem_inter.mpr ⟨mem i (by simp),mem j (by simp)⟩
    have ci : c.val ⊆ L i := Finset.inter_subset_left
    have cj : c.val ⊆ L j := Finset.inter_subset_right
    have ca : c ≠ a := fun e => away j rfl (e ▸ cj)
    obtain ⟨b,nb,xb,bs,all⟩ := other_edge three hx hs
    have cb : c = b := (all c xc ci).resolve_left ca
    obtain ⟨m,p,q,t,mn,mm,mc,mh,ml,lt,pv,pe,pf,qv,qf,len,fin⟩ := ih j c nd'.2
      (fun k hk => mem k (List.mem_cons_of_mem _ hk)) ch' xc cj (by
        intro k hk ck
        have kl : k ∈ l := List.mem_of_mem_head? hk
        refine two_only edges ci cj ck ij ?_ ?_
        · rintro rfl; exact nd'.1 (List.mem_cons_of_mem _ kl)
        · rintro rfl; exact (List.nodup_cons.mp nd'.2).1 kl)
    obtain ⟨r,rv,re,rf⟩ := P.find x a i hx hs
    obtain ⟨s,sv,se,sf⟩ := P.find x c i xc ci
    have ti : t ≠ i := by
      rintro rfl
      exact nd'.1 (List.mem_of_getLast? lt)
    have out {k} (hk : P.f k = i) : k ∉ m := fun h => nd'.1 (hk ▸ ((mm k).mp h).2)
    have tail : ∃ m', m = p :: m' := by
      cases m with
      | nil => cases mh
      | cons y m' => exact ⟨m',by cases mh; rfl⟩
    obtain ⟨m',hm'⟩ := tail
    refine ⟨r :: s :: m,r,q,t,?_,fun k => ?_,?_,rfl,?_,?_,rv,re,rf,qv,qf,by simp,?_⟩
    · refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨out sf,mn⟩⟩
      simp only [List.mem_cons,not_or]
      refine ⟨?_,out rf⟩
      rintro rfl
      exact ca (se.symm.trans re)
    · rw [List.mem_cons,List.mem_cons,mm,List.mem_cons (b := i)]
      constructor
      · rintro (rfl | rfl | h)
        exacts [⟨rv,.inl rf⟩,⟨sv,.inl sf⟩,⟨h.1,.inr h.2⟩]
      · rintro ⟨kv,kf | kf⟩
        · rcases all (P.e k) (kv ▸ P.mem k) (kf ▸ P.sub k) with e | e
          · exact .inl (P.same _ _ (kv.trans rv.symm) (e.trans re.symm) (kf.trans rf.symm))
          · exact .inr (.inl (P.same _ _ (kv.trans sv.symm)
              (e.trans (cb.symm.trans se.symm)) (kf.trans sf.symm)))
        · exact .inr (.inr ⟨kv,kf⟩)
    · rw [hm'] at mc ⊢
      refine List.isChain_cons_cons.mpr ⟨P.adj_e (rv.trans sv.symm) (rf.trans sf.symm)
        (by rw [re,se]; exact ca.symm),List.isChain_cons_cons.mpr ⟨P.adj_f (sv.trans pv.symm)
        (se.trans pe.symm) (by rw [sf,pf]; exact ij),mc⟩⟩
    · rw [hm'] at ml ⊢
      simpa using ml
    · simpa using lt
    · intro d hd ds n
      right
      rcases fin d hd ds n with ⟨rfl,rfl⟩ | ⟨k,hk,kt,dk,_⟩
      · exact ⟨i,by simp,ti.symm,ci,by simp⟩
      · exact ⟨k,List.mem_cons_of_mem _ hk,kt,dk,fun _ => by rintro rfl; exact nd'.1 hk⟩

include three edges in
lemma Flags.open_vertex {x : V} (h : openStar L x) : openStar P.names (.inl x) := by
  obtain ⟨l,i,j,a,b,nd,mem,ch,hh,hl,⟨⟨ca,ia,ha⟩,xa,ai⟩,⟨⟨cb,jb,hb⟩,xb,bj⟩,ab⟩ := h
  cases l with
  | nil => cases hh
  | cons i' l =>
  cases hh
  have unique {e : Finset V} {u v w : I} (h : edgeStar L e = {u}) (hv : e ⊆ L v) (hw : e ⊆ L w) :
      v = w := by
    have h1 : v ∈ edgeStar L e := hv
    have h2 : w ∈ edgeStar L e := hw
    rw [h] at h1 h2
    exact h1.trans h2.symm
  obtain ⟨m,p,q,t,mn,mm,mc,mh,ml,lt,pv,pe,pf,qv,qf,_,fin⟩ := P.thread three edges l i ⟨a,ca⟩ nd
    (fun k hk => (mem k).mp hk) ch xa ai (by
      intro k hk ak
      have := unique ha ai ak
      subst this
      exact (List.nodup_cons.mp nd).1 (List.mem_of_mem_head? hk))
  have tj : t = j := Option.some.inj (lt.symm.trans hl)
  subst tj
  have qe : P.e q = ⟨b,cb⟩ := by
    by_contra n
    rcases fin ⟨b,cb⟩ xb bj (Ne.symm n) with ⟨_,e⟩ | ⟨k,_,kt,bk,_⟩
    · exact ab (congrArg Subtype.val e).symm
    · exact kt (unique hb bk bj)
  have single {e : Finset V} {u v : I} (h : edgeStar L e = {u}) (hv : e ⊆ L v) :
      edgeStar L e = {v} := by
    have h1 : v ∈ edgeStar L e := hv
    rw [h] at h1 ⊢
    rw [show v = u from h1]
  have rp := (P.half_end (p := p) (by rw [pe,pf]; exact single ha ai)).1
  have rq := (P.half_end (p := q) (by rw [qe,qf]; exact single hb bj)).1
  rw [pv,pe] at rp
  rw [qv,qe] at rq
  refine ⟨m,p,q,_,_,mn,fun k => ?_,mc,mh,ml,rp,rq,fun e => ?_⟩
  · rw [mm,P.at_v]
    refine ⟨fun h => h.1,fun h => ⟨h,(mem _).mpr (P.sub k (h ▸ P.mem k))⟩⟩
  · have : (.inr (.inl ⟨a,ca⟩) : NewPoint V (Pair V) I) ∈
        ({.inl x,.inr (.inl ⟨b,cb⟩)} : Finset _) := e ▸ by simp
    simp [ab] at this

include three edges in
/-- The new triangles around an old vertex. A star of only two triangles that share one edge
counts as a closed chain in Definition 4.16, but its vertex is on the boundary. -/
lemma Flags.closed_vertex {x : V} (h : cyclicStar L x) :
    cyclicStar P.names (.inl x) ∨ openStar P.names (.inl x) := by
  obtain ⟨i,l,nd,mem,ch⟩ := h
  have hi := (mem i).mp (by simp)
  match l with
  | [] =>
    have : adjacent L i i := by simpa using ch
    rw [adjacent,Finset.inter_self,three] at this
    omega
  | [j] =>
    right
    have ij : i ≠ j := by simpa using nd
    have hj := (mem j).mp (by simp)
    have adj : adjacent L i j := (List.isChain_cons_cons.mp ch).1
    let c : Pair V := ⟨L i ∩ L j,adj⟩
    have xc : x ∈ c.val := Finset.mem_inter.mpr ⟨hi,hj⟩
    obtain ⟨a,ac,xa,as,_⟩ := other_edge three xc (Finset.inter_subset_left : c.val ⊆ L i)
    obtain ⟨b,bc,xb,bs,_⟩ := other_edge three xc (Finset.inter_subset_right : c.val ⊆ L j)
    have rim {d : Pair V} {u w : I} (hd : d ≠ c) (xd : x ∈ d.val) (du : d.val ⊆ L u)
        (h : u = i ∧ w = j ∨ u = j ∧ w = i) : rimEnd L x u d.val := by
      refine ⟨⟨d.property,u,Set.ext fun k => ⟨fun hk => ?_,?_⟩⟩,xd,du⟩
      · have hk' : d.val ⊆ L k := hk
        have := (mem k).mpr (hk' xd)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at this
        by_contra n
        have n' : k ≠ u := n
        have : k = w := by grind
        subst this
        rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hd (shared rfl du hk')
        · exact hd (shared rfl hk' du)
      · rintro rfl; exact du
    refine P.open_vertex three edges ⟨[i,j],i,j,a.val,b.val,nd,mem,?_,rfl,rfl,
      rim ac xa as (.inl ⟨rfl,rfl⟩),rim bc xb bs (.inr ⟨rfl,rfl⟩),fun e => ?_⟩
    · simpa using adj
    · exact ac (shared rfl as (e ▸ bs))
  | j :: k :: l =>
    left
    obtain ⟨t,lt⟩ : ∃ t, (i :: j :: k :: l).getLast? = some t := by
      simp [List.getLast?_cons_cons,List.getLast?_cons]
    have split := List.isChain_append.mp (show ((i :: j :: k :: l) ++ [i]).IsChain (adjacent L) from ch)
    have adj : adjacent L t i := split.2.2 t lt i rfl
    have tm : t ∈ i :: j :: k :: l := List.mem_of_getLast? lt
    have tkl : t ∈ k :: l := List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using lt)
    have nd1 := List.nodup_cons.mp nd
    have ti : t ≠ i := by rintro rfl; exact nd1.1 (List.mem_cons_of_mem _ tkl)
    have tj : t ≠ j := by rintro rfl; exact (List.nodup_cons.mp nd1.2).1 tkl
    have ij : i ≠ j := fun e => nd1.1 (by simp [e])
    let c : Pair V := ⟨L t ∩ L i,adj⟩
    have xc : x ∈ c.val := Finset.mem_inter.mpr ⟨(mem t).mp tm,hi⟩
    have ct : c.val ⊆ L t := Finset.inter_subset_left
    have ci : c.val ⊆ L i := Finset.inter_subset_right
    obtain ⟨m,p,q,t',mn,mm,mc,mh,ml,lt',pv,pe,pf,qv,qf,_,fin⟩ :=
      P.thread three edges (j :: k :: l) i c nd (fun k hk => (mem k).mp hk) split.1 xc ci (by
        rintro u hu cu
        cases hu
        exact two_only edges ct ci cu ti tj ij)
    have tt : t' = t := Option.some.inj (lt'.symm.trans lt)
    subst tt
    have qe : P.e q = c := by
      by_contra n
      rcases fin c xc ct (Ne.symm n) with ⟨e,_⟩ | ⟨u,_,ut,cu,ui⟩
      · cases e
      · exact two_only edges ct ci cu ti ut.symm (ui (by simp)).symm
    cases m with
    | nil => cases mh
    | cons p' m =>
    cases mh
    refine ⟨p,m,mn,fun u => ?_,?_⟩
    · rw [mm,P.at_v]
      refine ⟨fun h => h.1,fun h => ⟨h,(mem _).mpr (P.sub u (h ▸ P.mem u))⟩⟩
    · refine List.isChain_append.mpr ⟨mc,by simp,?_⟩
      intro u hu w hw
      cases hw
      have : q = u := Option.some.inj (ml.symm.trans hu)
      subst this
      exact P.adj_f (qv.trans pv.symm) (qe.trans pe.symm) (by rw [qf,pf]; exact ti)

include three in
/-- The three conditions of Definition 4.16 for the new list. -/
theorem Flags.conditions
    (edges : ∀ e : Finset V, e.card = 2 → (edgeStar L e).Nonempty →
      BoundaryEdge L e ∨ ∃ i j, i ≠ j ∧ edgeStar L e = {i,j})
    (stars : ∀ v, (incident L v).Nonempty → cyclicStar L v ∨ openStar L v) :
    (∀ e, e.card = 2 → (edgeStar P.names e).Nonempty →
      BoundaryEdge P.names e ∨ ∃ i j, i ≠ j ∧ edgeStar P.names e = {i,j}) ∧
    (∀ v, (incident P.names v).Nonempty → cyclicStar P.names v ∨ openStar P.names v) ∧
    noChord P.names := by
  refine ⟨P.new_edges three edges,?_,P.new_chords three⟩
  rintro (x | a | i) h
  · obtain ⟨p,hp⟩ := h
    have pv := P.at_v.mp hp
    rcases stars x ⟨P.f p,P.sub p (pv ▸ P.mem p)⟩ with s | s
    · exact P.closed_vertex three edges s
    · exact .inr (P.open_vertex three edges s)
  · exact P.midpoint edges h
  · exact .inl (P.center three h)

end
end Kinsey.TopologyOfSurfaces.Chapter04

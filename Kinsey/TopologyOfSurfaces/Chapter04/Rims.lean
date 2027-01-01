import Kinsey.TopologyOfSurfaces.Chapter04.FlagStars
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! The exposed edges of a triangulated surface with boundary. Every vertex on the rim has
exactly two of them, so they form circuits without common vertices. -/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set

variable {I V : Type*} [DecidableEq V] {L : I → Finset V}

private lemma among (three : ∀ i, (L i).card = 3) {i : I} {v : V} {a b e : Pair V} (ab : a ≠ b)
    (va : v ∈ a.val) (ha : a.val ⊆ L i) (vb : v ∈ b.val) (hb : b.val ⊆ L i)
    (ve : v ∈ e.val) (he : e.val ⊆ L i) : e = a ∨ e = b := by
  obtain ⟨c,_,_,_,only⟩ := other_edge three va ha
  have := (only b vb hb).resolve_left ab.symm
  rw [this]
  exact only e ve he

omit [DecidableEq V] in
private lemma covered_twice {e : Finset V} {i j : I} (ij : i ≠ j) (hi : e ⊆ L i) (hj : e ⊆ L j) :
    ¬ BoundaryEdge L e := by
  rintro ⟨_,k,hk⟩
  have a : i ∈ edgeStar L e := hi
  have b : j ∈ edgeStar L e := hj
  rw [hk] at a b
  exact ij (a.trans b.symm)

private lemma joint {i j : I} {v : V} (h : adjacent L i j) (hi : v ∈ L i) (hj : v ∈ L j) :
    ∃ c : Pair V, v ∈ c.val ∧ c.val ⊆ L i ∧ c.val ⊆ L j :=
  ⟨⟨L i ∩ L j,h⟩,Finset.mem_inter.mpr ⟨hi,hj⟩,Finset.inter_subset_left,Finset.inter_subset_right⟩

variable (three : ∀ i, (L i).card = 3)
  (edges : ∀ e : Finset V, e.card = 2 → (edgeStar L e).Nonempty →
    BoundaryEdge L e ∨ ∃ i j, i ≠ j ∧ edgeStar L e = {i,j})

include three edges

/-- An open star has exactly two exposed edges at its vertex. -/
lemma open_two {v : V} (h : openStar L v) :
    ∃ a b : Pair V, a ≠ b ∧ BoundaryEdge L a.val ∧ v ∈ a.val ∧ BoundaryEdge L b.val ∧ v ∈ b.val ∧
      ∀ e : Pair V, BoundaryEdge L e.val → v ∈ e.val → e = a ∨ e = b := by
  obtain ⟨l,i,j,a,b,nodup,all,chain,first,last,ra,rb,ab⟩ := h
  refine ⟨⟨a,ra.1.1⟩,⟨b,rb.1.1⟩,fun q => ab (congrArg Subtype.val q),ra.1,ra.2.1,rb.1,rb.2.1,
    fun e he ve => ?_⟩
  by_contra no
  rw [not_or] at no
  obtain ⟨k,hk⟩ := he.2
  have ek : e.val ⊆ L k := (Set.ext_iff.mp hk k).mpr rfl
  obtain ⟨t,ht,rfl⟩ := List.mem_iff_getElem.mp ((all k).mpr (ek ve))
  have step := List.isChain_iff_getElem.mp chain
  have at_v (s) (hs : s < l.length) : v ∈ L l[s] := (all _).mp (List.getElem_mem hs)
  have left : ∃ c : Pair V, v ∈ c.val ∧ c.val ⊆ L l[t] ∧
      (c.val = a ∨ ∃ s, ∃ hs : s < l.length, s+1 = t ∧ c.val ⊆ L l[s]) := by
    rcases t with _ | t
    · refine ⟨⟨a,ra.1.1⟩,ra.2.1,?_,.inl rfl⟩
      have : l[0] = i := by
        rw [List.head?_eq_getElem?,List.getElem?_eq_getElem ht] at first
        exact Option.some.inj first
      rw [this]; exact ra.2.2
    · obtain ⟨c,vc,h1,h2⟩ := joint (step t ht) (at_v t (by omega)) (at_v (t+1) ht)
      exact ⟨c,vc,h2,.inr ⟨t,by omega,rfl,h1⟩⟩
  have right : ∃ c : Pair V, v ∈ c.val ∧ c.val ⊆ L l[t] ∧
      (c.val = b ∨ ∃ hs : t+1 < l.length, c.val ⊆ L l[t+1]) := by
    by_cases h' : t+1 < l.length
    · obtain ⟨c,vc,h1,h2⟩ := joint (step t h') (at_v t ht) (at_v (t+1) h')
      exact ⟨c,vc,h1,.inr ⟨h',h2⟩⟩
    · refine ⟨⟨b,rb.1.1⟩,rb.2.1,?_,.inl rfl⟩
      have : l[t] = j := by
        rw [List.getLast?_eq_getElem?,show l.length-1 = t by omega,List.getElem?_eq_getElem ht] at last
        exact Option.some.inj last
      rw [this]; exact rb.2.2
  have far {s r : ℕ} (hs : s < l.length) (hr : r < l.length) (sr : s ≠ r) : l[s] ≠ l[r] :=
    fun q => sr (nodup.getElem_inj_iff.mp q)
  obtain ⟨c,vc,hc,c'⟩ := left
  obtain ⟨d,vd,hd,d'⟩ := right
  have cd : c ≠ d := by
    rintro rfl
    rcases c' with c' | ⟨s,hs,st,c'⟩
    · rcases d' with d' | ⟨hs,d'⟩
      · exact ab (c'.symm.trans d')
      · exact covered_twice (far ht hs (by omega)) hd d' (c' ▸ ra.1)
    · rcases d' with d' | ⟨hr,d'⟩
      · exact covered_twice (far hs ht (by omega)) c' hc (d' ▸ rb.1)
      · exact two_only edges c' hc d' (far hs ht (by omega)) (far hs hr (by omega))
          (far ht hr (by omega))
  rcases among three cd vc hc vd hd ve ek with q | q
  · subst q
    rcases c' with c' | ⟨s,hs,st,c'⟩
    · exact no.1 (Subtype.ext c')
    · exact covered_twice (far hs ht (by omega)) c' hc he
  · subst q
    rcases d' with d' | ⟨hr,d'⟩
    · exact no.2 (Subtype.ext d')
    · exact covered_twice (far ht hr (by omega)) hd d' he

/-- A vertex with an exposed edge has an open star, also when two triangles alone pass the
test for a cyclic star. -/
lemma rim_open {v : V} (star : cyclicStar L v ∨ openStar L v) {e : Pair V}
    (he : BoundaryEdge L e.val) (ve : v ∈ e.val) : openStar L v := by
  rcases star with ⟨i,l,nodup,all,chain⟩ | h
  swap
  · exact h
  obtain ⟨k,hk⟩ := he.2
  have ek : e.val ⊆ L k := (Set.ext_iff.mp hk k).mpr rfl
  have vi : v ∈ L i := (all i).mp (by simp)
  rcases l with _ | ⟨j,_ | ⟨q,l⟩⟩
  · simp only [List.nil_append,List.isChain_cons_cons] at chain
    have := chain.1
    unfold adjacent at this
    rw [Finset.inter_self,three] at this
    omega
  · have vj : v ∈ L j := (all j).mp (by simp)
    have ij : i ≠ j := by simp at nodup; exact nodup
    simp only [List.cons_append,List.nil_append,List.isChain_cons_cons] at chain
    obtain ⟨c,vc,ci,cj⟩ := joint chain.1 vi vj
    have cc : c.val = L i ∩ L j := Finset.eq_of_subset_of_card_le (Finset.subset_inter ci cj)
      (by rw [c.property]; exact chain.1.le)
    obtain ⟨a,ac,va,ai,_⟩ := other_edge three vc ci
    obtain ⟨b,bc,vb,bj,_⟩ := other_edge three vc cj
    have aj : ¬ a.val ⊆ L j := fun q => ac (shared (by convert cc) ai q)
    have bi : ¬ b.val ⊆ L i := fun q => bc (shared (by convert cc) q bj)
    have only (x) (hx : v ∈ L x) : x = i ∨ x = j := by simpa using (all x).mpr hx
    refine ⟨[i,j],i,j,a.val,b.val,nodup,all,by simpa using chain.1,rfl,rfl,?_,?_,fun q => aj (q ▸ bj)⟩
    · refine ⟨⟨a.property,i,?_⟩,va,ai⟩
      ext x
      refine ⟨fun q => (only x (q va)).resolve_right fun w => aj (w ▸ q),fun q => ?_⟩
      rw [mem_singleton_iff] at q
      subst q; exact ai
    · refine ⟨⟨b.property,j,?_⟩,vb,bj⟩
      ext x
      refine ⟨fun q => (only x (q vb)).resolve_left fun w => bi (w ▸ q),fun q => ?_⟩
      rw [mem_singleton_iff] at q
      subst q; exact bj
  · exfalso
    set c := i :: j :: q :: l with hc
    have len : 3 ≤ c.length := by simp [hc]
    obtain ⟨t,ht,rfl⟩ := List.mem_iff_getElem.mp ((all k).mpr (ek ve))
    have whole : (c ++ [i]).IsChain (adjacent L) := chain
    have step (s) (hs : s < c.length) :
        adjacent L c[s] (c[(s+1)%c.length]'(Nat.mod_lt _ (by omega))) := by
      have := (List.isChain_iff_getElem.mp whole) s (by simp; omega)
      rw [List.getElem_append_left hs] at this
      by_cases last : s+1 < c.length
      · rw [List.getElem_append_left last] at this
        simpa only [Nat.mod_eq_of_lt last] using this
      · rw [List.getElem_append_right (by omega)] at this
        have z : (s+1)%c.length = 0 := by rw [show s+1 = c.length by omega,Nat.mod_self]
        have w : c[(s+1)%c.length]'(Nat.mod_lt _ (by omega)) = i := by simp only [z]; rfl
        rw [w]
        simpa using this
    have at_v (s) (hs : s < c.length) : v ∈ L c[s] := (all _).mp (List.getElem_mem hs)
    have far {s r : ℕ} (hs : s < c.length) (hr : r < c.length) (sr : s ≠ r) : c[s] ≠ c[r] :=
      fun q => sr (nodup.getElem_inj_iff.mp q)
    obtain ⟨s,hs,st⟩ : ∃ s, ∃ _ : s < c.length, (s+1)%c.length = t := by
      rcases t with _ | t
      · exact ⟨c.length-1,by omega,by rw [Nat.sub_add_cancel (by omega),Nat.mod_self]⟩
      · exact ⟨t,by omega,Nat.mod_eq_of_lt ht⟩
    have hr : (t+1)%c.length < c.length := Nat.mod_lt _ (by omega)
    have before := step s hs
    simp only [st] at before
    obtain ⟨a,va,a1,a2⟩ := joint before (at_v s hs) (at_v t ht)
    obtain ⟨b,vb,b1,b2⟩ := joint (step t ht) (at_v t ht) (at_v _ hr)
    have n1 : s ≠ t := by
      rintro rfl
      by_cases w : s+1 < c.length
      · rw [Nat.mod_eq_of_lt w] at st; omega
      · rw [show s+1 = c.length by omega,Nat.mod_self] at st; omega
    have n2 : t ≠ (t+1)%c.length := by
      by_cases w : t+1 < c.length
      · rw [Nat.mod_eq_of_lt w]; omega
      · rw [show t+1 = c.length by omega,Nat.mod_self]; omega
    have n3 : s ≠ (t+1)%c.length := by
      intro w
      by_cases w1 : s+1 < c.length
      · rw [Nat.mod_eq_of_lt w1] at st
        by_cases w2 : t+1 < c.length
        · rw [Nat.mod_eq_of_lt w2] at w; omega
        · rw [show t+1 = c.length by omega,Nat.mod_self] at w; omega
      · rw [show s+1 = c.length by omega,Nat.mod_self] at st
        by_cases w2 : t+1 < c.length
        · rw [Nat.mod_eq_of_lt w2] at w; omega
        · omega
    have ab : a ≠ b := by
      rintro rfl
      exact two_only edges a1 a2 b2 (far hs ht n1) (far hs hr n3) (far ht hr n2)
    rcases among three ab va a2 vb b1 ve ek with w | w
    · subst w; exact covered_twice (far hs ht n1) a1 ek he
    · subst w; exact covered_twice (far ht hr n2) ek b2 he

end Kinsey.TopologyOfSurfaces.Chapter04

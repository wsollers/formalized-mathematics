import Kinsey.TopologyOfSurfaces.Chapter05.Forests
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.Choose

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Finset

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F]

def endsOf {A : Type} [DecidableEq A] (L : Links A E) (e : E) : Finset A :=
  {L e false,L e true}

def single (D : Links F E) (x : F) (e : E) :=
  D e false ≠ D e true ∧ x ∈ endsOf D e

/-- A finite incidence abstraction of a closed cellular map. The last
condition says that a country's boundary, with double sides cancelled,
cannot cross a vertex cut just once. No degree bound is imposed. -/
structure RegionData (V E F : Type) [DecidableEq F] [Fintype E] where
  vertex : Links V E
  country : Links F E
  primal : Spans vertex univ
  dual : Spans country univ
  circuit : ∀ (x : F) (p : V → Prop) (e : E), single country x e →
    p (vertex e false) ≠ p (vertex e true) →
    ∃ d ≠ e, single country x d ∧ p (vertex d false) ≠ p (vertex d true)

namespace RegionData
variable (M : RegionData V E F)

def chi (_ : RegionData V E F) : ℤ := (Fintype.card V : ℤ) - Fintype.card E + Fintype.card F

def p115_l24 : SimpleGraph F where
  Adj x y := x ≠ y ∧ ∃ e, endsOf M.country e = {x,y}
  symm := by
    constructor
    rintro x y ⟨h,e,he⟩
    exact ⟨h.symm,e,he.trans (pair_comm _ _)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
abbrev Borders := @p115_l24

def internal (u : Finset F) (s : Finset E) :=
  ∀ e ∈ s, endsOf M.country e ⊆ u

private lemma cross (u : Finset F) (hu : u.Nonempty) (hn : u ≠ univ) :
    ∃ e x, x ∉ u ∧ single M.country x e ∧ endsOf M.country e ⊆ insert x u := by
  by_contra no
  apply hn
  obtain ⟨a,ha⟩ := hu
  have h : ConstantOnEdges M.country univ (fun y => y ∈ u) := by
    intro e _
    apply propext
    constructor
    · intro hl
      by_contra hr
      exact no ⟨e,_,hr,⟨fun eq => hr (eq ▸ hl),by simp [endsOf]⟩,
        insert_subset (mem_insert_of_mem hl) (singleton_subset_iff.mpr (mem_insert_self _ _))⟩
    · intro hr
      by_contra hl
      exact no ⟨e,_,hl,⟨fun eq => hl (eq.symm ▸ hr),by simp [endsOf]⟩,
        insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem hr))⟩
  exact eq_univ_of_forall fun y => (iff_of_eq (M.dual.2 a y _ h)).mp ha

/-- Expand the active countries through a dual forest. Each newly
selected edge is still bypassed along the as-yet untouched country. -/
private lemma reserve (u : Finset F) (hu : u.Nonempty) (s : Finset E)
    (hs : M.internal u s) :
    ∃ t : Finset E, t.card + u.card = s.card + Fintype.card F ∧
      ∀ p : V → Prop, ConstantOnEdges M.vertex (univ \ t) p ↔
        ConstantOnEdges M.vertex (univ \ s) p := by
  by_cases hn : u = univ
  · subst u
    exact ⟨s,by simp,fun _ => Iff.rfl⟩
  obtain ⟨e,x,hx,he,he'⟩ := M.cross u hu hn
  have free (d) (hd : single M.country x d) : d ∉ s :=
    fun h => hx (hs d h hd.2)
  have h' : M.internal (insert x u) (insert e s) := by
    intro d hd
    rcases mem_insert.mp hd with rfl | h
    · exact he'
    exact (hs _ h).trans (subset_insert _ _)
  obtain ⟨t,ht,eq⟩ := reserve (insert x u) (insert_nonempty _ _) (insert e s) h'
  rw [card_insert_of_notMem hx,card_insert_of_notMem (free e he)] at ht
  refine ⟨t,by omega,fun p => (eq p).trans ⟨?_,?_⟩⟩
  · intro hp d hd
    by_cases h : d = e
    · subst d
      by_contra bad
      obtain ⟨k,hk,h₁,h₂⟩ := M.circuit x p e he bad
      exact h₂ (hp k (by simp [hk,free k h₁]))
    exact hp d (by simp [h,(mem_sdiff.mp hd).2])
  · exact fun hp d hd => hp d (mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (mem_sdiff.mp hd).2 (mem_insert_of_mem h)⟩)
termination_by Fintype.card F - u.card
decreasing_by
  have lt : u.card < Fintype.card F := lt_of_not_ge fun h =>
    hn (eq_of_subset_of_card_le (subset_univ _) (by simpa using h))
  rw [card_insert_of_notMem hx]
  omega

private lemma budget {u : Finset F} (hu : u.Nonempty) {s : Finset E}
    (hs : M.internal u s) {c : V → V} (hc : Components M.vertex (univ \ s) c) :
    M.chi + (s.card : ℤ) ≤ u.card + ((univ.image c).card : ℤ) := by
  obtain ⟨t,ht,he⟩ := M.reserve u hu s hs
  obtain ⟨b,hb,h,_⟩ := component_count M.vertex (univ \ t)
  have sub : (univ.image b).card ≤ (univ.image c).card := by
    have hbc (x y) (eq : c x = c y) : b x = b y :=
      (hb x y).mpr fun p hp => (hc x y).mp eq p ((he p).mp hp)
    have ex (a) (ha : a ∈ univ.image b) : ∃ v, b v = a := by simpa using ha
    choose f hf using ex
    apply card_le_card_of_injective (f := fun a =>
      ⟨c (f a.val a.property),mem_image_of_mem _ (mem_univ _)⟩)
    intro a z eq
    exact Subtype.ext ((hf _ a.property).symm.trans
      ((hbc _ _ (congrArg Subtype.val eq)).trans (hf _ z.property)))
  have h' := card_sdiff_add_card_eq_card (subset_univ t)
  rw [card_univ] at h'
  unfold chi
  omega

private lemma third {s : Finset E}
    (hs : ∀ e ∈ s, M.country e false ≠ M.country e true)
    (hi : Set.InjOn (endsOf M.country) s)
    {p : V → Prop} (hp : ConstantOnEdges M.vertex (univ \ s) p)
    {e : E} (h : p (M.vertex e false) ≠ p (M.vertex e true)) :
    ∃ d k, d ≠ e ∧ k ≠ e ∧ d ≠ k ∧ d ∈ s ∧ k ∈ s ∧
      p (M.vertex d false) ≠ p (M.vertex d true) ∧
      p (M.vertex k false) ≠ p (M.vertex k true) := by
  have mem (a) (ha : p (M.vertex a false) ≠ p (M.vertex a true)) : a ∈ s :=
    Classical.byContradiction fun hn => ha (hp a (by simp [hn]))
  obtain ⟨d,hde,hd,cd⟩ := M.circuit (M.country e false) p e
    ⟨hs _ (mem e h),by simp [endsOf]⟩ h
  obtain ⟨k,hke,hk,ck⟩ := M.circuit (M.country e true) p e
    ⟨hs _ (mem e h),by simp [endsOf]⟩ h
  refine ⟨d,k,hde,hke,?_,mem d cd,mem k ck,cd,ck⟩
  rintro rfl
  apply hde
  apply hi (mem d cd) (mem e h)
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset hd.2 (singleton_subset_iff.mpr hk.2)
  · simp [endsOf,hd.1,hs _ (mem e h)]

/-- Components left after deleting representatives of distinct country
pairs meet at least three representatives, even for a noncellular submap. -/
private lemma junctions {s : Finset E} (hsize : 3 ≤ s.card)
    (hs : ∀ e ∈ s, M.country e false ≠ M.country e true)
    (hi : Set.InjOn (endsOf M.country) s)
    {c : V → V} (hc : Components M.vertex (univ \ s) c) :
    (univ.image c).card * 3 ≤ s.card * 2 := by
  let r (z : V) (e : E) := c (M.vertex e false) = z ∨ c (M.vertex e true) = z
  apply card_mul_le_card_mul r
  · intro z hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    let p := fun x => c x = c v
    have hp : ConstantOnEdges M.vertex (univ \ s) p :=
      fun e he => by unfold p; rw [components_constant _ hc e he]
    by_cases all : ConstantOnEdges M.vertex univ p
    · have same (x) : c x = c v := (iff_of_eq (M.primal.2 v x p all)).mp rfl
      exact hsize.trans (card_le_card fun e he =>
        (mem_bipartiteAbove r).mpr ⟨he,Or.inl (same _)⟩)
    unfold ConstantOnEdges at all
    push_neg at all
    obtain ⟨e,_,h⟩ := all
    obtain ⟨d,k,hde,hke,hdk,hd,hk,cd,ck⟩ := M.third hs hi hp h
    have touched (a) (ha : p (M.vertex a false) ≠ p (M.vertex a true)) :
        a ∈ s.bipartiteAbove r (c v) := by
      refine (mem_bipartiteAbove r).mpr ⟨Classical.byContradiction
        (fun hn => ha (hp a (by simp [hn]))),?_⟩
      change p (M.vertex a false) ∨ p (M.vertex a true)
      by_contra! hn
      exact ha (propext (iff_of_false hn.1 hn.2))
    have sub : ({d,k,e} : Finset E) ⊆ s.bipartiteAbove r (c v) := by
      exact insert_subset (touched d cd)
        (insert_subset (touched k ck) (singleton_subset_iff.mpr (touched e h)))
    simpa [hde,hke,hdk] using card_le_card sub
  · intro e _
    apply le_trans _ (card_le_two (a := c (M.vertex e false)) (b := c (M.vertex e true)))
    apply card_le_card
    intro z hz
    simpa [r,eq_comm] using ((mem_bipartiteBelow r).mp hz).2

theorem p117_l16_induced {u : Finset F} (hu : u.Nonempty) {s : Finset E}
    (hin : M.internal u s) (hsize : 3 ≤ s.card)
    (hs : ∀ e ∈ s, M.country e false ≠ M.country e true)
    (hi : Set.InjOn (endsOf M.country) s) :
    (s.card : ℤ) ≤ 3 * (u.card - M.chi) := by
  obtain ⟨c,hc,_⟩ := component_count M.vertex (univ \ s)
  have hj := M.junctions hsize hs hi hc
  have hb := M.budget hu hin hc
  omega
abbrev AdjacencyBoundAfterRemovingCountries := @p117_l16_induced

end RegionData
end Kinsey.TopologyOfSurfaces.Chapter05

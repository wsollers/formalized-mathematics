import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.Push

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Finset

/-- An edge has its own name, even when both ends, or several pairs
of ends, coincide. The order of the two ports is immaterial. -/
abbrev Links (V E : Type) := E → Bool → V

variable {V E : Type} [DecidableEq E] (L : Links V E)

def ConstantOnEdges {A : Type} (s : Finset E) (p : V → A) :=
  ∀ e ∈ s, p (L e false) = p (L e true)

def Reach (s : Finset E) (x y : V) :=
  ∀ p : V → Prop, ConstantOnEdges L s p → p x = p y

def Spans (s : Finset E) := Nonempty V ∧ ∀ x y, Reach L s x y

def Redundant (s : Finset E) (e : E) :=
  Reach L (s.erase e) (L e false) (L e true)

def Forest (s : Finset E) := ∀ e ∈ s, ¬ Redundant L s e

def Components (s : Finset E) (c : V → V) :=
  ∀ x y, c x = c y ↔ Reach L s x y

lemma reach_mono {s t : Finset E} (h : s ⊆ t) {x y : V} (r : Reach L s x y) :
    Reach L t x y := fun p hp => r p fun e he => hp e (h he)

lemma respects {s : Finset E} {x y : V} (r : Reach L s x y)
    {A : Type} (c : V → A) (hc : ConstantOnEdges L s c) : c x = c y := by
  have h := r (fun z => c x = c z) (fun e he => congrArg (fun a => c x = a) (hc e he))
  exact (iff_of_eq h).mp rfl

theorem p097_l24 (s : Finset E) (x y : V) :
    Reach L s x y ↔ Relation.EqvGen
      (fun a b => ∃ e ∈ s, L e false = a ∧ L e true = b) x y := by
  let r := fun a b => ∃ e ∈ s, L e false = a ∧ L e true = b
  constructor
  · intro h
    refine (iff_of_eq (h (Relation.EqvGen r x) ?_)).mp (Relation.EqvGen.refl _)
    intro e he
    have hr : Relation.EqvGen r (L e false) (L e true) := .rel _ _ ⟨e,he,rfl,rfl⟩
    exact propext ⟨fun a => .trans _ _ _ a hr,fun a => .trans _ _ _ a (.symm _ _ hr)⟩
  · intro h p hp
    induction h with
    | rel a b h =>
      obtain ⟨e,he,rfl,rfl⟩ := h
      exact hp e he
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
abbrev ReachByFiniteEdgeChains := @p097_l24

lemma components_constant {s : Finset E} {c : V → V} (hc : Components L s c) :
    ConstantOnEdges L s c :=
  fun e he => (hc _ _).mpr fun _ hp => hp e he

variable [Fintype V] [DecidableEq V]

/-- Insert edges successively. A joining edge merges just two labels;
unused edges account for precisely the slack in the bound. -/
lemma component_count (s : Finset E) :
    ∃ c : V → V, Components L s c ∧
      Fintype.card V ≤ s.card + (univ.image c).card ∧
      (Forest L s → Fintype.card V = s.card + (univ.image c).card) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨id,?_,by simp,by simp⟩
    intro x y
    exact ⟨fun h _ _ => congrArg _ h, fun h => respects L h id (by simp [ConstantOnEdges])⟩
  | @insert e s he ih =>
    obtain ⟨c,hc,hb,ha⟩ := ih
    let x := L e false
    let y := L e true
    have sub : s ⊆ insert e s := subset_insert _ _
    have old (p : V → Prop) (hp : ConstantOnEdges L (insert e s) p) {a b : V}
        (h : c a = c b) : p a = p b :=
      (hc a b).mp h p fun k hk => hp k (sub hk)
    by_cases eq : c x = c y
    · have hs : ConstantOnEdges L (insert e s) c := by
        intro k hk
        rcases mem_insert.mp hk with rfl | h
        · exact eq
        · exact components_constant L hc _ h
      refine ⟨c,fun a b => ⟨fun h p hp => old p hp h, fun h => respects L h c hs⟩,
        by rw [card_insert_of_notMem he]; omega,fun hf => ?_⟩
      apply (hf e (mem_insert_self _ _) ?_).elim
      unfold Redundant
      rw [erase_insert he]
      exact (hc x y).mp eq
    let d (v : V) := if c v = c x then c y else c v
    have hd : ConstantOnEdges L (insert e s) d := by
      intro k hk
      rcases mem_insert.mp hk with rfl | h
      · change d x = d y
        simp [d,Ne.symm eq]
      · simp only [d,components_constant L hc k h]
    have image : univ.image d = (univ.image c).erase (c x) := by
      ext v
      simp only [mem_erase,mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨z,rfl⟩
        unfold d
        split
        · exact ⟨Ne.symm eq,y,rfl⟩
        · exact ⟨by assumption,z,rfl⟩
      · rintro ⟨hn,⟨z,rfl⟩⟩
        exact ⟨z,if_neg hn⟩
    have drop := card_erase_add_one (show c x ∈ univ.image c from mem_image_of_mem _ (mem_univ _))
    refine ⟨d,?_,by rw [image,card_insert_of_notMem he]; omega,fun hf => ?_⟩
    · intro a b
      refine ⟨fun h p hp => ?_,fun h => respects L h d hd⟩
      have join : p x = p y := hp e (mem_insert_self _ _)
      unfold d at h
      by_cases h₁ : c a = c x <;> by_cases h₂ : c b = c x <;>
        simp only [if_pos,if_neg,h₁,h₂] at h
      · exact (old p hp h₁).trans (old p hp h₂).symm
      · exact (old p hp h₁).trans (join.trans (old p hp h))
      · exact (old p hp h).trans (join.symm.trans (old p hp h₂).symm)
      · exact old p hp h
    · have f : Forest L s := by
        intro k hk r
        apply hf k (sub hk)
        apply reach_mono L _ r
        intro j hj
        exact mem_erase.mpr ⟨(mem_erase.mp hj).1,sub (mem_erase.mp hj).2⟩
      have := ha f
      rw [image,card_insert_of_notMem he]
      omega

lemma spans_count {s : Finset E} (h : Spans L s) :
    Fintype.card V ≤ s.card + 1 ∧ (Forest L s → Fintype.card V = s.card + 1) := by
  obtain ⟨c,hc,hb,ha⟩ := component_count L s
  obtain ⟨x⟩ := h.1
  have one : univ.image c = {c x} := by
    ext y
    simp only [mem_image,mem_univ,true_and,mem_singleton]
    exact ⟨fun ⟨z,hz⟩ => hz.symm.trans ((hc _ _).mpr (h.2 z x)),fun e => ⟨x,e.symm⟩⟩
  rw [one,card_singleton] at hb ha
  exact ⟨hb,ha⟩

lemma redundant_erase {s : Finset E} (h : Spans L s) {e : E}
    (hr : Redundant L s e) : Spans L (s.erase e) := by
  refine ⟨h.1,fun x y p hp => h.2 x y p ?_⟩
  intro a ha
  by_cases eq : a = e
  · subst a; exact hr p hp
  exact hp a (mem_erase.mpr ⟨eq,ha⟩)

theorem p100_l24 {s : Finset E} (h : Spans L s) :
    ∃ t ⊆ s, Spans L t ∧ Forest L t ∧ ∀ u ⊆ s, Spans L u → t.card ≤ u.card := by
  classical
  let P := s.powerset.filter (Spans L)
  obtain ⟨t,ht,hm⟩ := exists_min_image P Finset.card
    ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨hs,hc⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp hs
  refine ⟨t,sub,hc,?_,fun u hu h' => hm u (mem_filter.mpr ⟨mem_powerset.mpr hu,h'⟩)⟩
  intro e he hr
  have le := hm (t.erase e) (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),redundant_erase L hc hr⟩)
  have := card_erase_add_one he
  omega
abbrev MinimalSpanningTree := @p100_l24

end Kinsey.TopologyOfSurfaces.Chapter05

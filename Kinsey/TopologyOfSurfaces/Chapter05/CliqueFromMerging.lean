import Kinsey.TopologyOfSurfaces.Chapter05.Coloring

/-! A connected graph that needs seven colors, whose average degree is at most six, and in which
two non-adjacent neighbors of any vertex can be given one color, is the complete graph on seven
vertices. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Seven
open Finset
open scoped Classical

variable {F : Type} [Fintype F] (G : SimpleGraph F)

/-- Colors that are proper away from one vertex. -/
def ProperOff (x : F) (c : F → Fin 6) : Prop := ∀ k l, G.Adj k l → k ≠ x → l ≠ x → c k ≠ c l

variable {G}

/-- If the neighbors of a vertex leave one color unused, that vertex can be colored as well. -/
lemma recolor {x : F} {c : F → Fin 6} (h : ProperOff G x c)
    (few : ((univ.filter (G.Adj x)).image c).card < 6) : G.Colorable 6 := by
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card (t := (univ : Finset (Fin 6)))
    (few.trans_eq (by simp))
  have avoid {a} (had : G.Adj x a) : c a ≠ i := fun e => hi (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,had⟩,e⟩)
  refine ⟨SimpleGraph.Coloring.mk (fun a => if a = x then i else c a) fun {a b} hab => ?_⟩
  by_cases ax : a = x
  · subst a
    simpa [hab.ne.symm] using (avoid hab).symm
  by_cases bx : b = x
  · subst b
    simpa [ax] using avoid hab.symm
  simpa [ax,bx] using h a b hab ax bx

theorem seven_clique (x0 : F) (no : ¬ G.Colorable 6)
    (conn : ∀ q : F → Prop, (∀ k l, G.Adj k l → (q k ↔ q l)) → ∀ i j, q i ↔ q j)
    (one : ∀ x y, G.Adj x y → ∃ c, ProperOff G x c)
    (pair : ∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → ¬ G.Adj y z → ∃ c, ProperOff G x c ∧ c y = c z)
    (mean : ∑ x, (near G univ x).card ≤ 6 * Fintype.card F) :
    Fintype.card F = 7 ∧ ∀ i j, i ≠ j → G.Adj i j := by
  have low (x) : 6 ≤ (near G univ x).card := by
    by_contra h
    by_cases e : ∃ y, G.Adj x y
    · obtain ⟨y,hy⟩ := e
      obtain ⟨c,hc⟩ := one x y hy
      exact no (recolor hc (lt_of_le_of_lt card_image_le (not_le.mp h)))
    · push Not at e
      have all := conn (fun k => k = x) (fun k l a => ⟨fun h => (e l (h ▸ a)).elim,fun h => (e k (h ▸ a.symm)).elim⟩) x
      have : Subsingleton F := ⟨fun a b => ((all a).mp rfl).trans ((all b).mp rfl).symm⟩
      exact no ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {a b} h => (h.ne (Subsingleton.elim _ _)).elim⟩
  have deg (x) : (near G univ x).card = 6 := by
    refine le_antisymm ?_ (low x)
    by_contra h
    have := sum_lt_sum (s := univ) (f := fun _ : F => 6) (g := fun x => (near G univ x).card)
      (fun x _ => low x) ⟨x,mem_univ _,not_le.mp h⟩
    rw [sum_const,card_univ,smul_eq_mul] at this
    omega
  have near_iff {x y} : y ∈ near G univ x ↔ G.Adj x y := by simp [near]
  have tri {x y z} (hy : G.Adj x y) (hz : G.Adj x z) (n : y ≠ z) : G.Adj y z := by
    by_contra h
    obtain ⟨c,hc,e⟩ := pair x y z hy hz n h
    refine no (recolor hc ?_)
    have sub : (near G univ x).image c ⊆ ((near G univ x).erase z).image c := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      by_cases az : a = z
      · rw [az,← e]
        exact mem_image_of_mem _ (mem_erase.mpr ⟨n,near_iff.mpr hy⟩)
      · exact mem_image_of_mem _ (mem_erase.mpr ⟨az,ha⟩)
    have t := (card_le_card sub).trans card_image_le
    rw [card_erase_of_mem (near_iff.mpr hz),deg] at t
    exact lt_of_le_of_lt t (by decide)
  let B (x : F) := insert x (near G univ x)
  have cB (x) : (B x).card = 7 := by
    rw [card_insert_of_notMem (fun h => (near_iff.mp h).ne rfl),deg]
  have same {x y} (h : G.Adj x y) : B x ⊆ B y := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_insert_of_mem (near_iff.mpr h.symm)
    by_cases e : z = y
    · rw [e]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (near_iff.mpr (tri h (near_iff.mp hz) (Ne.symm e)))
  have step {x y} (h : G.Adj x y) : B x = B y := (same h).antisymm (same h.symm)
  have all (x y) : y ∈ B x := by
    have := conn (fun k => B k = B x) (fun k l a => by rw [step a]) x y
    exact (this.mp rfl) ▸ mem_insert_self y _
  refine ⟨?_,fun i j n => ?_⟩
  · rw [← cB x0,← card_univ]
    exact congrArg _ (eq_univ_iff_forall.mpr (all x0)).symm
  · rcases mem_insert.mp (all i j) with h | h
    · exact (n h.symm).elim
    · exact near_iff.mp h

end Kinsey.TopologyOfSurfaces.Chapter05.Seven

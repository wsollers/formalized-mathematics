import Kinsey.TopologyOfSurfaces.Chapter05.Cells
import Kinsey.TopologyOfSurfaces.Chapter04.Incidence
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Analysis.Real.Sqrt

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Finset

variable {I V : Type*} [Fintype I] [DecidableEq V]
  (L : I → Finset V)

def used := univ.biUnion L
def sides := univ.biUnion fun i => (L i).powersetCard 2

lemma in_sides (e : Finset V) :
    e ∈ sides L ↔ e.card = 2 ∧ ∃ i, e ⊆ L i := by
  simp [sides,mem_powersetCard,and_comm,exists_and_left]

lemma face_sub (i : I) : L i ⊆ used L := fun _ hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

lemma count_incidence (h : ClosedSurfaceIncidence L) :
    Fintype.card I * 3 = (sides L).card * 2 := by
  classical
  rw [← card_univ]
  apply card_mul_eq_card_mul (fun i e => e ⊆ L i)
  · intro i _
    have eq : (sides L).bipartiteAbove (fun i e => e ⊆ L i) i = (L i).powersetCard 2 := by
      ext e
      simp only [bipartiteAbove,mem_filter,in_sides,mem_powersetCard]
      exact ⟨fun a => ⟨a.2,a.1.1⟩,fun a => ⟨⟨a.2,i,a.1⟩,a.1⟩⟩
    rw [eq,card_powersetCard,h.1 i]
    decide
  · intro e he
    obtain ⟨n,i,hi⟩ := (in_sides L e).mp he
    obtain ⟨a,b,hab,hs⟩ := h.2.2.1 e n ⟨i,hi⟩
    apply card_eq_two.mpr
    refine ⟨a,b,hab,?_⟩
    ext j
    simpa [bipartiteBelow,edgeStar] using Set.ext_iff.mp hs j

lemma four_vertices [Nonempty I] (h : ClosedSurfaceIncidence L) :
    4 ≤ (used L).card := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a,b,c,hab,_,_,eq⟩ := card_eq_three.mp (h.1 i)
  have sub : ({a,b} : Finset V) ⊆ L i := by simp [eq]
  obtain ⟨j,k,hjk,hs⟩ := h.2.2.1 {a,b} (by simp [hab]) ⟨i,sub⟩
  by_contra! hn
  have all (t) : L t = used L :=
    eq_of_subset_of_card_le (face_sub L t) (by rw [h.1 t]; omega)
  exact hjk (h.2.1 ((all j).trans (all k).symm))

lemma simple_bound : (sides L).card ≤ (used L).card.choose 2 := by
  rw [← card_powersetCard]
  apply card_le_card
  intro e he
  obtain ⟨n,i,hi⟩ := (in_sides L e).mp he
  exact mem_powersetCard.mpr ⟨hi.trans (face_sub L i),n⟩

def meshEuler := euler (used L).card (sides L).card (Fintype.card I)

theorem exercise_5_15_1 [Nonempty I] (h : ClosedSurfaceIncidence L) :
    3 * Fintype.card I = 2 * (sides L).card ∧
    ((sides L).card : ℤ) = 3 * ((used L).card - meshEuler L) ∧
    (7 + Real.sqrt (49 - 24 * (meshEuler L : ℝ))) / 2 ≤ ((used L).card : ℝ) := by
  have inc := count_incidence L h
  have lower := four_vertices L h
  have edges : ((sides L).card : ℤ) = 3 * ((used L).card - meshEuler L) := by
    unfold meshEuler euler; omega
  refine ⟨by omega,edges,?_⟩
  let v := (used L).card
  have hv : 4 ≤ v := lower
  have bound := simple_bound L
  rw [Nat.choose_two_right] at bound
  have b : 2 * (sides L).card ≤ v * (v-1) := by dsimp [v]; omega
  have hc : (7 : ℝ) ≤ 2*v := by exact_mod_cast (show 7 ≤ 2*v by omega)
  have ee : ((sides L).card : ℝ) = 3 * ((v : ℝ) - (meshEuler L : ℝ)) := by
    exact_mod_cast edges
  have bb : 2 * ((sides L).card : ℝ) ≤ (v : ℝ) * ((v : ℝ)-1) := by
    have bb' : ((2 * (sides L).card : ℕ) : ℝ) ≤ ((v * (v-1) : ℕ) : ℝ) := by
      exact_mod_cast b
    push_cast [Nat.cast_sub (show 1 ≤ v by omega)] at bb'
    exact bb'
  have rt : Real.sqrt (49 - 24 * (meshEuler L : ℝ)) ≤ 2*v - 7 :=
    Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  change _ ≤ (v : ℝ)
  linarith
abbrev ClosedTriangulationBounds := @exercise_5_15_1

theorem exercise_5_15_2_bounds [Nonempty I] (h : ClosedSurfaceIncidence L) :
    (meshEuler L = 2 → 4 ≤ (used L).card ∧ 6 ≤ (sides L).card ∧ 4 ≤ Fintype.card I) ∧
    (meshEuler L = 1 → 6 ≤ (used L).card ∧ 15 ≤ (sides L).card ∧ 10 ≤ Fintype.card I) ∧
    (meshEuler L = 0 → 7 ≤ (used L).card ∧ 21 ≤ (sides L).card ∧ 14 ≤ Fintype.card I) := by
  obtain ⟨a,b,_⟩ := exercise_5_15_1 L h
  have v := four_vertices L h
  have e := simple_bound L
  have small : (used L).card = 4 ∨ (used L).card = 5 ∨ (used L).card = 6 ∨
      7 ≤ (used L).card := by omega
  rcases small with he | he | he | he
  · rw [he] at e; norm_num [Nat.choose_two_right] at e; omega
  · rw [he] at e; norm_num [Nat.choose_two_right] at e; omega
  · rw [he] at e; norm_num [Nat.choose_two_right] at e; omega
  · omega
abbrev LowerBoundsForThreeClosedTypes := @exercise_5_15_2_bounds

end Kinsey.TopologyOfSurfaces.Chapter05

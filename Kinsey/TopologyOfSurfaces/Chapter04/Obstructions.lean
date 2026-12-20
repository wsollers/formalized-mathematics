import Kinsey.TopologyOfSurfaces.Chapter04.Triangles

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set
noncomputable section

variable {I V X : Type*} [DecidableEq V] [TopologicalSpace X] (T : Triangulation I V X)

def supported {s : Finset V} (x : Face s) (a : Finset V) :=
  ∀ v, weight x v ≠ 0 ↔ v ∈ a

def locus (i : I) (a : Finset V) :=
  {x | ∃ p, T.chart i p = x ∧ supported p a}

lemma sameSupport {i j : I} {a b : Finset V} (h : (locus T i a ∩ locus T j b).Nonempty) :
    a = b := by
  obtain ⟨x,⟨p,hp,ha⟩,⟨q,hq,hb⟩⟩ := h
  ext v
  rw [← ha,← hb,(T.fibers _ _ _ _).mp (hp.trans hq.symm)]

theorem exercise_4_9_1 {i j : I} (hne : i ≠ j) :
    Disjoint (locus T i (T.labels i)) (locus T j (T.labels j)) := by
  by_contra h
  exact hne (T.unique (sameSupport T (not_disjoint_iff_nonempty_inter.mp h)))
abbrev OverlapWouldIdentifyFaceNames := @exercise_4_9_1

theorem exercise_4_9_2 (i j : I) (a : Finset V) (ha : a.card = 2) (v : V) :
    ¬ (locus T i a ∩ locus T j {v}).Nonempty := by
  intro h
  rw [sameSupport T h] at ha
  simp at ha
abbrev NoVertexInOpenSide := @exercise_4_9_2

lemma transportSupport {i j : I} {a : Finset V} (hj : a ⊆ T.labels j) :
    locus T i a ⊆ locus T j a := by
  rintro _ ⟨p,rfl,hp⟩
  let w := weight p
  let u := T.labels i ∪ T.labels j
  have zero (v : V) (hv : v ∉ T.labels j) : w v = 0 :=
    not_ne_iff.mp (fun hn => hv (hj ((hp v).mp hn)))
  have eq : ∑ v ∈ T.labels j, w v = ∑ v ∈ T.labels i, w v := by
    exact (Finset.sum_subset (show T.labels j ⊆ u from Finset.subset_union_right)
      (fun v _ hn => zero v hn)).trans
      (Finset.sum_subset (show T.labels i ⊆ u from Finset.subset_union_left)
        (fun v _ hn => show w v = 0 by simp [w,weight,hn])).symm
  have pos : ∀ v : ↥(T.labels j), 0 ≤ w v.val := by
    intro v
    by_cases h : v.val ∈ T.labels i
    · simpa [w,weight,h] using p.property.1 ⟨v.val,h⟩
    simp [w,weight,h]
  have sum : ∑ v : ↥(T.labels j), w v.val = 1 := by
    rw [← Finset.sum_attach (T.labels j) w,← Finset.sum_attach (T.labels i) w] at eq
    change ∑ v ∈ (T.labels j).attach, w v.val = 1
    rw [eq]
    change ∑ v : ↥(T.labels i), w v.val = 1
    simpa [w,weight] using p.property.2
  let q : Face (T.labels j) := ⟨fun v => w v.val,pos,sum⟩
  have hw : weight q = weight p := by
    funext v
    by_cases h : v ∈ T.labels j
    · simp [weight,h,q,w]
    · simp only [weight,dif_neg h]
      exact (zero v h).symm
  exact ⟨q,(T.fibers _ _ _ _).mpr hw,fun v => by rw [hw]; exact hp v⟩

theorem exercise_4_9_3 {i j : I} {a : Finset V} (hi : a ⊆ T.labels i)
    (hj : a ⊆ T.labels j) : locus T i a = locus T j a :=
  Subset.antisymm (transportSupport T hj) (transportSupport T hi)
abbrev SameEndpointsCannotGiveParallelSides := @exercise_4_9_3

theorem exercise_4_9_4 (i j : I) (h : T.labels i ⊆ T.labels j) : i = j :=
  T.unique (Finset.eq_of_subset_of_card_le h (by rw [T.three,T.three]))
abbrev ConeSheetsCannotShareAllCorners := @exercise_4_9_4

theorem exercise_4_9_5 {i j : I} (hne : i ≠ j) {a b : Finset V}
    (ha : a.card = 2) (hb : b.card = 2)
    (hia : a ⊆ T.labels i) (hja : a ⊆ T.labels j)
    (hib : b ⊆ T.labels i) (hjb : b ⊆ T.labels j) : a = b := by
  have hc := (p080_l02 T i j).2 hne
  exact (Finset.eq_of_subset_of_card_le (Finset.subset_inter hia hja)
    (hc.trans ha.ge)).trans
    (Finset.eq_of_subset_of_card_le (Finset.subset_inter hib hjb) (hc.trans hb.ge)).symm
abbrev SharingTwoSidesForcesSameName := @exercise_4_9_5

end
end Kinsey.TopologyOfSurfaces.Chapter04

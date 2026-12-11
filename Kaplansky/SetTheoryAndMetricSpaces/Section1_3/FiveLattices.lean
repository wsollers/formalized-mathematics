import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.FourOrders

/-! Five-element lattices, Section 1.3 Exercise 8 (PDF 27).
Adjoin bottom 0 and top 4 to each of the five three-element orders.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u v

def fiveRelation (r : Fin 3 → Fin 3 → Prop) (i j : Fin 5) : Prop :=
  match i.val, j.val with
  | 0, _ => True
  | _, 4 => True
  | 1, 1 => r 0 0
  | 1, 2 => r 0 1
  | 1, 3 => r 0 2
  | 2, 1 => r 1 0
  | 2, 2 => r 1 1
  | 2, 3 => r 1 2
  | 3, 1 => r 2 0
  | 3, 2 => r 2 1
  | 3, 3 => r 2 2
  | _, _ => False

instance fiveRelationDecidable (r : Fin 3 → Fin 3 → Prop) [DecidableRel r] (i j : Fin 5) :
    Decidable (fiveRelation r i j) := by unfold fiveRelation; split <;> infer_instance

def fiveMiddle (i : Fin 3) : Fin 5 := ⟨i.val + 1, by omega⟩

theorem fiveMiddleInjective (i j : Fin 3) (h : fiveMiddle i = fiveMiddle j) : i = j := by
  have he := congrArg Fin.val h
  apply Fin.ext
  change i.val + 1 = j.val + 1 at he
  omega

def fiveMap (a b c d e : Fin 5) (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def fiveLift (f : Fin 3 → Fin 3) : Fin 5 → Fin 5 :=
  fiveMap 0 (fiveMiddle (f 0)) (fiveMiddle (f 1)) (fiveMiddle (f 2)) 4

theorem fiveCases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

theorem fiveEndpointEnumeration : ∀ a e : Fin 5, a ≠ e → ∃ b c d : Fin 5,
    (∀ i j, fiveMap a b c d e i = fiveMap a b c d e j → i = j) ∧
    (∀ j, ∃ i, fiveMap a b c d e i = j) := by decide

theorem fiveLiftBijectionCertificate : ∀ a b c : Fin 3,
    (∀ i j, threeMap a b c i = threeMap a b c j → i = j) →
    (∀ i j, fiveMap 0 (fiveMiddle a) (fiveMiddle b) (fiveMiddle c) 4 i =
      fiveMap 0 (fiveMiddle a) (fiveMiddle b) (fiveMiddle c) 4 j → i = j) ∧
    (∀ j, ∃ i, fiveMap 0 (fiveMiddle a) (fiveMiddle b) (fiveMiddle c) 4 i = j) := by decide

theorem fiveLiftBijection (f : Fin 3 → Fin 3) (hf : ∀ i j, f i = f j → i = j) :
    (∀ i j, fiveLift f i = fiveLift f j → i = j) ∧
    (∀ j, ∃ i, fiveLift f i = j) := by
  apply fiveLiftBijectionCertificate (f 0) (f 1) (f 2)
  have hm : ∀ i, threeMap (f 0) (f 1) (f 2) i = f i := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> rfl
  intro i j h
  exact hf i j (by simpa only [hm] using h)

theorem fiveRelationMiddle (r : Fin 3 → Fin 3 → Prop) (i j : Fin 3) :
    fiveRelation r (fiveMiddle i) (fiveMiddle j) ↔ r i j := by
  have hi : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by intro a; omega
  rcases hi i with rfl | rfl | rfl <;> rcases hi j with rfl | rfl | rfl <;> rfl

theorem fiveLiftRelation (P Q : PartialOrderData (Fin 3)) (f : OrderIsomorphism P Q) :
    ∀ i j, fiveRelation Q.le (fiveLift f.toFun i) (fiveLift f.toFun j) ↔ fiveRelation P.le i j := by
  have hmid := fiveRelationMiddle Q.le
  have hb : ∀ a, fiveRelation Q.le 0 a := by intro a; trivial
  have ht : ∀ a, fiveRelation Q.le a 4 := by
    intro a; rcases fiveCases a with rfl | rfl | rfl | rfl | rfl <;> trivial
  have hmb : ∀ a, ¬ fiveRelation Q.le (fiveMiddle a) 0 := by
    intro a; have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha with rfl | rfl | rfl <;> exact id
  have htm : ∀ a, ¬ fiveRelation Q.le 4 (fiveMiddle a) := by
    intro a; have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha with rfl | rfl | rfl <;> exact id
  intro i j
  rcases fiveCases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fiveCases j with rfl | rfl | rfl | rfl | rfl
  · exact iff_true_intro (hb _)
  · exact iff_true_intro (hb _)
  · exact iff_true_intro (hb _)
  · exact iff_true_intro (hb _)
  · exact iff_true_intro (hb _)
  · exact iff_false_intro (hmb _)
  · exact (hmid (f.toFun 0) (f.toFun 0)).trans (f.map_le_iff 0 0)
  · exact (hmid (f.toFun 0) (f.toFun 1)).trans (f.map_le_iff 0 1)
  · exact (hmid (f.toFun 0) (f.toFun 2)).trans (f.map_le_iff 0 2)
  · exact iff_true_intro (ht _)
  · exact iff_false_intro (hmb _)
  · exact (hmid (f.toFun 1) (f.toFun 0)).trans (f.map_le_iff 1 0)
  · exact (hmid (f.toFun 1) (f.toFun 1)).trans (f.map_le_iff 1 1)
  · exact (hmid (f.toFun 1) (f.toFun 2)).trans (f.map_le_iff 1 2)
  · exact iff_true_intro (ht _)
  · exact iff_false_intro (hmb _)
  · exact (hmid (f.toFun 2) (f.toFun 0)).trans (f.map_le_iff 2 0)
  · exact (hmid (f.toFun 2) (f.toFun 1)).trans (f.map_le_iff 2 1)
  · exact (hmid (f.toFun 2) (f.toFun 2)).trans (f.map_le_iff 2 2)
  · exact iff_true_intro (ht _)
  · exact Iff.rfl
  · exact iff_false_intro (htm _)
  · exact iff_false_intro (htm _)
  · exact iff_false_intro (htm _)
  · exact iff_true_intro (ht _)

theorem fiveCanonicalValid : ∀ k : Fin 5,
    (∀ i, fiveRelation (threeRelation (threeCanonicalTable k)) i i) ∧
    (∀ i j, fiveRelation (threeRelation (threeCanonicalTable k)) i j →
      fiveRelation (threeRelation (threeCanonicalTable k)) j i → i = j) ∧
    (∀ i j l, fiveRelation (threeRelation (threeCanonicalTable k)) i j →
      fiveRelation (threeRelation (threeCanonicalTable k)) j l →
      fiveRelation (threeRelation (threeCanonicalTable k)) i l) := by decide

def fiveCanonicalOrder (k : Fin 5) : PartialOrderData (Fin 5) where
  le := fiveRelation (threeRelation (threeCanonicalTable k))
  refl := (fiveCanonicalValid k).1
  antisymm := (fiveCanonicalValid k).2.1 _ _
  trans := (fiveCanonicalValid k).2.2 _ _ _

theorem fiveReconstruction {α : Type u} (P : PartialOrderData α)
    (e : Fin 5 → α) (hinj : ∀ i j, e i = e j → i = j)
    (hb : bottomElement P (e 0)) (ht : topElement P (e 4)) : ∀ i j,
    fiveRelation (fun a b => P.le (e (fiveMiddle a)) (e (fiveMiddle b))) i j ↔
      P.le (e i) (e j) := by
  have hlo : ∀ i, P.le (e i) (e 0) → i = 0 := fun i h => hinj i 0 (P.antisymm h (hb _))
  have hup : ∀ j, P.le (e 4) (e j) → (4 : Fin 5) = j := fun j h => hinj 4 j (P.antisymm h (ht _))
  intro i j
  rcases fiveCases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fiveCases j with rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ => hb _, fun _ => trivial⟩
  · exact ⟨fun _ => hb _, fun _ => trivial⟩
  · exact ⟨fun _ => hb _, fun _ => trivial⟩
  · exact ⟨fun _ => hb _, fun _ => trivial⟩
  · exact ⟨fun _ => hb _, fun _ => trivial⟩
  · exact ⟨False.elim, fun h => (by decide : (1 : Fin 5) ≠ 0) (hlo 1 h)⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact ⟨fun _ => ht _, fun _ => trivial⟩
  · exact ⟨False.elim, fun h => (by decide : (2 : Fin 5) ≠ 0) (hlo 2 h)⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact ⟨fun _ => ht _, fun _ => trivial⟩
  · exact ⟨False.elim, fun h => (by decide : (3 : Fin 5) ≠ 0) (hlo 3 h)⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact ⟨fun _ => ht _, fun _ => trivial⟩
  · exact ⟨False.elim, fun h => (by decide : (4 : Fin 5) ≠ 0) (hlo 4 h)⟩
  · exact ⟨False.elim, fun h => (by decide : (4 : Fin 5) ≠ 1) (hup 1 h)⟩
  · exact ⟨False.elim, fun h => (by decide : (4 : Fin 5) ≠ 2) (hup 2 h)⟩
  · exact ⟨False.elim, fun h => (by decide : (4 : Fin 5) ≠ 3) (hup 3 h)⟩
  · exact ⟨fun _ => ht _, fun _ => trivial⟩

theorem fiveBoundedClassification {α : Type u} (P : PartialOrderData α)
    (e : Fin 5 → α) (hinj : ∀ i j, e i = e j → i = j)
    (hsurj : ∀ a, ∃ i, e i = a)
    (hb : bottomElement P (e 0)) (ht : topElement P (e 4)) :
    ∃ k, Nonempty (OrderIsomorphism (fiveCanonicalOrder k) P) := by
  let Q : PartialOrderData (Fin 3) := {
    le := fun i j => P.le (e (fiveMiddle i)) (e (fiveMiddle j))
    refl := fun _ => P.refl _
    antisymm := fun h h' => fiveMiddleInjective _ _ (hinj _ _ (P.antisymm h h'))
    trans := P.trans }
  obtain ⟨k, ⟨f⟩⟩ := threeOrderClassification Q
  obtain ⟨hfi, hfs⟩ := fiveLiftBijection f.toFun f.injective
  refine ⟨k, ⟨⟨fun i => e (fiveLift f.toFun i), ?_, ?_, ?_⟩⟩⟩
  · intro i j h
    exact hfi i j (hinj _ _ h)
  · intro a
    obtain ⟨i, hi⟩ := hsurj a
    obtain ⟨j, hj⟩ := hfs i
    exact ⟨j, by rw [hj, hi]⟩
  · intro i j
    exact (fiveReconstruction P e hinj hb ht _ _).symm.trans
      (fiveLiftRelation (threeCanonicalOrder k) Q f i j)

theorem fiveFinLatticeClassification (P : PartialOrderData (Fin 5)) (hl : lattice P) :
    ∃ k, Nonempty (OrderIsomorphism (fiveCanonicalOrder k) P) := by
  classical
  obtain ⟨⟨t, ht⟩, b, hb⟩ := nonemptyFiniteSubsetHasBounds (chooseLatticeOperations P hl)
    (fun _ => True) ⟨0, [1, 2, 3, 4], by
      intro x
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun _ => fiveCases x, fun _ => trivial⟩⟩
  have hne : b ≠ t := by
    intro he
    subst t
    have h01 : (0 : Fin 5) = 1 := P.antisymm
      (P.trans (ht.1 0 trivial) (hb.1 1 trivial))
      (P.trans (ht.1 1 trivial) (hb.1 0 trivial))
    exact (by decide : (0 : Fin 5) ≠ 1) h01
  obtain ⟨x, y, z, hi, hs⟩ := fiveEndpointEnumeration b t hne
  exact fiveBoundedClassification P (fiveMap b x y z t) hi hs
    (fun a => hb.1 a trivial) (fun a => ht.1 a trivial)

theorem fiveCanonicalEndpoints : ∀ k : Fin 5,
    bottomElement (fiveCanonicalOrder k) 0 ∧ topElement (fiveCanonicalOrder k) 4 := by
  unfold bottomElement topElement fiveCanonicalOrder
  decide

theorem fiveFixedEndpointDistinct : ∀ k l : Fin 5, ∀ x y z : Fin 5,
    (∀ i j, fiveMap 0 x y z 4 i = fiveMap 0 x y z 4 j → i = j) →
    (∀ i j, fiveRelation (threeRelation (threeCanonicalTable l))
      (fiveMap 0 x y z 4 i) (fiveMap 0 x y z 4 j) ↔
      fiveRelation (threeRelation (threeCanonicalTable k)) i j) → k = l := by decide

theorem fiveCanonicalDistinct (k l : Fin 5)
    (h : Nonempty (OrderIsomorphism (fiveCanonicalOrder k) (fiveCanonicalOrder l))) : k = l := by
  obtain ⟨f⟩ := h
  have hb : f.toFun 0 = 0 := by
    obtain ⟨a, ha⟩ := f.surjective 0
    apply (fiveCanonicalOrder l).antisymm
    · simpa only [ha] using (f.map_le_iff 0 a).mpr ((fiveCanonicalEndpoints k).1 a)
    · exact (fiveCanonicalEndpoints l).1 _
  have ht : f.toFun 4 = 4 := by
    obtain ⟨a, ha⟩ := f.surjective 4
    apply (fiveCanonicalOrder l).antisymm
    · exact (fiveCanonicalEndpoints l).2 _
    · simpa only [ha] using (f.map_le_iff a 4).mpr ((fiveCanonicalEndpoints k).2 a)
  have hm : ∀ i, fiveMap 0 (f.toFun 1) (f.toFun 2) (f.toFun 3) 4 i = f.toFun i := by
    intro i
    rcases fiveCases i with rfl | rfl | rfl | rfl | rfl
    · exact hb.symm
    · rfl
    · rfl
    · rfl
    · exact ht.symm
  apply fiveFixedEndpointDistinct k l (f.toFun 1) (f.toFun 2) (f.toFun 3)
  · intro i j h
    exact f.injective i j (by simpa only [hm] using h)
  · intro i j
    simpa only [hm, fiveCanonicalOrder] using f.map_le_iff i j

theorem orderIsomorphismReflectsLattice {α : Type u} {β : Type v}
    {P : PartialOrderData α} {Q : PartialOrderData β} (f : OrderIsomorphism P Q)
    (hl : lattice Q) : lattice P := by
  intro a b
  obtain ⟨⟨u, hu⟩, l, hl⟩ := hl (f.toFun a) (f.toFun b)
  obtain ⟨u', rfl⟩ := f.surjective u
  obtain ⟨l', rfl⟩ := f.surjective l
  constructor
  · refine ⟨u', ?_, ?_⟩
    · intro x hx
      apply (f.map_le_iff x u').mp
      exact hu.1 (f.toFun x) (hx.elim (fun h => Or.inl (congrArg f.toFun h))
        (fun h => Or.inr (congrArg f.toFun h)))
    · intro v hv
      apply (f.map_le_iff u' v).mp
      apply hu.2 (f.toFun v)
      intro y hy
      rcases hy with rfl | rfl
      · exact (f.map_le_iff a v).mpr (hv a (Or.inl rfl))
      · exact (f.map_le_iff b v).mpr (hv b (Or.inr rfl))
  · refine ⟨l', ?_, ?_⟩
    · intro x hx
      apply (f.map_le_iff l' x).mp
      exact hl.1 (f.toFun x) (hx.elim (fun h => Or.inl (congrArg f.toFun h))
        (fun h => Or.inr (congrArg f.toFun h)))
    · intro v hv
      apply (f.map_le_iff v l').mp
      apply hl.2 (f.toFun v)
      intro y hy
      rcases hy with rfl | rfl
      · exact (f.map_le_iff v a).mpr (hv a (Or.inl rfl))
      · exact (f.map_le_iff v b).mpr (hv b (Or.inr rfl))

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3

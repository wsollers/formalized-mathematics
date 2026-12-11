import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.SmallOrders
/-! Three-element orders, printed 10 (PDF 24, lines 24-25 and Figure 4).
Six Boolean entries encode the off-diagonal comparisons. Finite enumeration
is proved by kernel-checked decide, then transported to any three-element carrier.
-/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u

abbrev ThreeTable := Bool × Bool × Bool × Bool × Bool × Bool

def threeRelation (t : ThreeTable) (i j : Fin 3) : Prop :=
  (match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 => true
  | 0, 1 => t.1
  | 0, 2 => t.2.1
  | 1, 0 => t.2.2.1
  | 1, 2 => t.2.2.2.1
  | 2, 0 => t.2.2.2.2.1
  | 2, 1 => t.2.2.2.2.2
  | _, _ => false) = true

instance threeRelationDecidable (t : ThreeTable) (i j : Fin 3) :
    Decidable (threeRelation t i j) := inferInstanceAs (Decidable (_ = true))

def threeTableValid (t : ThreeTable) : Prop :=
  (∀ i, threeRelation t i i) ∧
  (∀ i j, threeRelation t i j → threeRelation t j i → i = j) ∧
  (∀ i j k, threeRelation t i j → threeRelation t j k → threeRelation t i k)

instance threeTableValidDecidable (t : ThreeTable) : Decidable (threeTableValid t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Antichain, one edge, one minimum, one maximum, and chain. -/
def threeCanonicalTable (k : Fin 5) : ThreeTable :=
  match k.val with
  | 0 => (false, false, false, false, false, false)
  | 1 => (true, false, false, false, false, false)
  | 2 => (true, true, false, false, false, false)
  | 3 => (false, true, false, true, false, false)
  | _ => (true, true, false, true, false, false)

def threeMap (x y z : Fin 3) (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => x
  | 1 => y
  | _ => z

theorem threeCanonicalValid : ∀ k, threeTableValid (threeCanonicalTable k) := by decide

def threeCanonicalOrder (k : Fin 5) : PartialOrderData (Fin 3) where
  le := threeRelation (threeCanonicalTable k)
  refl := (threeCanonicalValid k).1
  antisymm := (threeCanonicalValid k).2.1 _ _
  trans := (threeCanonicalValid k).2.2 _ _ _

theorem threeTableClassification : ∀ a b c d e f : Bool,
    threeTableValid (a,b,c,d,e,f) →
    ∃ k : Fin 5, ∃ x y z : Fin 3,
      (∀ i j, threeMap x y z i = threeMap x y z j → i = j) ∧
      (∀ j, ∃ i, threeMap x y z i = j) ∧
      (∀ i j, threeRelation (a,b,c,d,e,f) (threeMap x y z i) (threeMap x y z j) ↔
        threeRelation (threeCanonicalTable k) i j) := by decide

theorem threeTableDistinct : ∀ k l : Fin 5, ∀ x y z : Fin 3,
    (∀ i j, threeMap x y z i = threeMap x y z j → i = j) →
    (∀ i j, threeRelation (threeCanonicalTable l) (threeMap x y z i) (threeMap x y z j) ↔
      threeRelation (threeCanonicalTable k) i j) → k = l := by decide

theorem threeOrderClassification (P : PartialOrderData (Fin 3)) :
    ∃ k, Nonempty (OrderIsomorphism (threeCanonicalOrder k) P) := by
  classical
  let t : ThreeTable := (decide (P.le 0 1), decide (P.le 0 2), decide (P.le 1 0),
    decide (P.le 1 2), decide (P.le 2 0), decide (P.le 2 1))
  have hi : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by intro i; omega
  have hr : ∀ i j, threeRelation t i j ↔ P.le i j := by
    intro i j
    rcases hi i with rfl | rfl | rfl <;> rcases hi j with rfl | rfl | rfl <;>
      simp [threeRelation, t, P.refl]
  have hv : threeTableValid t := by
    refine ⟨fun i => (hr i i).mpr (P.refl i), ?_, ?_⟩
    · intro i j h h'
      exact P.antisymm ((hr i j).mp h) ((hr j i).mp h')
    · intro i j k h h'
      exact (hr i k).mpr (P.trans ((hr i j).mp h) ((hr j k).mp h'))
  obtain ⟨k, x, y, z, hinj, hsurj, hmap⟩ :=
    threeTableClassification t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 hv
  exact ⟨k, ⟨⟨threeMap x y z, hinj, hsurj,
    fun i j => (hr _ _).symm.trans (hmap i j)⟩⟩⟩

theorem threeCanonicalOrdersDistinct (k l : Fin 5)
    (h : Nonempty (OrderIsomorphism (threeCanonicalOrder k) (threeCanonicalOrder l))) :
    k = l := by
  obtain ⟨f⟩ := h
  have hm : ∀ i, threeMap (f.toFun 0) (f.toFun 1) (f.toFun 2) i = f.toFun i := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> rfl
  apply threeTableDistinct k l (f.toFun 0) (f.toFun 1) (f.toFun 2)
  · intro i j h
    exact f.injective i j (by simpa only [hm] using h)
  · intro i j
    simpa only [hm, threeCanonicalOrder] using f.map_le_iff i j

/-- An exhaustive bijection from Fin 3 states the exact cardinality hypothesis. -/
theorem threeElementPartialOrders {α : Type u} (P : PartialOrderData α)
    (e : Fin 3 → α) (hinj : ∀ i j, e i = e j → i = j)
    (hsurj : ∀ a, ∃ i, e i = a) :
    (∃ k, Nonempty (OrderIsomorphism (threeCanonicalOrder k) P)) ∧
    (∀ k l, Nonempty (OrderIsomorphism (threeCanonicalOrder k) (threeCanonicalOrder l)) →
      k = l) := by
  let Q : PartialOrderData (Fin 3) := {
    le := fun i j => P.le (e i) (e j)
    refl := fun i => P.refl (e i)
    antisymm := fun h h' => hinj _ _ (P.antisymm h h')
    trans := P.trans }
  obtain ⟨k, ⟨f⟩⟩ := threeOrderClassification Q
  refine ⟨⟨k, ⟨⟨fun i => e (f.toFun i), ?_, ?_, f.map_le_iff⟩⟩⟩,
    threeCanonicalOrdersDistinct⟩
  · intro i j h
    exact f.injective i j (hinj _ _ h)
  · intro a
    obtain ⟨i, hi⟩ := hsurj a
    obtain ⟨j, hj⟩ := f.surjective i
    exact ⟨j, by rw [hj, hi]⟩
abbrev ThreeElementPartialOrders := @threeElementPartialOrders

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3

import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.AntichainDecomposition

/-! Exercise 7, printed 13 (PDF 27). Sixteen four-element order types.
Generated representative tables are certified by kernel-checked finite proofs.
The companion SVG shows their Hasse diagrams with the same indices.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u

abbrev FourTable := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

def fourRelation (t : FourTable) (i j : Fin 4) : Prop :=
  (match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => true
  | 0, 1 => t.1
  | 0, 2 => t.2.1
  | 0, 3 => t.2.2.1
  | 1, 0 => t.2.2.2.1
  | 1, 2 => t.2.2.2.2.1
  | 1, 3 => t.2.2.2.2.2.1
  | 2, 0 => t.2.2.2.2.2.2.1
  | 2, 1 => t.2.2.2.2.2.2.2.1
  | 2, 3 => t.2.2.2.2.2.2.2.2.1
  | 3, 0 => t.2.2.2.2.2.2.2.2.2.1
  | 3, 1 => t.2.2.2.2.2.2.2.2.2.2.1
  | 3, 2 => t.2.2.2.2.2.2.2.2.2.2.2
  | _, _ => false) = true

instance fourRelationDecidable (t : FourTable) (i j : Fin 4) :
    Decidable (fourRelation t i j) := inferInstanceAs (Decidable (_ = true))

def fourTableValid (t : FourTable) : Prop :=
  (∀ i, fourRelation t i i) ∧
  (∀ i j, fourRelation t i j → fourRelation t j i → i = j) ∧
  (∀ i j k, fourRelation t i j → fourRelation t j k → fourRelation t i k)

instance fourTableValidDecidable (t : FourTable) : Decidable (fourTableValid t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def fourCanonicalTable (k : Fin 16) : FourTable :=
  match k.val with
  | 0 => (false, false, false, false, false, false, false, false, false, false, false, false)
  | 1 => (true, false, false, false, false, false, false, false, false, false, false, false)
  | 2 => (true, true, false, false, false, false, false, false, false, false, false, false)
  | 3 => (true, true, true, false, false, false, false, false, false, false, false, false)
  | 4 => (false, true, false, false, true, false, false, false, false, false, false, false)
  | 5 => (true, true, false, false, true, false, false, false, false, false, false, false)
  | 6 => (false, false, true, false, true, false, false, false, false, false, false, false)
  | 7 => (false, true, true, false, true, false, false, false, false, false, false, false)
  | 8 => (true, true, true, false, true, false, false, false, false, false, false, false)
  | 9 => (false, true, true, false, true, true, false, false, false, false, false, false)
  | 10 => (true, true, true, false, true, true, false, false, false, false, false, false)
  | 11 => (false, false, true, false, false, true, false, false, true, false, false, false)
  | 12 => (true, false, true, false, false, true, false, false, true, false, false, false)
  | 13 => (true, true, true, false, false, true, false, false, true, false, false, false)
  | 14 => (false, true, true, false, true, true, false, false, true, false, false, false)
  | _ => (true, true, true, false, true, true, false, false, true, false, false, false)

def fourMap (x y z w : Fin 4) (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => x
  | 1 => y
  | 2 => z
  | _ => w

theorem fourCanonicalValid : ∀ k, fourTableValid (fourCanonicalTable k) := by decide

def fourCanonicalOrder (k : Fin 16) : PartialOrderData (Fin 4) where
  le := fourRelation (fourCanonicalTable k)
  refl := (fourCanonicalValid k).1
  antisymm := (fourCanonicalValid k).2.1 _ _
  trans := (fourCanonicalValid k).2.2 _ _ _

def fourTableWitness (t : FourTable) : Fin 16 × Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  match t with
  | (false, false, false, false, false, false, false, false, false, false, false, false) => (0, 0, 1, 2, 3)
  | (true, false, false, false, false, false, false, false, false, false, false, false) => (1, 0, 1, 2, 3)
  | (false, true, false, false, false, false, false, false, false, false, false, false) => (1, 0, 2, 1, 3)
  | (true, true, false, false, false, false, false, false, false, false, false, false) => (2, 0, 1, 2, 3)
  | (false, false, true, false, false, false, false, false, false, false, false, false) => (1, 0, 3, 1, 2)
  | (true, false, true, false, false, false, false, false, false, false, false, false) => (2, 0, 1, 3, 2)
  | (false, true, true, false, false, false, false, false, false, false, false, false) => (2, 0, 2, 3, 1)
  | (true, true, true, false, false, false, false, false, false, false, false, false) => (3, 0, 1, 2, 3)
  | (false, false, false, true, false, false, false, false, false, false, false, false) => (1, 1, 0, 2, 3)
  | (false, false, false, false, true, false, false, false, false, false, false, false) => (1, 1, 2, 0, 3)
  | (false, true, false, false, true, false, false, false, false, false, false, false) => (4, 0, 1, 2, 3)
  | (true, true, false, false, true, false, false, false, false, false, false, false) => (5, 0, 1, 2, 3)
  | (false, false, true, false, true, false, false, false, false, false, false, false) => (6, 0, 1, 2, 3)
  | (false, true, true, false, true, false, false, false, false, false, false, false) => (7, 0, 1, 2, 3)
  | (true, true, true, false, true, false, false, false, false, false, false, false) => (8, 0, 1, 2, 3)
  | (false, false, false, true, true, false, false, false, false, false, false, false) => (2, 1, 0, 2, 3)
  | (false, true, false, true, true, false, false, false, false, false, false, false) => (5, 1, 0, 2, 3)
  | (false, false, false, false, false, true, false, false, false, false, false, false) => (1, 1, 3, 0, 2)
  | (false, true, false, false, false, true, false, false, false, false, false, false) => (6, 0, 1, 3, 2)
  | (false, false, true, false, false, true, false, false, false, false, false, false) => (4, 0, 1, 3, 2)
  | (true, false, true, false, false, true, false, false, false, false, false, false) => (5, 0, 1, 3, 2)
  | (false, true, true, false, false, true, false, false, false, false, false, false) => (7, 0, 1, 3, 2)
  | (true, true, true, false, false, true, false, false, false, false, false, false) => (8, 0, 1, 3, 2)
  | (false, false, false, true, false, true, false, false, false, false, false, false) => (2, 1, 0, 3, 2)
  | (false, false, true, true, false, true, false, false, false, false, false, false) => (5, 1, 0, 3, 2)
  | (false, false, false, false, true, true, false, false, false, false, false, false) => (2, 1, 2, 3, 0)
  | (false, true, false, false, true, true, false, false, false, false, false, false) => (7, 1, 0, 2, 3)
  | (false, false, true, false, true, true, false, false, false, false, false, false) => (7, 1, 0, 3, 2)
  | (false, true, true, false, true, true, false, false, false, false, false, false) => (9, 0, 1, 2, 3)
  | (true, true, true, false, true, true, false, false, false, false, false, false) => (10, 0, 1, 2, 3)
  | (false, false, false, true, true, true, false, false, false, false, false, false) => (3, 1, 0, 2, 3)
  | (false, true, false, true, true, true, false, false, false, false, false, false) => (8, 1, 0, 2, 3)
  | (false, false, true, true, true, true, false, false, false, false, false, false) => (8, 1, 0, 3, 2)
  | (false, true, true, true, true, true, false, false, false, false, false, false) => (10, 1, 0, 2, 3)
  | (false, false, false, false, false, false, true, false, false, false, false, false) => (1, 2, 0, 1, 3)
  | (false, false, false, true, false, false, true, false, false, false, false, false) => (4, 1, 2, 0, 3)
  | (false, false, false, true, true, false, true, false, false, false, false, false) => (5, 1, 2, 0, 3)
  | (false, false, false, false, false, true, true, false, false, false, false, false) => (6, 1, 2, 0, 3)
  | (false, false, false, true, false, true, true, false, false, false, false, false) => (7, 1, 2, 0, 3)
  | (false, false, false, true, true, true, true, false, false, false, false, false) => (8, 1, 2, 0, 3)
  | (false, false, false, false, false, false, false, true, false, false, false, false) => (1, 2, 1, 0, 3)
  | (true, false, false, false, false, false, false, true, false, false, false, false) => (4, 0, 2, 1, 3)
  | (true, true, false, false, false, false, false, true, false, false, false, false) => (5, 0, 2, 1, 3)
  | (false, false, true, false, false, false, false, true, false, false, false, false) => (6, 0, 2, 1, 3)
  | (true, false, true, false, false, false, false, true, false, false, false, false) => (7, 0, 2, 1, 3)
  | (true, true, true, false, false, false, false, true, false, false, false, false) => (8, 0, 2, 1, 3)
  | (false, false, false, false, false, false, true, true, false, false, false, false) => (2, 2, 0, 1, 3)
  | (true, false, false, false, false, false, true, true, false, false, false, false) => (5, 2, 0, 1, 3)
  | (false, false, false, true, false, false, true, true, false, false, false, false) => (5, 2, 1, 0, 3)
  | (false, false, false, false, false, false, false, false, true, false, false, false) => (1, 2, 3, 0, 1)
  | (true, false, false, false, false, false, false, false, true, false, false, false) => (6, 0, 2, 3, 1)
  | (false, false, true, false, false, false, false, false, true, false, false, false) => (4, 0, 2, 3, 1)
  | (true, false, true, false, false, false, false, false, true, false, false, false) => (7, 0, 2, 3, 1)
  | (false, true, true, false, false, false, false, false, true, false, false, false) => (5, 0, 2, 3, 1)
  | (true, true, true, false, false, false, false, false, true, false, false, false) => (8, 0, 2, 3, 1)
  | (false, false, false, true, false, false, false, false, true, false, false, false) => (6, 1, 2, 3, 0)
  | (false, false, false, false, false, true, false, false, true, false, false, false) => (4, 1, 2, 3, 0)
  | (false, false, true, false, false, true, false, false, true, false, false, false) => (11, 0, 1, 2, 3)
  | (true, false, true, false, false, true, false, false, true, false, false, false) => (12, 0, 1, 2, 3)
  | (false, true, true, false, false, true, false, false, true, false, false, false) => (12, 0, 2, 1, 3)
  | (true, true, true, false, false, true, false, false, true, false, false, false) => (13, 0, 1, 2, 3)
  | (false, false, false, true, false, true, false, false, true, false, false, false) => (7, 1, 2, 3, 0)
  | (false, false, true, true, false, true, false, false, true, false, false, false) => (12, 1, 0, 2, 3)
  | (false, false, false, false, true, true, false, false, true, false, false, false) => (5, 1, 2, 3, 0)
  | (false, false, true, false, true, true, false, false, true, false, false, false) => (12, 1, 2, 0, 3)
  | (false, true, true, false, true, true, false, false, true, false, false, false) => (14, 0, 1, 2, 3)
  | (true, true, true, false, true, true, false, false, true, false, false, false) => (15, 0, 1, 2, 3)
  | (false, false, false, true, true, true, false, false, true, false, false, false) => (8, 1, 2, 3, 0)
  | (false, false, true, true, true, true, false, false, true, false, false, false) => (13, 1, 0, 2, 3)
  | (false, true, true, true, true, true, false, false, true, false, false, false) => (15, 1, 0, 2, 3)
  | (false, false, false, false, false, false, true, false, true, false, false, false) => (2, 2, 0, 3, 1)
  | (false, false, true, false, false, false, true, false, true, false, false, false) => (5, 2, 0, 3, 1)
  | (false, false, false, true, false, false, true, false, true, false, false, false) => (7, 2, 1, 0, 3)
  | (false, false, false, false, false, true, true, false, true, false, false, false) => (7, 2, 1, 3, 0)
  | (false, false, true, false, false, true, true, false, true, false, false, false) => (12, 2, 0, 1, 3)
  | (false, false, false, true, false, true, true, false, true, false, false, false) => (9, 1, 2, 0, 3)
  | (false, false, true, true, false, true, true, false, true, false, false, false) => (14, 1, 2, 0, 3)
  | (false, false, false, true, true, true, true, false, true, false, false, false) => (10, 1, 2, 0, 3)
  | (false, false, true, true, true, true, true, false, true, false, false, false) => (15, 1, 2, 0, 3)
  | (false, false, false, false, false, false, false, true, true, false, false, false) => (2, 2, 1, 3, 0)
  | (true, false, false, false, false, false, false, true, true, false, false, false) => (7, 2, 0, 1, 3)
  | (false, false, true, false, false, false, false, true, true, false, false, false) => (7, 2, 0, 3, 1)
  | (true, false, true, false, false, false, false, true, true, false, false, false) => (9, 0, 2, 1, 3)
  | (true, true, true, false, false, false, false, true, true, false, false, false) => (10, 0, 2, 1, 3)
  | (false, false, false, false, false, true, false, true, true, false, false, false) => (5, 2, 1, 3, 0)
  | (false, false, true, false, false, true, false, true, true, false, false, false) => (12, 2, 1, 0, 3)
  | (true, false, true, false, false, true, false, true, true, false, false, false) => (14, 0, 2, 1, 3)
  | (true, true, true, false, false, true, false, true, true, false, false, false) => (15, 0, 2, 1, 3)
  | (false, false, false, false, false, false, true, true, true, false, false, false) => (3, 2, 0, 1, 3)
  | (true, false, false, false, false, false, true, true, true, false, false, false) => (8, 2, 0, 1, 3)
  | (false, false, true, false, false, false, true, true, true, false, false, false) => (8, 2, 0, 3, 1)
  | (true, false, true, false, false, false, true, true, true, false, false, false) => (10, 2, 0, 1, 3)
  | (false, false, false, true, false, false, true, true, true, false, false, false) => (8, 2, 1, 0, 3)
  | (false, false, false, false, false, true, true, true, true, false, false, false) => (8, 2, 1, 3, 0)
  | (false, false, true, false, false, true, true, true, true, false, false, false) => (13, 2, 0, 1, 3)
  | (true, false, true, false, false, true, true, true, true, false, false, false) => (15, 2, 0, 1, 3)
  | (false, false, false, true, false, true, true, true, true, false, false, false) => (10, 2, 1, 0, 3)
  | (false, false, true, true, false, true, true, true, true, false, false, false) => (15, 2, 1, 0, 3)
  | (false, false, false, false, false, false, false, false, false, true, false, false) => (1, 3, 0, 1, 2)
  | (false, false, false, true, false, false, false, false, false, true, false, false) => (4, 1, 3, 0, 2)
  | (false, false, false, false, true, false, false, false, false, true, false, false) => (6, 1, 3, 0, 2)
  | (false, false, false, true, true, false, false, false, false, true, false, false) => (7, 1, 3, 0, 2)
  | (false, false, false, true, false, true, false, false, false, true, false, false) => (5, 1, 3, 0, 2)
  | (false, false, false, true, true, true, false, false, false, true, false, false) => (8, 1, 3, 0, 2)
  | (false, false, false, false, false, false, true, false, false, true, false, false) => (4, 2, 3, 0, 1)
  | (false, false, false, true, false, false, true, false, false, true, false, false) => (11, 1, 2, 3, 0)
  | (false, false, false, true, true, false, true, false, false, true, false, false) => (12, 1, 2, 3, 0)
  | (false, false, false, true, false, true, true, false, false, true, false, false) => (12, 1, 3, 2, 0)
  | (false, false, false, true, true, true, true, false, false, true, false, false) => (13, 1, 2, 3, 0)
  | (false, false, false, false, false, false, false, true, false, true, false, false) => (6, 2, 3, 0, 1)
  | (false, false, false, false, false, false, true, true, false, true, false, false) => (7, 2, 3, 0, 1)
  | (false, false, false, true, false, false, true, true, false, true, false, false) => (12, 2, 1, 3, 0)
  | (false, false, false, false, false, false, true, false, true, true, false, false) => (5, 2, 3, 0, 1)
  | (false, false, false, true, false, false, true, false, true, true, false, false) => (12, 2, 3, 1, 0)
  | (false, false, false, true, false, true, true, false, true, true, false, false) => (14, 1, 2, 3, 0)
  | (false, false, false, true, true, true, true, false, true, true, false, false) => (15, 1, 2, 3, 0)
  | (false, false, false, false, false, false, true, true, true, true, false, false) => (8, 2, 3, 0, 1)
  | (false, false, false, true, false, false, true, true, true, true, false, false) => (13, 2, 1, 3, 0)
  | (false, false, false, true, false, true, true, true, true, true, false, false) => (15, 2, 1, 3, 0)
  | (false, false, false, false, false, false, false, false, false, false, true, false) => (1, 3, 1, 0, 2)
  | (true, false, false, false, false, false, false, false, false, false, true, false) => (4, 0, 3, 1, 2)
  | (false, true, false, false, false, false, false, false, false, false, true, false) => (6, 0, 3, 1, 2)
  | (true, true, false, false, false, false, false, false, false, false, true, false) => (7, 0, 3, 1, 2)
  | (true, false, true, false, false, false, false, false, false, false, true, false) => (5, 0, 3, 1, 2)
  | (true, true, true, false, false, false, false, false, false, false, true, false) => (8, 0, 3, 1, 2)
  | (false, false, false, false, false, false, true, false, false, false, true, false) => (6, 2, 3, 1, 0)
  | (false, false, false, false, false, false, false, true, false, false, true, false) => (4, 2, 3, 1, 0)
  | (true, false, false, false, false, false, false, true, false, false, true, false) => (11, 0, 2, 3, 1)
  | (true, true, false, false, false, false, false, true, false, false, true, false) => (12, 0, 2, 3, 1)
  | (true, false, true, false, false, false, false, true, false, false, true, false) => (12, 0, 3, 2, 1)
  | (true, true, true, false, false, false, false, true, false, false, true, false) => (13, 0, 2, 3, 1)
  | (false, false, false, false, false, false, true, true, false, false, true, false) => (7, 2, 3, 1, 0)
  | (true, false, false, false, false, false, true, true, false, false, true, false) => (12, 2, 0, 3, 1)
  | (false, false, false, false, false, false, false, true, true, false, true, false) => (5, 2, 3, 1, 0)
  | (true, false, false, false, false, false, false, true, true, false, true, false) => (12, 2, 3, 0, 1)
  | (true, false, true, false, false, false, false, true, true, false, true, false) => (14, 0, 2, 3, 1)
  | (true, true, true, false, false, false, false, true, true, false, true, false) => (15, 0, 2, 3, 1)
  | (false, false, false, false, false, false, true, true, true, false, true, false) => (8, 2, 3, 1, 0)
  | (true, false, false, false, false, false, true, true, true, false, true, false) => (13, 2, 0, 3, 1)
  | (true, false, true, false, false, false, true, true, true, false, true, false) => (15, 2, 0, 3, 1)
  | (false, false, false, false, false, false, false, false, false, true, true, false) => (2, 3, 0, 1, 2)
  | (true, false, false, false, false, false, false, false, false, true, true, false) => (5, 3, 0, 1, 2)
  | (false, false, false, true, false, false, false, false, false, true, true, false) => (5, 3, 1, 0, 2)
  | (false, false, false, false, false, false, true, false, false, true, true, false) => (7, 3, 2, 0, 1)
  | (false, false, false, true, false, false, true, false, false, true, true, false) => (12, 3, 1, 2, 0)
  | (false, false, false, false, false, false, false, true, false, true, true, false) => (7, 3, 2, 1, 0)
  | (true, false, false, false, false, false, false, true, false, true, true, false) => (12, 3, 0, 2, 1)
  | (false, false, false, false, false, false, true, true, false, true, true, false) => (9, 2, 3, 0, 1)
  | (true, false, false, false, false, false, true, true, false, true, true, false) => (14, 2, 3, 0, 1)
  | (false, false, false, true, false, false, true, true, false, true, true, false) => (14, 2, 3, 1, 0)
  | (false, false, false, false, false, false, true, true, true, true, true, false) => (10, 2, 3, 0, 1)
  | (true, false, false, false, false, false, true, true, true, true, true, false) => (15, 2, 3, 0, 1)
  | (false, false, false, true, false, false, true, true, true, true, true, false) => (15, 2, 3, 1, 0)
  | (false, false, false, false, false, false, false, false, false, false, false, true) => (1, 3, 2, 0, 1)
  | (true, false, false, false, false, false, false, false, false, false, false, true) => (6, 0, 3, 2, 1)
  | (false, true, false, false, false, false, false, false, false, false, false, true) => (4, 0, 3, 2, 1)
  | (true, true, false, false, false, false, false, false, false, false, false, true) => (7, 0, 3, 2, 1)
  | (false, true, true, false, false, false, false, false, false, false, false, true) => (5, 0, 3, 2, 1)
  | (true, true, true, false, false, false, false, false, false, false, false, true) => (8, 0, 3, 2, 1)
  | (false, false, false, true, false, false, false, false, false, false, false, true) => (6, 1, 3, 2, 0)
  | (false, false, false, false, true, false, false, false, false, false, false, true) => (4, 1, 3, 2, 0)
  | (false, true, false, false, true, false, false, false, false, false, false, true) => (11, 0, 1, 3, 2)
  | (true, true, false, false, true, false, false, false, false, false, false, true) => (12, 0, 1, 3, 2)
  | (false, true, true, false, true, false, false, false, false, false, false, true) => (12, 0, 3, 1, 2)
  | (true, true, true, false, true, false, false, false, false, false, false, true) => (13, 0, 1, 3, 2)
  | (false, false, false, true, true, false, false, false, false, false, false, true) => (7, 1, 3, 2, 0)
  | (false, true, false, true, true, false, false, false, false, false, false, true) => (12, 1, 0, 3, 2)
  | (false, false, false, false, true, true, false, false, false, false, false, true) => (5, 1, 3, 2, 0)
  | (false, true, false, false, true, true, false, false, false, false, false, true) => (12, 1, 3, 0, 2)
  | (false, true, true, false, true, true, false, false, false, false, false, true) => (14, 0, 1, 3, 2)
  | (true, true, true, false, true, true, false, false, false, false, false, true) => (15, 0, 1, 3, 2)
  | (false, false, false, true, true, true, false, false, false, false, false, true) => (8, 1, 3, 2, 0)
  | (false, true, false, true, true, true, false, false, false, false, false, true) => (13, 1, 0, 3, 2)
  | (false, true, true, true, true, true, false, false, false, false, false, true) => (15, 1, 0, 3, 2)
  | (false, false, false, false, false, false, false, false, false, true, false, true) => (2, 3, 0, 2, 1)
  | (false, true, false, false, false, false, false, false, false, true, false, true) => (5, 3, 0, 2, 1)
  | (false, false, false, true, false, false, false, false, false, true, false, true) => (7, 3, 1, 0, 2)
  | (false, false, false, false, true, false, false, false, false, true, false, true) => (7, 3, 1, 2, 0)
  | (false, true, false, false, true, false, false, false, false, true, false, true) => (12, 3, 0, 1, 2)
  | (false, false, false, true, true, false, false, false, false, true, false, true) => (9, 1, 3, 0, 2)
  | (false, true, false, true, true, false, false, false, false, true, false, true) => (14, 1, 3, 0, 2)
  | (false, false, false, true, true, true, false, false, false, true, false, true) => (10, 1, 3, 0, 2)
  | (false, true, false, true, true, true, false, false, false, true, false, true) => (15, 1, 3, 0, 2)
  | (false, false, false, false, false, false, true, false, false, true, false, true) => (5, 3, 2, 0, 1)
  | (false, false, false, true, false, false, true, false, false, true, false, true) => (12, 3, 2, 1, 0)
  | (false, false, false, true, true, false, true, false, false, true, false, true) => (14, 1, 3, 2, 0)
  | (false, false, false, true, true, true, true, false, false, true, false, true) => (15, 1, 3, 2, 0)
  | (false, false, false, false, false, false, false, false, false, false, true, true) => (2, 3, 1, 2, 0)
  | (true, false, false, false, false, false, false, false, false, false, true, true) => (7, 3, 0, 1, 2)
  | (false, true, false, false, false, false, false, false, false, false, true, true) => (7, 3, 0, 2, 1)
  | (true, true, false, false, false, false, false, false, false, false, true, true) => (9, 0, 3, 1, 2)
  | (true, true, true, false, false, false, false, false, false, false, true, true) => (10, 0, 3, 1, 2)
  | (false, false, false, false, true, false, false, false, false, false, true, true) => (5, 3, 1, 2, 0)
  | (false, true, false, false, true, false, false, false, false, false, true, true) => (12, 3, 1, 0, 2)
  | (true, true, false, false, true, false, false, false, false, false, true, true) => (14, 0, 3, 1, 2)
  | (true, true, true, false, true, false, false, false, false, false, true, true) => (15, 0, 3, 1, 2)
  | (false, false, false, false, false, false, false, true, false, false, true, true) => (5, 3, 2, 1, 0)
  | (true, false, false, false, false, false, false, true, false, false, true, true) => (12, 3, 2, 0, 1)
  | (true, true, false, false, false, false, false, true, false, false, true, true) => (14, 0, 3, 2, 1)
  | (true, true, true, false, false, false, false, true, false, false, true, true) => (15, 0, 3, 2, 1)
  | (false, false, false, false, false, false, false, false, false, true, true, true) => (3, 3, 0, 1, 2)
  | (true, false, false, false, false, false, false, false, false, true, true, true) => (8, 3, 0, 1, 2)
  | (false, true, false, false, false, false, false, false, false, true, true, true) => (8, 3, 0, 2, 1)
  | (true, true, false, false, false, false, false, false, false, true, true, true) => (10, 3, 0, 1, 2)
  | (false, false, false, true, false, false, false, false, false, true, true, true) => (8, 3, 1, 0, 2)
  | (false, false, false, false, true, false, false, false, false, true, true, true) => (8, 3, 1, 2, 0)
  | (false, true, false, false, true, false, false, false, false, true, true, true) => (13, 3, 0, 1, 2)
  | (true, true, false, false, true, false, false, false, false, true, true, true) => (15, 3, 0, 1, 2)
  | (false, false, false, true, true, false, false, false, false, true, true, true) => (10, 3, 1, 0, 2)
  | (false, true, false, true, true, false, false, false, false, true, true, true) => (15, 3, 1, 0, 2)
  | (false, false, false, false, false, false, true, false, false, true, true, true) => (8, 3, 2, 0, 1)
  | (false, false, false, true, false, false, true, false, false, true, true, true) => (13, 3, 1, 2, 0)
  | (false, false, false, true, true, false, true, false, false, true, true, true) => (15, 3, 1, 2, 0)
  | (false, false, false, false, false, false, false, true, false, true, true, true) => (8, 3, 2, 1, 0)
  | (true, false, false, false, false, false, false, true, false, true, true, true) => (13, 3, 0, 2, 1)
  | (true, true, false, false, false, false, false, true, false, true, true, true) => (15, 3, 0, 2, 1)
  | (false, false, false, false, false, false, true, true, false, true, true, true) => (10, 3, 2, 0, 1)
  | (true, false, false, false, false, false, true, true, false, true, true, true) => (15, 3, 2, 0, 1)
  | (false, false, false, true, false, false, true, true, false, true, true, true) => (15, 3, 2, 1, 0)
  | _ => (0, 0, 1, 2, 3)

theorem fourTableCertificate : ∀ a b c d e f g h i j k l : Bool,
    let t : FourTable := (a,b,c,d,e,f,g,h,i,j,k,l)
    let w := fourTableWitness t
    let f := fourMap w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
    fourTableValid t →
      (∀ i j, f i = f j → i = j) ∧
      (∀ j, ∃ i, f i = j) ∧
      (∀ i j, fourRelation t (f i) (f j) ↔ fourRelation (fourCanonicalTable w.1) i j) := by decide

theorem fourTableClassification (a b c d e f g h i j k l : Bool)
    (hv : fourTableValid (a,b,c,d,e,f,g,h,i,j,k,l)) :
    ∃ q : Fin 16, ∃ x y z w : Fin 4,
      (∀ i j, fourMap x y z w i = fourMap x y z w j → i = j) ∧
      (∀ j, ∃ i, fourMap x y z w i = j) ∧
      (∀ u v, fourRelation (a,b,c,d,e,f,g,h,i,j,k,l) (fourMap x y z w u) (fourMap x y z w v) ↔
        fourRelation (fourCanonicalTable q) u v) := by
  let w := fourTableWitness (a,b,c,d,e,f,g,h,i,j,k,l)
  exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2,
    fourTableCertificate a b c d e f g h i j k l hv⟩

theorem fourTableDistinct : ∀ k l : Fin 16, ∀ x y z w : Fin 4,
    (∀ i j, fourMap x y z w i = fourMap x y z w j → i = j) →
    (∀ i j, fourRelation (fourCanonicalTable l) (fourMap x y z w i) (fourMap x y z w j) ↔
      fourRelation (fourCanonicalTable k) i j) → k = l := by decide

-- Hand-written transport proofs follow the generated finite certificates.
theorem fourOrderClassification (P : PartialOrderData (Fin 4)) :
    ∃ k, Nonempty (OrderIsomorphism (fourCanonicalOrder k) P) := by
  classical
  let t : FourTable := (decide (P.le 0 1), decide (P.le 0 2), decide (P.le 0 3), decide (P.le 1 0), decide (P.le 1 2), decide (P.le 1 3), decide (P.le 2 0), decide (P.le 2 1), decide (P.le 2 3), decide (P.le 3 0), decide (P.le 3 1), decide (P.le 3 2))
  have hi : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by intro i; omega
  have h3 : (3 : Fin 4).val = 3 := rfl
  have hr : ∀ i j, fourRelation t i j ↔ P.le i j := by
    intro i j
    rcases hi i with rfl | rfl | rfl | rfl <;> rcases hi j with rfl | rfl | rfl | rfl <;>
      simp [fourRelation, t, P.refl, h3]
  have hv : fourTableValid t := by
    refine ⟨fun i => (hr i i).mpr (P.refl i), ?_, ?_⟩
    · intro i j h h'
      exact P.antisymm ((hr i j).mp h) ((hr j i).mp h')
    · intro i j k h h'
      exact (hr i k).mpr (P.trans ((hr i j).mp h) ((hr j k).mp h'))
  obtain ⟨k, x, y, z, w, hinj, hsurj, hmap⟩ :=
    fourTableClassification t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.2 hv
  exact ⟨k, ⟨⟨fourMap x y z w, hinj, hsurj,
    fun i j => (hr _ _).symm.trans (hmap i j)⟩⟩⟩

theorem fourCanonicalOrdersDistinct (k l : Fin 16)
    (h : Nonempty (OrderIsomorphism (fourCanonicalOrder k) (fourCanonicalOrder l))) :
    k = l := by
  obtain ⟨f⟩ := h
  have hm : ∀ i, fourMap (f.toFun 0) (f.toFun 1) (f.toFun 2) (f.toFun 3) i = f.toFun i := by
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  apply fourTableDistinct k l (f.toFun 0) (f.toFun 1) (f.toFun 2) (f.toFun 3)
  · intro i j h
    exact f.injective i j (by simpa only [hm] using h)
  · intro i j
    simpa only [hm, fourCanonicalOrder] using f.map_le_iff i j

theorem fourCanonicalLattices : ∀ k : Fin 16,
    lattice (fourCanonicalOrder k) ↔ k = 13 ∨ k = 15 := by
  unfold lattice leastUpperBound greatestLowerBound upperBound lowerBound pairSet
  dsimp only [fourCanonicalOrder]
  decide

/-- An exhaustive bijection supplies the exact four-element carrier hypothesis. -/
theorem exercise_7 {α : Type u} (P : PartialOrderData α)
    (e : Fin 4 → α) (hinj : ∀ i j, e i = e j → i = j)
    (hsurj : ∀ a, ∃ i, e i = a) :
    (∃ k, Nonempty (OrderIsomorphism (fourCanonicalOrder k) P)) ∧
    (∀ k l, Nonempty (OrderIsomorphism (fourCanonicalOrder k) (fourCanonicalOrder l)) →
      k = l) ∧
    (∀ k, lattice (fourCanonicalOrder k) ↔ k = 13 ∨ k = 15) := by
  let Q : PartialOrderData (Fin 4) := {
    le := fun i j => P.le (e i) (e j)
    refl := fun i => P.refl (e i)
    antisymm := fun h h' => hinj _ _ (P.antisymm h h')
    trans := P.trans }
  obtain ⟨k, ⟨f⟩⟩ := fourOrderClassification Q
  refine ⟨⟨k, ⟨⟨fun i => e (f.toFun i), ?_, ?_, f.map_le_iff⟩⟩⟩,
    fourCanonicalOrdersDistinct, fourCanonicalLattices⟩
  · intro i j h
    exact f.injective i j (hinj _ _ h)
  · intro a
    obtain ⟨i, hi⟩ := hsurj a
    obtain ⟨j, hj⟩ := f.surjective i
    exact ⟨j, by rw [hj, hi]⟩
abbrev FourElementPosetClassification := @exercise_7

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3

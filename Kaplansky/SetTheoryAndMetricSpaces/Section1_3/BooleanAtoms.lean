import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.FiniteDilworth

/-! Atoms and finite Boolean representation, printed 13 (PDF 27, lines 12-15).
The one-element Boolean algebra is included: its atom set is empty.
-/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u
variable {α : Type u}

def latticeAtom (P : PartialOrderData α) (zero a : α) : Prop :=
  a ≠ zero ∧ ∀ b, P.le b a → b ≠ zero → b = a

theorem finiteAtomBelow (P : PartialOrderData α) (zero : α) (xs : List α)
    (hall : ∀ x, x ∈ xs) (a : α) (ha : a ≠ zero) :
    ∃ p, latticeAtom P zero p ∧ P.le p a := by
  let S : SetOf α := fun b => b ≠ zero ∧ P.le b a
  let a' : {x : α // S x} := ⟨a, ha, P.refl a⟩
  obtain ⟨p, _, hpa, hp⟩ := listMinimalBelow (inducedPartialOrder P S) a'
    (subtypeEnumeration S xs)
  refine ⟨p.val, ⟨p.property.1, ?_⟩, hpa⟩
  intro b hbp hb
  let b' : {x : α // S x} := ⟨b, hb, P.trans hbp hpa⟩
  have he := hp b' (Or.inr ((subtypeEnumerationMem S xs b').mpr (hall b))) hbp
  exact congrArg Subtype.val he

theorem atomMeetZeroOrSelf (P : PartialOrderData α) (O : LatticeOperations P)
    (zero p a : α) (hp : latticeAtom P zero p) :
    O.meet p a = zero ∨ O.meet p a = p := by
  classical
  by_cases h : O.meet p a = zero
  · exact Or.inl h
  · exact Or.inr (hp.2 _ (O.meet_le_left p a) h)

theorem atomBelowJoin (P : PartialOrderData α) (O : LatticeOperations P)
    (hd : distributiveLattice O) (zero : α) (hz : bottomElement P zero)
    (p : α) (hp : latticeAtom P zero p) (a b : α) :
    P.le p (O.join a b) ↔ P.le p a ∨ P.le p b := by
  constructor
  · intro h
    have he : p = O.join (O.meet p a) (O.meet p b) :=
      (meetEqLeft O h).symm.trans (hd.1 p a b)
    rcases atomMeetZeroOrSelf P O zero p a hp with hzero | hself
    · have hp' : p = O.meet p b := by
        rw [hzero] at he
        exact he.trans (joinEqRight O (hz _))
      exact Or.inr (hp'.symm ▸ O.meet_le_right p b)
    · exact Or.inl (hself ▸ O.meet_le_right p a)
  · intro h
    exact h.elim (fun h => P.trans h (O.le_join_left a b))
      (fun h => P.trans h (O.le_join_right a b))

theorem nonzeroComplementMeet (P : PartialOrderData α) (O : LatticeOperations P)
    (hd : distributiveLattice O) (zero one a b c : α)
    (hz : bottomElement P zero) (ho : topElement P one)
    (hc : complementOfElement O zero one b c) (hab : ¬ P.le a b) :
    O.meet a c ≠ zero := by
  intro hzero
  have he : a = O.meet a b := calc
    a = O.meet a one := (meetEqLeft O (ho a)).symm
    _ = O.meet a (O.join b c) := by rw [hc.2]
    _ = O.join (O.meet a b) (O.meet a c) := hd.1 a b c
    _ = O.meet a b := by rw [hzero, joinComm]; exact joinEqRight O (hz _)
  exact hab (he.symm ▸ O.meet_le_right a b)

theorem finiteAtomsSeparate (P : PartialOrderData α) (O : LatticeOperations P)
    (hd : distributiveLattice O) (zero one : α)
    (hz : bottomElement P zero) (ho : topElement P one)
    (hcomp : ∀ a, ∃ b, complementOfElement O zero one a b)
    (xs : List α) (hall : ∀ x, x ∈ xs) (a b : α) (hab : ¬ P.le a b) :
    ∃ p, latticeAtom P zero p ∧ P.le p a ∧ ¬ P.le p b := by
  obtain ⟨c, hc⟩ := hcomp b
  obtain ⟨p, hp, hpm⟩ := finiteAtomBelow P zero xs hall (O.meet a c)
    (nonzeroComplementMeet P O hd zero one a b c hz ho hc hab)
  refine ⟨p, hp, P.trans hpm (O.meet_le_left a c), ?_⟩
  intro hpb
  have hpc := P.trans hpm (O.meet_le_right a c)
  have hpzero : P.le p zero := hc.1 ▸ O.le_meet b c p hpb hpc
  exact hp.1 (P.antisymm hpzero (hz p))

def finiteLatticeJoin {P : PartialOrderData α} (O : LatticeOperations P) (zero : α) : List α → α
  | [] => zero
  | a :: xs => O.join a (finiteLatticeJoin O zero xs)

theorem atomBelowFiniteJoin (P : PartialOrderData α) (O : LatticeOperations P)
    (hd : distributiveLattice O) (zero : α) (hz : bottomElement P zero)
    (p : α) (hp : latticeAtom P zero p) (xs : List α) :
    P.le p (finiteLatticeJoin O zero xs) ↔ ∃ a, a ∈ xs ∧ P.le p a := by
  induction xs with
  | nil =>
    constructor
    · intro h
      exact False.elim (hp.1 (P.antisymm h (hz p)))
    · rintro ⟨a, ha, _⟩
      cases ha
  | cons a xs ih =>
    change P.le p (O.join a (finiteLatticeJoin O zero xs)) ↔ _
    rw [atomBelowJoin P O hd zero hz p hp]
    constructor
    · rintro (ha | hxs)
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨b, hb, hpb⟩ := ih.mp hxs
        exact ⟨b, List.mem_cons_of_mem a hb, hpb⟩
    · rintro ⟨b, hb, hpb⟩
      rcases List.mem_cons.mp hb with he | hb
      · exact Or.inl (he ▸ hpb)
      · exact Or.inr (ih.mpr ⟨b, hb, hpb⟩)

def atomRepresentation (P : PartialOrderData α) (zero a : α) :
    subsetsOf (fun _ : {p : α // latticeAtom P zero p} => True) :=
  ⟨fun p => P.le p.val a, fun _ _ => trivial⟩

theorem finiteAtomOrderReflection (P : PartialOrderData α) (O : LatticeOperations P)
    (hd : distributiveLattice O) (zero one : α)
    (hz : bottomElement P zero) (ho : topElement P one)
    (hcomp : ∀ a, ∃ b, complementOfElement O zero one a b)
    (xs : List α) (hall : ∀ x, x ∈ xs) (a b : α) :
    (∀ p : {p : α // latticeAtom P zero p}, P.le p.val a → P.le p.val b) ↔ P.le a b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hab
    obtain ⟨p, hp, hpa, hpb⟩ := finiteAtomsSeparate P O hd zero one hz ho hcomp xs hall a b hab
    exact hpb (h ⟨p, hp⟩ hpa)
  · intro hab p hpa
    exact P.trans hpa hab

theorem finiteAtomRepresentationSurjective (P : PartialOrderData α) (O : LatticeOperations P)
    (hd : distributiveLattice O) (zero : α) (hz : bottomElement P zero)
    (xs : List α) (hall : ∀ x, x ∈ xs) :
    ∀ B : subsetsOf (fun _ : {p : α // latticeAtom P zero p} => True),
      ∃ a, atomRepresentation P zero a = B := by
  intro B
  let S : SetOf α := fun a => ∃ ha : latticeAtom P zero a, B.val ⟨a, ha⟩
  let ys := (subtypeEnumeration S xs).map Subtype.val
  refine ⟨finiteLatticeJoin O zero ys, ?_⟩
  apply Subtype.ext
  funext p
  apply propext
  change P.le p.val (finiteLatticeJoin O zero ys) ↔ B.val p
  rw [atomBelowFiniteJoin P O hd zero hz p.val p.property ys]
  constructor
  · rintro ⟨q, hq, hpq⟩
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hq
    have hSq : S q := hy ▸ y.property
    obtain ⟨hqAtom, hBq⟩ := hSq
    have he : p.val = q := hqAtom.2 p.val hpq p.property.1
    have he' : p = (⟨q, hqAtom⟩ : {p : α // latticeAtom P zero p}) := Subtype.ext he
    exact he'.symm ▸ hBq
  · intro hp
    let y : {x : α // S x} := ⟨p.val, p.property, hp⟩
    refine ⟨p.val, ?_, P.refl p.val⟩
    exact List.mem_map.mpr ⟨y, (subtypeEnumerationMem S xs y).mpr (hall p.val), rfl⟩

theorem finiteBooleanAtomIsomorphism (P : PartialOrderData α) (O : LatticeOperations P)
    (hd : distributiveLattice O) (zero one : α)
    (hz : bottomElement P zero) (ho : topElement P one)
    (hcomp : ∀ a, ∃ b, complementOfElement O zero one a b)
    (xs : List α) (hall : ∀ x, x ∈ xs) :
    Nonempty (OrderIsomorphism P
      (powerSetPartialOrder (fun _ : {p : α // latticeAtom P zero p} => True))) := by
  have hr := finiteAtomOrderReflection P O hd zero one hz ho hcomp xs hall
  refine ⟨⟨atomRepresentation P zero, ?_,
    finiteAtomRepresentationSurjective P O hd zero hz xs hall, ?_⟩⟩
  · intro a b he
    apply P.antisymm
    · apply (hr a b).mp
      intro p hp
      change (atomRepresentation P zero a).val p at hp
      rw [he] at hp
      exact hp
    · apply (hr b a).mp
      intro p hp
      change (atomRepresentation P zero b).val p at hp
      rw [← he] at hp
      exact hp
  · intro a b
    exact hr a b

theorem finiteBooleanAlgebraRepresentation (P : PartialOrderData α) (O : LatticeOperations P)
    (hB : booleanAlgebra O) (xs : List α) (hall : ∀ x, x ∈ xs) :
    ∃ (A : Type u) (as : List A), (∀ a, a ∈ as) ∧
      Nonempty (OrderIsomorphism P (powerSetPartialOrder (fun _ : A => True))) := by
  obtain ⟨⟨zero, one, hz, ho, hc⟩, hd⟩ := hB
  refine ⟨{p : α // latticeAtom P zero p}, subtypeEnumeration (latticeAtom P zero) xs,
    ?_, finiteBooleanAtomIsomorphism P O hd zero one hz ho hc xs hall⟩
  intro p
  exact (subtypeEnumerationMem (latticeAtom P zero) xs p).mpr (hall p.val)
abbrev FiniteBooleanAlgebraRepresentation := @finiteBooleanAlgebraRepresentation

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3

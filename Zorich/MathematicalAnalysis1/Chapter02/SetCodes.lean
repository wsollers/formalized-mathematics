import Zorich.MathematicalAnalysis1.Chapter01.SetAxioms

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section

universe u
variable {S : Type u}

-- Use the property form of separation in §1.4.2. We need only the
-- first six principles. No replacement, foundation or selection of
-- members from an internal family is required.
structure SetPrinciples (S : Type u) where
  mem : S → S → Prop
  ext : ∀ {X Y}, (∀ a, mem a X ↔ mem a Y) → X = Y
  separation : ∀ (X : S) (P : S → Prop), ∃ B, ∀ x, mem x B ↔ mem x X ∧ P x
  unions : ∀ M, ∃ U, ∀ x, mem x U ↔ ∃ X, mem X M ∧ mem x X
  pairing : ∀ a b, ∃ B, ∀ x, mem x B ↔ x = a ∨ x = b
  powers : ∀ X, ∃ B, ∀ Y, mem Y B ↔ ∀ x, mem x Y → mem x X
  infinity : ∃ I z, (∀ x, ¬mem x z) ∧ mem z I ∧
    ∀ x, mem x I → ∃ y, mem y I ∧ ∀ t, mem t y ↔ t = x ∨ mem t x

namespace SetPrinciples
open Zorich.MathematicalAnalysis1.Chapter01

-- The same axioms hold in the concrete interpretation of Chapter 1.
def chapterOne : SetPrinciples ZFSet.{u} where
  mem := (· ∈ ·)
  ext := fun same => (axiom_1_4_1 _ _).mpr same
  separation := axiom_1_4_2
  unions := axiom_1_4_3
  pairing := fun x y => (axiom_1_4_4 x y).1
  powers := fun X => by
    obtain ⟨P, description⟩ := axiom_1_4_5 X
    exact ⟨P, fun Y => (description Y).trans
      ⟨fun sub _ inside => sub inside, fun sub _ inside => sub _ inside⟩⟩
  infinity := by
    obtain ⟨I, initial, closed⟩ := axiom_1_4_6.{u}
    exact ⟨I, ∅, ZFSet.notMem_empty, initial, fun x hx =>
      ⟨insert x x, closed x hx, fun _ => ZFSet.mem_insert_iff⟩⟩

variable (U : SetPrinciples S)

def separate (X : S) (P : S → Prop) := (U.separation X P).choose

theorem mem_separate {X x : S} {P : S → Prop} :
    U.mem x (U.separate X P) ↔ U.mem x X ∧ P x := (U.separation X P).choose_spec x

def power (X : S) := (U.powers X).choose

theorem mem_power {X Y : S} :
    U.mem Y (U.power X) ↔ ∀ t, U.mem t Y → U.mem t X := (U.powers X).choose_spec Y

def two (a b : S) := (U.pairing a b).choose

theorem mem_two {a b x : S} : U.mem x (U.two a b) ↔ x = a ∨ x = b :=
  (U.pairing a b).choose_spec x

private theorem two_eq {a b c d : S} (same : U.two a b = U.two c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have members (x : S) : (x = a ∨ x = b) ↔ (x = c ∨ x = d) := by
    rw [← U.mem_two, ← U.mem_two, same]
  have first := members a
  have second := members b
  have third := members c
  have fourth := members d
  grind

-- Kuratowski's ordered pair on PDF 49.
def pair (a b : S) := U.two (U.two a a) (U.two a b)

theorem pair_eq {a b c d : S} : U.pair a b = U.pair c d ↔ a = c ∧ b = d := by
  constructor
  · intro same
    rcases U.two_eq same with ⟨first, second⟩ | ⟨first, second⟩ <;>
      have left := U.two_eq first <;> have right := U.two_eq second <;> grind
  rintro ⟨rfl, rfl⟩
  rfl

-- Each pair of points from X and Y lies in the double power set
-- of the union, so separation will suffice to form any graph.
def join (X Y : S) := (U.unions (U.two X Y)).choose

theorem mem_join {x X Y : S} : U.mem x (U.join X Y) ↔ U.mem x X ∨ U.mem x Y := by
  rw [join, (U.unions _).choose_spec]
  simp [U.mem_two, or_and_right, exists_or]

theorem pair_bound {x y X Y : S} (hx : U.mem x X) (hy : U.mem y Y) :
    U.mem (U.pair x y) (U.power (U.power (U.join X Y))) := by
  apply U.mem_power.mpr
  intro t ht
  apply U.mem_power.mpr
  intro a ha
  apply U.mem_join.mpr
  rcases U.mem_two.mp ht with rfl | rfl <;>
    rcases U.mem_two.mp ha with rfl | rfl <;> first | exact Or.inl hx | exact Or.inr hy

-- A coding records exactly which objects the carrier contains.
structure Coding (X : Type*) where
  carrier : S
  code : X → S
  injective : Function.Injective code
  members : ∀ v, U.mem v carrier ↔ ∃ x, code x = v

namespace Coding
variable {U} {X Y : Type*}

def restrict (C : U.Coding X) (f : Y → X) (injective : Function.Injective f) : U.Coding Y where
  carrier := U.separate C.carrier (fun v => ∃ y, C.code (f y) = v)
  code := C.code ∘ f
  injective := C.injective.comp injective
  members v := U.mem_separate.trans ⟨And.right, fun ⟨y, hy⟩ =>
    ⟨(C.members v).mpr ⟨f y, hy⟩, y, hy⟩⟩

def product (C : U.Coding X) (D : U.Coding Y) : U.Coding (X × Y) where
  carrier := U.separate (U.power (U.power (U.join C.carrier D.carrier)))
    (fun v => ∃ p : X × Y, U.pair (C.code p.1) (D.code p.2) = v)
  code p := U.pair (C.code p.1) (D.code p.2)
  injective := by
    intro p q same
    obtain ⟨left, right⟩ := U.pair_eq.mp same
    exact Prod.ext (C.injective left) (D.injective right)
  members := by
    intro v
    rw [U.mem_separate]
    refine ⟨And.right, ?_⟩
    rintro ⟨p, rfl⟩
    exact ⟨U.pair_bound ((C.members _).mpr ⟨_, rfl⟩) ((D.members _).mpr ⟨_, rfl⟩), p, rfl⟩

def collect (C : U.Coding X) (A : Set X) := U.separate C.carrier
  (fun v => ∃ x ∈ A, C.code x = v)

theorem mem_collect (C : U.Coding X) (A : Set X) (v : S) :
    U.mem v (C.collect A) ↔ ∃ x ∈ A, C.code x = v :=
  U.mem_separate.trans ⟨And.right, fun ⟨x, hx, equal⟩ =>
    ⟨(C.members v).mpr ⟨x, equal⟩, x, hx, equal⟩⟩

theorem mem_collect_code (C : U.Coding X) (A : Set X) (x : X) :
    U.mem (C.code x) (C.collect A) ↔ x ∈ A := by
  rw [C.mem_collect]
  constructor
  · rintro ⟨y, hy, same⟩
    rwa [← C.injective same]
  exact fun hx => ⟨x, hx, rfl⟩

def subsets (C : U.Coding X) : U.Coding (Set X) where
  carrier := U.power C.carrier
  code := C.collect
  injective := by
    intro A B same
    ext x
    rw [← C.mem_collect_code, ← C.mem_collect_code, same]
  members v := by
    rw [U.mem_power]
    constructor
    · intro subset
      refine ⟨{x | U.mem (C.code x) v}, U.ext fun t => ?_⟩
      rw [C.mem_collect]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      intro ht
      obtain ⟨x, equal⟩ := (C.members t).mp (subset t ht)
      exact ⟨x, show U.mem (C.code x) v from equal.symm ▸ ht, equal⟩
    rintro ⟨A, rfl⟩ t ht
    exact (U.mem_separate.mp ht).1

end Coding
end SetPrinciples
end
end Zorich.MathematicalAnalysis1.Chapter02

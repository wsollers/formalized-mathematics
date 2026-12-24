import Zorich.MathematicalAnalysis1.Chapter01.SetAxioms
import Mathlib.SetTheory.ZFC.Rank

/-! §1.4.2, PDF 50:26–29. A model for the seven listed principles
in which choice fails. This first step constructs the underlying membership
relation and its automorphisms. No foundation principle occurs in the list.
The sets we call atoms will each have themselves as their sole member. -/

namespace Zorich.MathematicalAnalysis1.Chapter01.ChoiceModel
noncomputable section
open ZFSet
open scoped Classical

abbrev Code := ZFSet.{0}
abbrev Label := ℕ × Bool

private def tag : ℕ → Code
  | 0 => ∅
  | n+1 => {tag n}

private theorem tag_injective : Function.Injective tag := by
  intro n
  induction n with
  | zero =>
    rintro (_ | m) h
    · rfl
    change (∅ : Code) = tag (m+1) at h
    exact (notMem_empty (tag m) (h.symm ▸ (mem_singleton.mpr rfl : tag m ∈ tag (m+1)))).elim
  | succ n ih =>
    rintro (_ | m) h
    · change tag (n+1) = (∅ : Code) at h
      exact (notMem_empty (tag n) (h ▸ (mem_singleton.mpr rfl : tag n ∈ tag (n+1)))).elim
    exact congrArg Nat.succ (ih (singleton_inj.mp h))

-- These codes are distinct and none is itself a singleton in the
-- ambient well-founded universe. This makes the following exchange disjoint.
def atom (k : Label) : Code := pair ∅ {pair (tag k.1) (tag k.2.toNat)}

theorem atom_injective : Function.Injective atom := by
  rintro ⟨n,b⟩ ⟨m,c⟩ h
  have parts := pair_inj.mp (singleton_inj.mp (pair_inj.mp h).2)
  have same : n = m := tag_injective parts.1
  have value : b.toNat = c.toNat := tag_injective parts.2
  exact Prod.ext same (by cases b <;> cases c <;> simp_all)

private theorem atom_ne_singleton (k : Label) (x : Code) : atom k ≠ {x} := by
  intro h
  obtain ⟨first, second⟩ := pair_eq_singleton_iff.mp h
  have same := first.trans second.symm
  have empty := (singleton_eq_pair_iff.mp same).2
  exact notMem_empty _ (empty.symm ▸ mem_singleton.mpr (rfl : pair (tag k.1) (tag k.2.toNat) = _))

def IsAtom (x : Code) := ∃ k, atom k = x

-- A code x has as members precisely the elements of contents x.
-- Exchanging a code and its singleton is an involution, hence preserves
-- extensionality and leaves a code for every small collection.
def contents (x : Code) : Code :=
  if IsAtom x then {x}
  else if h : ∃ y, IsAtom y ∧ x = {y} then h.choose else x

theorem contents_atom (k : Label) : contents (atom k) = {atom k} :=
  if_pos (show IsAtom (atom k) from ⟨k,rfl⟩)

theorem contents_singleton (k : Label) : contents {atom k} = atom k := by
  have ordinary : ¬ IsAtom {atom k} := fun ⟨i,h⟩ => atom_ne_singleton i _ h
  have witness : ∃ y, IsAtom y ∧ ({atom k} : Code) = {y} := ⟨atom k, ⟨k,rfl⟩, rfl⟩
  rw [contents, if_neg ordinary, dif_pos witness]
  exact (singleton_inj.mp witness.choose_spec.2).symm

theorem contents_twice : Function.Involutive contents := by
  intro x
  by_cases special : IsAtom x
  · obtain ⟨k,rfl⟩ := special
    rw [contents_atom, contents_singleton]
  by_cases single : ∃ y, IsAtom y ∧ x = {y}
  · obtain ⟨_,⟨k,rfl⟩,rfl⟩ := single
    rw [contents_singleton, contents_atom]
  have fixed : contents x = x := by rw [contents, if_neg special, dif_neg single]
  rw [fixed, fixed]

private theorem rank_drop {x y : Code} (ordinary : ¬ IsAtom x) (member : y ∈ contents x) :
    rank y < rank x := by
  rw [contents, if_neg ordinary] at member
  split at member
  · rename_i single
    have inside : single.choose ∈ x := by
      have own : single.choose ∈ ({single.choose} : Code) := mem_singleton.mpr rfl
      rwa [← single.choose_spec.2] at own
    exact (rank_lt_of_mem member).trans (rank_lt_of_mem inside)
  exact rank_lt_of_mem member

theorem inductionOnContents {P : Code → Prop} (x : Code)
    (base : ∀ k, P (atom k)) (step : ∀ x, ¬ IsAtom x → (∀ y ∈ contents x, P y) → P x) :
    P x := by
  induction x using (InvImage.wf rank wellFounded_lt).induction with
  | h x ih =>
    by_cases special : IsAtom x
    · obtain ⟨k,rfl⟩ := special
      exact base k
    exact step x special fun y hy => ih y (rank_drop special hy)

def toggle (i : ℕ) (k : Label) : Label :=
  (k.1, if k.1 = i then !k.2 else k.2)

theorem toggle_twice (i : ℕ) : Function.Involutive (toggle i) := by
  rintro ⟨n,b⟩
  by_cases h : n = i <;> simp [toggle, h]

private theorem toggle_comm (i j : ℕ) (k : Label) :
    toggle i (toggle j k) = toggle j (toggle i k) := by
  unfold toggle
  dsimp only
  split_ifs <;> rfl

-- Extend an exchange of the two atoms in row i to all sets.
def permute (i : ℕ) (x : Code) : Code :=
  if h : IsAtom x then atom (toggle i h.choose)
  else contents (ZFSet.range fun y : contents x => permute i y.val)
termination_by rank x
decreasing_by exact rank_drop h y.property

theorem permute_atom (i : ℕ) (k : Label) : permute i (atom k) = atom (toggle i k) := by
  have special : IsAtom (atom k) := ⟨k,rfl⟩
  rw [permute, dif_pos special, atom_injective special.choose_spec]

theorem mem_permuted (i : ℕ) (x y : Code) :
    y ∈ contents (permute i x) ↔ ∃ z ∈ contents x, permute i z = y := by
  by_cases special : IsAtom x
  · obtain ⟨k,rfl⟩ := special
    simp [contents_atom, permute_atom, eq_comm]
  rw [permute, dif_neg special, contents_twice, mem_range]
  exact ⟨fun ⟨z,h⟩ => ⟨z,z.property,h⟩, fun ⟨z,h,e⟩ => ⟨⟨z,h⟩,e⟩⟩

theorem permute_twice (i : ℕ) : Function.Involutive (permute i) := by
  intro x
  induction x using inductionOnContents with
  | base k => rw [permute_atom, permute_atom, toggle_twice i]
  | step x _ ih =>
    apply contents_twice.injective
    apply ZFSet.ext
    intro y
    rw [mem_permuted]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨t,ht,rfl⟩ := (mem_permuted i x z).mp hz
      rwa [ih t ht]
    intro hy
    exact ⟨_,(mem_permuted i x _).mpr ⟨y,hy,rfl⟩,ih y hy⟩

theorem permute_mem (i : ℕ) (x y : Code) :
    permute i y ∈ contents (permute i x) ↔ y ∈ contents x := by
  rw [mem_permuted]
  simp [(permute_twice i).injective.eq_iff]

theorem permute_comm (i j : ℕ) (x : Code) :
    permute i (permute j x) = permute j (permute i x) := by
  induction x using inductionOnContents with
  | base k => simp only [permute_atom, toggle_comm i j]
  | step x _ ih =>
    apply contents_twice.injective
    apply ZFSet.ext
    intro y
    rw [mem_permuted, mem_permuted j (permute i x)]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨t,ht,rfl⟩ := (mem_permuted j x z).mp hz
      exact ⟨_,(permute_mem i x t).mpr ht,(ih t ht).symm⟩
    rintro ⟨z,hz,rfl⟩
    obtain ⟨t,ht,rfl⟩ := (mem_permuted i x z).mp hz
    exact ⟨_,(permute_mem j x t).mpr ht,ih t ht⟩

end
end Zorich.MathematicalAnalysis1.Chapter01.ChoiceModel

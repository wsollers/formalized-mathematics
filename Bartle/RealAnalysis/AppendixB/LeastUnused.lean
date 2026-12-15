import Bartle.RealAnalysis.Chapter01.Countable
import Mathlib.Data.Nat.Nth

/-! Appendix B, pp. 345–346. Position `k` follows exactly `k` earlier selections. -/
noncomputable section
namespace Bartle.RealAnalysis.AppendixB

open Chapter01 Function Set

variable {A : Set ℕ}

abbrev p357_l20 (A : Set ℕ) := Nat.nth (fun x => x ∈ A)

def unused (A : Set ℕ) (k : ℕ) := A \ (p357_l20 A '' Iio k)

theorem p357_l32 (pos : A ⊆ Ioi 0) (inf : A.Infinite) (k : ℕ) :
    (unused A k).Infinite ∧ ∃ a, IsLeast (unused A k) a := by
  have h : (unused A k).Infinite :=
    theorem_1_3_4_c inf ((finite_lt_nat k).image (p357_l20 A))
  exact ⟨h, property_1_2_1 (unused A k) (fun _ hx => pos hx.1) h.nonempty⟩

theorem p357_l34 (inf : A.Infinite) (k : ℕ) :
    IsLeast (unused A k) (p357_l20 A k) := by
  have least (n : ℕ) :
      IsLeast {x | x ∈ A ∧ ∀ i < n, p357_l20 A i < x} (p357_l20 A n) :=
    Nat.isLeast_nth_of_infinite (p := fun x => x ∈ A) inf n
  refine ⟨⟨(least k).1.1, ?_⟩, ?_⟩
  · rintro ⟨i, hi, he⟩
    exact ((least k).1.2 i hi).ne he
  · intro x hx
    refine (least k).2 ⟨hx.1, ?_⟩
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have le : p357_l20 A j ≤ x :=
        (least j).2 ⟨hx.1, fun i hi => ih i hi (hi.trans hj)⟩
      exact lt_of_le_of_ne le (fun he => hx.2 ⟨j, hj, he⟩)

theorem p357_l23 (pos : A ⊆ Ioi 0) (inf : A.Infinite) :
    IsLeast A (p357_l20 A 0) ∧ 1 ≤ p357_l20 A 0 := by
  have h := p357_l34 inf 0
  refine ⟨⟨h.1.1, ?_⟩, pos h.1.1⟩
  intro x hx
  refine h.2 ⟨hx, ?_⟩
  rintro ⟨i, hi, _⟩
  exact Nat.not_lt_zero i hi

theorem p357_l29 (pos : A ⊆ Ioi 0) (inf : A.Infinite) (k : ℕ) :
    p357_l20 A k < p357_l20 A (k + 1) ∧ k + 1 ≤ p357_l20 A k := by
  have step (j : ℕ) : p357_l20 A j < p357_l20 A (j + 1) := by
    have picked := (p357_l34 inf (j + 1)).1
    have still : p357_l20 A (j + 1) ∈ unused A j := by
      refine ⟨picked.1, ?_⟩
      rintro ⟨i, hi, hi'⟩
      exact picked.2 ⟨i, Nat.lt_succ_of_lt hi, hi'⟩
    exact lt_of_le_of_ne ((p357_l34 inf j).2 still)
      (fun he => picked.2 ⟨j, Nat.lt_succ_self j, he⟩)
  refine ⟨step k, ?_⟩
  induction k with
  | zero => exact (p357_l23 pos inf).2
  | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (step k))

theorem p357_l26 (pos : A ⊆ Ioi 0) (inf : A.Infinite) :
    IsLeast (A \ {p357_l20 A 0}) (p357_l20 A 1) ∧
    p357_l20 A 0 < p357_l20 A 1 ∧ 2 ≤ p357_l20 A 1 := by
  have eq : p357_l20 A '' Iio 1 = {p357_l20 A 0} := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      change i < 1 at hi
      exact mem_singleton_iff.mpr (congrArg (p357_l20 A) (show i = 0 by omega))
    · intro hx
      exact ⟨0, Nat.zero_lt_one, (mem_singleton_iff.mp hx).symm⟩
  exact ⟨by rw [← eq]; exact p357_l34 inf 1, (p357_l29 pos inf 0).1,
    (p357_l29 pos inf 1).2⟩

theorem p357_l38 (pos : A ⊆ Ioi 0) (inf : A.Infinite) :
    StrictMono (p357_l20 A) ∧ Injective (p357_l20 A) := by
  have h : StrictMono (p357_l20 A) :=
    strictMono_nat_of_lt_succ fun k => (p357_l29 pos inf k).1
  exact ⟨h, h.injective⟩

theorem p357_l44 (pos : A ⊆ Ioi 0) (inf : A.Infinite) {p : ℕ} (hp : p ∈ A) :
    ∃ i < p, p357_l20 A i = p := by
  by_contra missing
  have h : p ∈ unused A p := ⟨hp, fun ⟨i, hi, he⟩ => missing ⟨i, hi, he⟩⟩
  have le := (p357_l34 inf p).2 h
  have bound := (p357_l29 pos inf p).2
  omega

theorem theorem_b_3 (pos : A ⊆ Ioi 0) (inf : A.Infinite) :
    ∃ g : Ioi (0 : ℕ) → A, Bijective g ∧
      (∀ n : ℕ, ∀ hn : 0 < n, (g ⟨n + 1, Nat.succ_pos n⟩).val > (g ⟨n, hn⟩).val ∧
        (g ⟨n, hn⟩).val ≥ n) ∧
      ∀ i, (g i).val = p357_l20 A (i.val - 1) := by
  let g : Ioi (0 : ℕ) → A := fun i => ⟨p357_l20 A (i.val - 1), (p357_l34 inf _).1.1⟩
  refine ⟨g, ⟨?_, ?_⟩, ?_, fun _ => rfl⟩
  · intro i j he
    have eq : i.val - 1 = j.val - 1 := (p357_l38 pos inf).2 (congrArg Subtype.val he)
    have hi : 0 < i.val := i.property
    have hj : 0 < j.val := j.property
    exact Subtype.ext (by omega)
  · intro x
    obtain ⟨i, _, he⟩ := p357_l44 pos inf x.property
    refine ⟨⟨i + 1, Nat.succ_pos i⟩, Subtype.ext ?_⟩
    simpa only [g, Nat.add_sub_cancel] using he
  · intro n hn
    have h := p357_l29 pos inf (n - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ n from hn)] at h
    simpa only [g, Nat.add_sub_cancel] using h

theorem theorem_b_4 (pos : A ⊆ Ioi 0) : A.Countable := by
  rcases A.finite_or_infinite with fin | inf
  · exact fin.countable
  obtain ⟨g, hg, _⟩ := theorem_b_3 pos inf
  exact (definition_1_3_6_b A).mpr (Or.inr ((p030_l09 A).1.mpr ⟨Equiv.ofBijective g hg⟩))

variable {α : Type*} {S T : Set α}

theorem p358_l10 (h : T ⊆ S) (e : S ≃ Ioi (0 : ℕ)) :
    let f := fun s : S => (e s).val
    let g := fun t : T => f ⟨t.val, h t.property⟩
    (range f).Countable ∧ range g ⊆ range f ∧ (range g).Countable ∧
      (∃ d : T ≃ range g, ∀ t, (d t).val = g t) ∧ T.Countable := by
  intro f g
  have pos : range f ⊆ Ioi 0 := by
    rintro _ ⟨s, rfl⟩
    exact (e s).property
  have sub : range g ⊆ range f := by
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨t.val, h t.property⟩, rfl⟩
  have inj : Injective g := by
    intro t u he
    have eq : (⟨t.val, h t.property⟩ : S) = ⟨u.val, h u.property⟩ :=
      e.injective (Subtype.ext he)
    exact Subtype.ext (congrArg (fun z : S => z.val) eq)
  have count := theorem_b_4 (sub.trans pos)
  let d := Equiv.ofInjective g inj
  exact ⟨theorem_b_4 pos, sub, count, ⟨d, fun _ => rfl⟩, (p030_l17 d).mpr count⟩

theorem p358_l08 (h : T ⊆ S) (hs : S.Countable) :
    T.Countable ∧ ((S.Finite ∧ T.Finite) ∨ Nonempty (S ≃ Ioi (0 : ℕ))) := by
  rcases (definition_1_3_6_b S).mp hs with fin | den
  · have fs : S.Finite := finite_coe_iff.mp fin
    have ft := theorem_1_3_5_a h fs
    exact ⟨ft.countable, Or.inl ⟨fs, ft⟩⟩
  obtain ⟨e⟩ := (p030_l09 S).1.mp den
  exact ⟨(p358_l10 h e.symm).2.2.2.2, Or.inr ⟨e.symm⟩⟩

abbrev LeastUnusedEnumeration := @p357_l20
abbrev InfiniteRemainderHasLeast := @p357_l32
abbrev LeastAfterPrefix := @p357_l34
abbrev FirstSelectionMinimum := @p357_l23
abbrev SelectionGrowthAndBound := @p357_l29
abbrev SecondSelectionMinimum := @p357_l26
abbrev IncreasingSelectionsInjective := @p357_l38
abbrev AppearsWithinOwnLabel := @p357_l44
abbrev IncreasingPositiveEnumeration := @theorem_b_3
abbrev PositiveIntegerSubsetCountable := @theorem_b_4
abbrev RestrictPositiveEnumeration := @p358_l10
abbrev CountableSubsetByCases := @p358_l08

end Bartle.RealAnalysis.AppendixB

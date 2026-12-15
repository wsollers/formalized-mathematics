import Bartle.RealAnalysis.Chapter01.Diagonals
import Mathlib.Analysis.Real.Cardinality

/-! §1.3. Countable unions, empty rows and Cantor's diagonal obstruction. -/

namespace Bartle.RealAnalysis.Chapter01

open Set Function

variable {α : Type*}

theorem theorem_1_3_12 (A : ℕ → Set α) (hc : ∀ i, (A i).Countable) :
    (⋃ i, A i).Countable := countable_iUnion hc

theorem p032_l24_counterexample :
    ∃ A : ℕ → Set ℕ, (∀ i, (A i).Countable) ∧ (⋃ i, A i).Nonempty ∧
      ¬∃ f : ∀ i, ℕ → A i, ∀ i, Surjective (f i) := by
  let A := fun i : ℕ => if i = 0 then (∅ : Set ℕ) else {1}
  refine ⟨A,fun _ => to_countable _,⟨1,mem_iUnion.mpr ⟨1,by simp [A]⟩⟩,?_⟩
  rintro ⟨f,_⟩
  have := (f 0 0).property
  simp [A] at this

theorem p032_l24_corrected (A : ℕ → Set α) (hc : ∀ i, (A i).Countable)
    (hne : ∀ i, (A i).Nonempty) : ∃ f : ∀ i, ℕ → A i, ∀ i, Surjective (f i) := by
  have h (i : ℕ) := (theorem_1_3_10_corrected (A i)
    (nonempty_coe_sort.mpr (hne i))).1.mp (hc i)
  exact ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩

theorem p032_l29 (A : ℕ → Set α) (f : ∀ i, ℕ → A i) (hf : ∀ i, Surjective (f i))
    {x : α} (hx : x ∈ ⋃ i, A i) :
    ∃ i j, IsLeast {k | x ∈ A k} i ∧ IsLeast {k | (f i k).val = x} j := by
  classical
  have h := mem_iUnion.mp hx
  let i := Nat.find h
  have hi : x ∈ A i := Nat.find_spec h
  obtain ⟨j,hj⟩ := hf i ⟨x,hi⟩
  have he : ∃ k, (f i k).val = x := ⟨j,congrArg Subtype.val hj⟩
  exact ⟨i,Nat.find he,⟨hi,fun _ hk => Nat.find_min' h hk⟩,
    ⟨Nat.find_spec he,fun _ hk => Nat.find_min' he hk⟩⟩

theorem p032_l36 (A : ℕ → Set α) (f : ∀ i, ℕ → A i) (hf : ∀ i, Surjective (f i)) :
    range (fun n => (f (diagonal n).1 (diagonal n).2).val) = ⋃ i, A i := by
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    exact mem_iUnion.mpr ⟨(diagonal n).1,(f _ _).property⟩
  · intro hx
    obtain ⟨i,j,_,hj⟩ := p032_l29 A f hf hx
    refine ⟨diagonal.symm (i,j),?_⟩
    rw [diagonal.apply_symm_apply]
    exact hj.1

theorem p033_l05 : Uncountable ℝ := inferInstance

theorem theorem_1_3_13 (f : α → Set α) : ¬Surjective f := by
  intro h
  obtain ⟨a,ha⟩ := h {x | x ∉ f x}
  have e : a ∈ f a ↔ a ∉ f a := Set.ext_iff.mp ha a
  have hn : a ∉ f a := fun hp => e.mp hp hp
  exact hn (e.mpr hn)

universe u

theorem p033_l31 (c : Cardinal.{u}) :
    ∃ d : ℕ → Cardinal.{u}, d 0 = c ∧ (∀ n, d (n+1) = 2^d n) ∧ StrictMono d := by
  let d : ℕ → Cardinal.{u} := Nat.rec c (fun _ a => 2^a)
  exact ⟨d,rfl,fun _ => rfl,strictMono_nat_of_lt_succ fun n => Cardinal.cantor (d n)⟩

theorem p033_l32 : Uncountable (Set ℕ) := by
  apply not_countable_iff.mp
  intro h
  obtain ⟨f,hf⟩ := countable_iff_exists_surjective.mp h
  exact theorem_1_3_13 f hf

abbrev CountableUnion := @theorem_1_3_12
abbrev EmptyRow := @p032_l24_counterexample
abbrev ListNonemptyRows := @p032_l24_corrected
abbrev LeastRowAndColumn := @p032_l29
abbrev EnumerateRowsDiagonally := @p032_l36
abbrev RealUncountability := @p033_l05
abbrev CantorDiagonal := @theorem_1_3_13
abbrev IncreasingPowerTower := @p033_l31
abbrev UncountableSubsetsOfNaturals := @p033_l32

end Bartle.RealAnalysis.Chapter01

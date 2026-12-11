import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.FiveLatticeTables

/-! Exercise 14, printed 14 (PDF 28): infinite chain or antichain.
Infinitude means that no finite list covers the subset. Classical choices are
made explicitly; no Ramsey principle is assumed as an axiom.
-/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3
universe u
variable {α : Type u}

def infiniteSubset (S : SetOf α) : Prop := ¬ ∃ xs : List α, ∀ x, S x → x ∈ xs

theorem infiniteSubsetWitness (S : SetOf α) (hS : infiniteSubset S) (xs : List α) :
    ∃ x, S x ∧ x ∉ xs := by
  classical
  apply Classical.byContradiction
  intro h
  apply hS
  refine ⟨xs, ?_⟩
  intro x hx
  exact Classical.byContradiction (fun hn => h ⟨x, hx, hn⟩)

theorem infiniteRelationSide (R : α → α → Prop) (S : SetOf α)
    (hS : infiniteSubset S) (a : α) :
    ∃ b : Bool, infiniteSubset (fun x => S x ∧ x ≠ a ∧ (R a x ↔ b = true)) := by
  classical
  by_cases ht : infiniteSubset (fun x => S x ∧ x ≠ a ∧ (R a x ↔ true = true))
  · exact ⟨true, ht⟩
  · refine ⟨false, ?_⟩
    intro hf
    obtain ⟨xs, hxs⟩ := Classical.not_not.mp ht
    obtain ⟨ys, hys⟩ := hf
    apply hS
    refine ⟨a :: (xs ++ ys), ?_⟩
    intro x hx
    by_cases he : x = a
    · exact List.mem_cons.mpr (Or.inl he)
    · apply List.mem_cons.mpr
      right
      by_cases hr : R a x
      · exact List.mem_append.mpr (Or.inl (hxs x ⟨hx, he, by simp [hr]⟩))
      · exact List.mem_append.mpr (Or.inr (hys x ⟨hx, he, by simp [hr]⟩))

theorem boolColorUnbounded (c : Nat → Bool) :
    ∃ b : Bool, ∀ N, ∃ n, N ≤ n ∧ c n = b := by
  classical
  by_cases h : ∀ N, ∃ n, N ≤ n ∧ c n = true
  · exact ⟨true, h⟩
  · have hn : ∃ N, ∀ n, N ≤ n → c n ≠ true := by
      apply Classical.byContradiction
      intro hn
      apply h
      intro N
      apply Classical.byContradiction
      intro hm
      apply hn
      exact ⟨N, fun n hle he => hm ⟨n, hle, he⟩⟩
    obtain ⟨N, hN⟩ := hn
    refine ⟨false, ?_⟩
    intro M
    refine ⟨max N M, Nat.le_max_right _ _, ?_⟩
    have hc := hN (max N M) (Nat.le_max_left _ _)
    cases he : c (max N M)
    · rfl
    · exact False.elim (hc he)

theorem increasingSelection (S : Nat → Prop)
    (hS : ∀ N, ∃ n, N ≤ n ∧ S n) :
    ∃ g : Nat → Nat, (∀ i, S (g i)) ∧ ∀ i j, i < j → g i < g j := by
  classical
  let pick : Nat → Nat := fun N => Classical.choose (hS N)
  have hp : ∀ N, N ≤ pick N ∧ S (pick N) := fun N => Classical.choose_spec (hS N)
  let g : Nat → Nat := fun n => Nat.rec (pick 0) (fun _ prev => pick (prev + 1)) n
  have hg : ∀ i, S (g i) := by
    intro i
    cases i with
    | zero => exact (hp 0).2
    | succ i => exact (hp (g i + 1)).2
  have hstep : ∀ i, g i < g (i + 1) := by
    intro i
    exact (hp (g i + 1)).1
  refine ⟨g, hg, ?_⟩
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst j; exact hstep i
    · exact Nat.lt_trans (ih (by omega)) (hstep j)

theorem infiniteHomogeneousSequence (R : α → α → Prop) (S : SetOf α)
    (hS : infiniteSubset S) :
    ∃ f : Nat → α, ∃ b : Bool, (∀ i, S (f i)) ∧
      (∀ i j, f i = f j → i = j) ∧
      ∀ i j, i < j → (R (f i) (f j) ↔ b = true) := by
  classical
  let X := {T : SetOf α // infiniteSubset T}
  let point : X → α := fun T => Classical.choose (infiniteSubsetWitness T.val T.property [])
  have hp : ∀ T : X, T.val (point T) := fun T =>
    (Classical.choose_spec (infiniteSubsetWitness T.val T.property [])).1
  let color : X → Bool := fun T =>
    Classical.choose (infiniteRelationSide R T.val T.property (point T))
  let next : X → X := fun T =>
    ⟨fun x => T.val x ∧ x ≠ point T ∧ (R (point T) x ↔ color T = true),
      Classical.choose_spec (infiniteRelationSide R T.val T.property (point T))⟩
  let q : Nat → X := fun n => Nat.rec ⟨S, hS⟩ (fun _ T => next T) n
  have hsub : ∀ i j, i ≤ j → ∀ x, (q j).val x → (q i).val x := by
    intro i j
    induction j generalizing i with
    | zero =>
      intro hle x hx
      have he : i = 0 := by omega
      subst i
      exact hx
    | succ j ih =>
      intro hle x hx
      by_cases he : i = j + 1
      · subst i; exact hx
      · apply ih i (by omega) x
        exact hx.1
  let f : Nat → α := fun i => point (q i)
  let c : Nat → Bool := fun i => color (q i)
  have hpair : ∀ i j, i < j → f j ≠ f i ∧ (R (f i) (f j) ↔ c i = true) := by
    intro i j hij
    have hm := hsub (i + 1) j (by omega) (point (q j)) (hp (q j))
    exact hm.2
  have hfi : ∀ i j, f i = f j → i = j := by
    intro i j he
    by_cases hij : i < j
    · exact False.elim ((hpair i j hij).1 he.symm)
    · by_cases hji : j < i
      · exact False.elim ((hpair j i hji).1 he)
      · omega
  obtain ⟨b, hb⟩ := boolColorUnbounded c
  obtain ⟨g, hg, hgincr⟩ := increasingSelection (fun i => c i = b) hb
  refine ⟨fun i => f (g i), b, ?_, ?_, ?_⟩
  · intro i
    exact hsub 0 (g i) (Nat.zero_le _) (f (g i)) (hp (q (g i)))
  · intro i j he
    have hge := hfi (g i) (g j) he
    by_cases hij : i < j
    · have hlt := hgincr i j hij
      omega
    · by_cases hji : j < i
      · have hlt := hgincr j i hji
        omega
      · omega
  · intro i j hij
    have h := (hpair (g i) (g j) (hgincr i j hij)).2
    simpa only [hg i] using h

theorem injectiveSequenceRangeInfinite (f : Nat → α)
    (hinj : ∀ i j, f i = f j → i = j) :
    infiniteSubset (fun x => ∃ i, f i = x) := by
  classical
  rintro ⟨xs, hxs⟩
  let ys := (List.finRange (xs.length + 1)).map (fun i => f i.val)
  have hn : ys.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    have he' : f i = f j := by simpa [ys] using he
    exact (Nat.ne_of_lt hij) (hinj i j he')
  have hlen := nodupListLengthBound ys xs hn (by
    intro x hx
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
    exact hxs x ⟨i.val, hi⟩)
  have hsize : ys.length = xs.length + 1 := by simp [ys]
  omega

theorem exercise_14 (P : PartialOrderData α)
    (hInfinite : infiniteSubset (fun _ : α => True)) :
    ∃ S : SetOf α, infiniteSubset S ∧ (subchain P S ∨ antichainSubset P S) := by
  obtain ⟨f, b, _, hinj, hrel⟩ := infiniteHomogeneousSequence
    (fun a b => P.le a b ∨ P.le b a) (fun _ => True) hInfinite
  refine ⟨fun x => ∃ i, f i = x, injectiveSequenceRangeInfinite f hinj, ?_⟩
  cases b with
  | true =>
    left
    intro a b
    obtain ⟨i, hi⟩ := a.property
    obtain ⟨j, hj⟩ := b.property
    change P.le a.val b.val ∨ P.le b.val a.val
    rw [← hi, ← hj]
    by_cases he : i = j
    · subst j; exact Or.inl (P.refl _)
    · by_cases hij : i < j
      · exact (hrel i j hij).mpr rfl
      · exact ((hrel j i (by omega)).mpr rfl).symm
  | false =>
    right
    intro a b
    constructor
    · intro hab
      change P.le a.val b.val at hab
      obtain ⟨i, hi⟩ := a.property
      obtain ⟨j, hj⟩ := b.property
      have he : i = j := by
        by_cases he : i = j
        · exact he
        · have hab' : P.le (f i) (f j) := by simpa only [hi, hj] using hab
          by_cases hij : i < j
          · exact False.elim (Bool.false_ne_true ((hrel i j hij).mp (Or.inl hab')))
          · exact False.elim (Bool.false_ne_true ((hrel j i (by omega)).mp (Or.inr hab')))
      apply Subtype.ext
      exact hi.symm.trans ((congrArg f he).trans hj)
    · intro he
      subst b
      exact P.refl a.val
abbrev InfiniteChainOrAntichain := @exercise_14

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3

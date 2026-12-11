import Kaplansky.SetTheoryAndMetricSpaces.Section2_3.InjectionCycles

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_3
open Set Function Equiv
universe u

theorem injectionCycleDecomposition {α : Type u} (f : α → α) (hf : Injective f) :
    ∃ P : Set (Set α), Setoid.IsPartition P ∧ ∀ S ∈ P,
      (∃ x : α, ∃ n : ℕ, 0 < n ∧ f^[n] x = x ∧ S = range (fun i : ℕ => f^[i] x)) ∨
      (∃ a : ℤ ↪ α, bilateralCycle f a ∧ S = range a) ∨
      (∃ a : ℕ ↪ α, unilateralCycle f a ∧ S = range a) := by
  classical
  let s := Relation.EqvGen.setoid (fun x y : α => f x = y)
  have edge (x : α) : s x (f x) := Relation.EqvGen.rel _ _ rfl
  have iterRel (x : α) (n : ℕ) : s (f^[n] x) x := by
    induction n with
    | zero => exact s.refl' x
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact s.trans' (s.symm' (edge _)) ih
  have classEq (T : Set α) (x : α) (hx : x ∈ T)
      (hp : ∀ y, y ∈ T ↔ f y ∈ T) (hr : ∀ y ∈ T, s y x) :
      {y | s y x} = T := by
    have hk : s ≤ Setoid.ker (fun y => y ∈ T) := by
      apply Setoid.eqvGen_le
      intro a b hab
      subst b
      exact propext (hp a)
    exact Subset.antisymm (fun y hy => (hk hy).mpr hx) hr
  have periodicClass (x : α) (n : ℕ) (hn : 0 < n) (hp : f^[n] x = x) :
      {y | s y x} = range (fun i : ℕ => f^[i] x) := by
    apply classEq (range (fun i : ℕ => f^[i] x)) x ⟨0, rfl⟩ _ (fun y ⟨i, hi⟩ => hi ▸ iterRel x i)
    intro y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i + 1, Function.iterate_succ_apply' f i x⟩
    · rintro ⟨i, hi⟩
      cases i with
      | zero =>
        refine ⟨n - 1, hf ?_⟩
        rw [← Function.iterate_succ_apply' f (n - 1) x, show (n - 1).succ = n by omega, hp]
        exact hi
      | succ i =>
        exact ⟨i, hf (by simpa [Function.iterate_succ_apply'] using hi)⟩
  have bilateralClass (a : ℤ ↪ α) (ha : bilateralCycle f a) :
      {y | s y (a 0)} = range a := by
    have hr (i : ℤ) : s (a i) (a 0) := by
      induction i using Int.induction_on with
      | zero => exact s.refl' _
      | succ i ih =>
        exact s.trans' (s.symm' (by simpa [ha] using edge (a (i : ℤ)))) ih
      | pred i ih =>
        have he := edge (a (-(i : ℤ) - 1))
        rw [ha, sub_add_cancel] at he
        exact s.trans' he ih
    apply classEq (range a) (a 0) ⟨0, rfl⟩ _ (fun y ⟨i, hi⟩ => hi ▸ hr i)
    intro y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i + 1, (ha i).symm⟩
    · rintro ⟨i, hi⟩
      refine ⟨i - 1, hf ?_⟩
      rw [ha, sub_add_cancel]
      exact hi
  have unilateralClass (a : ℕ ↪ α) (ha : unilateralCycle f a) :
      {y | s y (a 0)} = range a := by
    have hr (i : ℕ) : s (a i) (a 0) := by
      induction i with
      | zero => exact s.refl' _
      | succ i ih => exact s.trans' (s.symm' (by simpa [ha.1] using edge (a i))) ih
    apply classEq (range a) (a 0) ⟨0, rfl⟩ _ (fun y ⟨i, hi⟩ => hi ▸ hr i)
    intro y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i + 1, (ha.1 i).symm⟩
    · rintro ⟨i, hi⟩
      cases i with
      | zero => exact False.elim (ha.2 ⟨y, hi.symm⟩)
      | succ i => exact ⟨i, hf ((ha.1 i).trans hi)⟩
  refine ⟨s.classes, s.isPartition_classes, ?_⟩
  rintro S ⟨x, rfl⟩
  let D := ⋂ n : ℕ, range (f^[n])
  have hcore := bijectiveCore f hf
  by_cases hx : x ∈ D
  · have hbij : BijOn f D D := by
      have hd : f '' D = D := hcore.1.1
      simpa only [hd] using (hf.bijOn_image (s := D))
    let g : Perm D := hbij.equiv f
    let z : D := ⟨x, hx⟩
    have hg (y : D) : (g y : α) = f y := rfl
    have hpow (i : ℕ) (y : D) : ((g ^ i) y : α) = f^[i] y := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', Perm.mul_apply, hg, ih, Function.iterate_succ_apply']
    rcases (permutationCycleDecomposition g).2 z with ⟨n, hn, hp, _⟩ | ⟨a, ha0, ha, _⟩
    · left
      have hp' : f^[n] x = x := by
        have hh := congrArg Subtype.val hp
        simpa [← Perm.coe_pow, hpow, z] using hh
      exact ⟨x, n, hn, hp', periodicClass x n hn hp'⟩
    · right; left
      let b : ℤ ↪ α := a.trans ⟨Subtype.val, Subtype.val_injective⟩
      have hb : bilateralCycle f b := fun i => congrArg Subtype.val (ha i)
      refine ⟨b, hb, ?_⟩
      have hb0 : b 0 = x := congrArg Subtype.val ha0
      rw [← hb0]
      exact bilateralClass b hb
  · obtain ⟨a, ha, n, hn⟩ := (hcore.2 x).mp hx
    have hinj : Injective (fun i : ℕ => f^[i] a) := by
      intro i j hij
      wlog hle : i ≤ j generalizing i j
      · exact (this hij.symm (by omega)).symm
      by_contra hne
      have hlt : i < j := lt_of_le_of_ne hle hne
      have he : f^[j - i] a = a := Function.iterate_cancel hf hij.symm
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - i ≠ 0)
      rw [hk, Function.iterate_succ_apply'] at he
      exact ha ⟨f^[k] a, he⟩
    let b : ℕ ↪ α := ⟨_, hinj⟩
    have hb : unilateralCycle f b :=
      ⟨fun i => (Function.iterate_succ_apply' f i a).symm, ha⟩
    right; right
    refine ⟨b, hb, ?_⟩
    have hxa : s x a := hn ▸ iterRel a n
    have heq : {y | s y x} = {y | s y a} := by
      ext y
      exact ⟨fun h => s.trans' h hxa, fun h => s.trans' h (s.symm' hxa)⟩
    exact heq.trans (unilateralClass b hb)
abbrev InjectionCycleDecomposition := @injectionCycleDecomposition

end Kaplansky.SetTheoryAndMetricSpaces.Section2_3

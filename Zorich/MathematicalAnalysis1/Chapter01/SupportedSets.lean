import Zorich.MathematicalAnalysis1.Chapter01.ChoiceCodes
import Mathlib.Order.Filter.AtTopBot.Finite

/-! A set belongs to the model if it and all sets reached by descending
a finite membership chain are fixed by all sufficiently late exchanges.
Different members of one set may have different support bounds. -/

namespace Zorich.MathematicalAnalysis1.Chapter01.ChoiceModel
noncomputable section
open ZFSet Filter
open scoped Classical

def supportedAt : ℕ → Code → Prop
  | 0, x => ∀ᶠ i in atTop, permute i x = x
  | n+1, x => ∀ y ∈ contents x, supportedAt n y

def hereditary (x : Code) := ∀ n, supportedAt n x

theorem hereditary_member {x y : Code} (hx : hereditary x) (hy : y ∈ contents x) :
    hereditary y := fun n => hx (n+1) y hy

private theorem stable_image (i n : ℕ) (x : Code) (h : supportedAt n x) :
    supportedAt n (permute i x) := by
  induction n generalizing x with
  | zero =>
    rw [supportedAt] at h ⊢
    filter_upwards [h] with j fixed
    rw [permute_comm j i, fixed]
  | succ n ih =>
    intro y hy
    obtain ⟨z,hz,rfl⟩ := (mem_permuted i x y).mp hy
    exact ih z (h z hz)

abbrev Object := {x : Code // hereditary x}

instance : Membership Object Object := ⟨fun A x => x.val ∈ contents A.val⟩

theorem object_ext {A B : Object} (same : ∀ x : Object, x ∈ A ↔ x ∈ B) : A = B := by
  apply Subtype.ext
  apply contents_twice.injective
  apply ZFSet.ext
  intro y
  exact ⟨fun h => (same ⟨y,hereditary_member A.property h⟩).mp h,
    fun h => (same ⟨y,hereditary_member B.property h⟩).mpr h⟩

def flip (i : ℕ) (x : Object) : Object :=
  ⟨permute i x.val, fun n => stable_image i n x.val (x.property n)⟩

theorem flip_twice (i : ℕ) : Function.Involutive (flip i) := fun x =>
  Subtype.ext (permute_twice i x.val)

theorem flip_mem (i : ℕ) (x A : Object) : flip i x ∈ flip i A ↔ x ∈ A :=
  permute_mem i A.val x.val

theorem eventually_fixed (x : Object) : ∀ᶠ i in atTop, flip i x = x :=
  (show ∀ᶠ i in atTop, permute i x.val = x.val from x.property 0).mono
    fun _ fixed => Subtype.ext fixed

-- The ambient bound gives a small collection. Invariance of the
-- membership test places this collection itself in the model.
theorem collect (test : Object → Prop) (bound : Code)
    (small : ∀ x, test x → x.val ∈ bound)
    (stable : ∀ᶠ i in atTop, ∀ x, test (flip i x) ↔ test x) :
    ∃ A : Object, ∀ x, x ∈ A ↔ test x := by
  let members := bound.sep fun y => ∃ x : Object, x.val = y ∧ test x
  let A := contents members
  have describes (y : Code) :
      y ∈ contents A ↔ ∃ x : Object, x.val = y ∧ test x := by
    unfold A members
    rw [contents_twice, mem_sep]
    exact ⟨And.right, fun ⟨x,h,t⟩ => ⟨h ▸ small x t, x,h,t⟩⟩
  have good : hereditary A := by
    intro n
    cases n with
    | zero =>
      rw [supportedAt]
      filter_upwards [stable] with i invariant
      apply contents_twice.injective
      apply ZFSet.ext
      intro y
      rw [mem_permuted, describes]
      constructor
      · rintro ⟨z,hz,rfl⟩
        obtain ⟨x,rfl,h⟩ := (describes z).mp hz
        exact ⟨flip i x,rfl,(invariant x).mpr h⟩
      rintro ⟨x,rfl,h⟩
      exact ⟨_,(describes _).mpr ⟨flip i x,rfl,(invariant x).mpr h⟩,permute_twice i x.val⟩
    | succ n =>
      intro y hy
      obtain ⟨x,rfl,_⟩ := (describes y).mp hy
      exact x.property n
  refine ⟨⟨A,good⟩,fun x => (describes x.val).trans ?_⟩
  exact ⟨fun ⟨y,h,t⟩ => (Subtype.ext h : y = x) ▸ t, fun t => ⟨x,rfl,t⟩⟩

theorem pair_exists (x y : Object) :
    ∃ A : Object, ∀ z, z ∈ A ↔ z = x ∨ z = y := by
  apply collect _ {x.val,y.val}
  · rintro z (rfl | rfl) <;> simp
  filter_upwards [eventually_fixed x, eventually_fixed y] with i hx hy z
  have inject := (flip_twice i).injective
  exact or_congr (by conv => lhs; rhs; rw [← hx]
                     exact inject.eq_iff)
    (by conv => lhs; rhs; rw [← hy]
        exact inject.eq_iff)

theorem union_exists (A : Object) :
    ∃ U : Object, ∀ x, x ∈ U ↔ ∃ Y ∈ A, x ∈ Y := by
  apply collect _ (ZFSet.iUnion fun y : contents A.val => contents y.val)
  · rintro x ⟨Y,hY,hx⟩
    exact mem_iUnion.mpr ⟨⟨Y.val,hY⟩,hx⟩
  filter_upwards [eventually_fixed A] with i fixed x
  have forward (y : Object) : (∃ Y ∈ A, y ∈ Y) → ∃ Y ∈ A, flip i y ∈ Y := by
    rintro ⟨Y,hY,hy⟩
    exact ⟨flip i Y, fixed ▸ (flip_mem i Y A).mpr hY,(flip_mem i y Y).mpr hy⟩
  exact ⟨fun h => by simpa only [flip_twice i x] using forward _ h, forward x⟩

theorem power_exists (A : Object) :
    ∃ P : Object, ∀ Y, Y ∈ P ↔ ∀ x ∈ Y, x ∈ A := by
  apply collect _ (ZFSet.range fun S : powerset (contents A.val) => contents S.val)
  · intro Y sub
    have included : contents Y.val ⊆ contents A.val :=
      fun x hx => sub ⟨x,hereditary_member Y.property hx⟩ hx
    exact mem_range.mpr ⟨⟨_,mem_powerset.mpr included⟩,contents_twice Y.val⟩
  filter_upwards [eventually_fixed A] with i fixed Y
  have forward (Z : Object) : (∀ x ∈ Z, x ∈ A) → ∀ x ∈ flip i Z, x ∈ A := by
    intro sub x hx
    obtain ⟨z,rfl⟩ := (flip_twice i).surjective x
    exact fixed ▸ (flip_mem i z A).mpr (sub z ((flip_mem i z Z).mp hx))
  exact ⟨fun h => by simpa only [flip_twice i Y] using forward _ h, forward Y⟩

end
end Zorich.MathematicalAnalysis1.Chapter01.ChoiceModel

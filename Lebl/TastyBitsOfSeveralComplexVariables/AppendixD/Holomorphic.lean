import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Mappings
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Identity
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixD.Groups
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixD.Rings
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.NormNum

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixD
open Set

section
variable {U : Set ℂ}

def represented (e : Equiv.Perm U) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ ∀ z : U, f z = (e z).val

private lemma compose {e g : Equiv.Perm U} (he : represented e) (hg : represented g) :
    represented (e * g) := by
  obtain ⟨f, df, ef⟩ := he
  obtain ⟨k, dk, ek⟩ := hg
  have m : MapsTo k U U := by
    intro x hx
    rw [show k x = _ from ek ⟨x, hx⟩]
    exact (g ⟨x, hx⟩).property
  exact ⟨f ∘ k, df.comp dk m, fun z => (congrArg f (ek z)).trans (ef (g z))⟩

def p225_l19 (U : Set ℂ) (_o : IsOpen U) : Subgroup (Equiv.Perm U) where
  carrier := {e | represented e ∧ represented e⁻¹}
  one_mem' := by
    have h : represented (1 : Equiv.Perm U) := ⟨id, differentiableOn_id, fun _ => rfl⟩
    exact ⟨h, by rw [inv_one]; exact h⟩
  mul_mem' := by
    intro e g he hg
    refine ⟨compose he.1 hg.1, ?_⟩
    rw [mul_inv_rev]
    exact compose hg.2 he.2
  inv_mem' := by
    intro e he
    exact ⟨he.2, by rw [inv_inv]; exact he.1⟩
abbrev AutomorphismGroup := p225_l19

theorem p225_l20 (o : IsOpen U) (e : Equiv.Perm U) (f : ℂ → ℂ)
    (ef : ∀ z : U, f z = (e z).val) :
    e ∈ p225_l19 U o ↔ AppendixB.p208_l20 U U f := by
  have b : BijOn f U U := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [show f x = _ from ef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro x hx y hy h
      have h' : e ⟨x, hx⟩ = e ⟨y, hy⟩ :=
        Subtype.ext (((ef ⟨x, hx⟩).symm.trans h).trans (ef ⟨y, hy⟩))
      exact congrArg Subtype.val (e.injective h')
    · intro x hx
      let z : U := ⟨x, hx⟩
      exact ⟨_, (e.symm z).property, (ef (e.symm z)).trans
        (congrArg Subtype.val (e.apply_symm_apply z))⟩
  have ei (z : U) : Function.invFunOn f U z = ((e⁻¹) z).val := by
    have h := b.injOn.leftInvOn_invFunOn (e.symm z).property
    rw [ef (e.symm z), e.apply_symm_apply] at h
    exact h
  constructor
  · rintro ⟨⟨g, dg, eg⟩, ⟨k, dk, ek⟩⟩
    exact ⟨dg.congr (fun z hz => (ef ⟨z, hz⟩).trans (eg ⟨z, hz⟩).symm), b,
      dk.congr (fun z hz => (ei ⟨z, hz⟩).trans (ek ⟨z, hz⟩).symm)⟩
  · exact fun h => ⟨⟨f, h.1, ef⟩, ⟨_, h.2.2, ei⟩⟩
abbrev AutomorphismMembership := @p225_l20

theorem p225_l21 :
    ∃ t r : Equiv.Perm (univ : Set ℂ),
      t ∈ p225_l19 univ isOpen_univ ∧ r ∈ p225_l19 univ isOpen_univ ∧
      (∀ z : (univ : Set ℂ), (t z).val = z.val + 1 ∧ (r z).val = -z.val ∧
        ((t * r) z).val = -z.val + 1 ∧ ((r * t) z).val = -z.val - 1) ∧ t * r ≠ r * t := by
  let t : Equiv.Perm (univ : Set ℂ) :=
    { toFun := fun z => ⟨z.val + 1, mem_univ _⟩
      invFun := fun z => ⟨z.val - 1, mem_univ _⟩
      left_inv := fun z => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun z => Subtype.ext (sub_add_cancel _ _) }
  let r : Equiv.Perm (univ : Set ℂ) :=
    { toFun := fun z => ⟨-z.val, mem_univ _⟩
      invFun := fun z => ⟨-z.val, mem_univ _⟩
      left_inv := fun z => Subtype.ext (neg_neg _)
      right_inv := fun z => Subtype.ext (neg_neg _) }
  refine ⟨t, r, ⟨⟨fun z => z + 1, by fun_prop, fun _ => rfl⟩,
    ⟨fun z => z - 1, by fun_prop, fun _ => rfl⟩⟩,
    ⟨⟨fun z => -z, by fun_prop, fun _ => rfl⟩,
     ⟨fun z => -z, by fun_prop, fun _ => rfl⟩⟩, ?_, ?_⟩
  · intro z
    refine ⟨rfl, rfl, rfl, ?_⟩
    change -(z.val + 1) = -z.val - 1
    simp [sub_eq_add_neg, add_comm]
  · intro h
    have a := congrArg (fun e : Equiv.Perm (univ : Set ℂ) => (e ⟨0, mem_univ _⟩).val) h
    change -(0 : ℂ) + 1 = -(0 + 1) at a
    norm_num at a
abbrev PlaneAutomorphismsDoNotCommute := p225_l21

end

open Chapter01
variable {n : ℕ} {U : Set (Space n)}

abbrev p226_l27 := @Chapter01.definition_1_2_9
abbrev HolomorphicFunctionRing := @p226_l27

theorem p226_l28_corrected (o : IsOpen U) :
    Nontrivial (definition_1_2_9 U o) ↔ U.Nonempty := by
  rw [definition_D_2]
  constructor
  · intro h
    by_contra he
    exact h (Subtype.ext (funext fun z => (he ⟨z.val, z.property⟩).elim))
  · rintro ⟨x, hx⟩ h
    exact (one_ne_zero : (1 : ℂ) ≠ 0)
      (congrArg (fun f : definition_1_2_9 U o => f.val ⟨x, hx⟩) h)
abbrev NontrivialExactlyOnNonemptyOpen := @p226_l28_corrected

theorem p226_l28_empty (n : ℕ) :
    (1 : definition_1_2_9 (∅ : Set (Space n)) isOpen_empty) = 0 := by
  exact Subtype.ext (funext fun x => (notMem_empty _ x.property).elim)
abbrev EmptyOpenCollapsesConstants := p226_l28_empty

theorem p226_l29 (o : IsOpen U) (f : definition_1_2_9 U o) :
    IsUnit f ↔ ∀ x : U, f.val x ≠ 0 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨g, hg⟩ x
    have h : f.val x * g.val x = 1 :=
      congrArg (fun b : definition_1_2_9 U o => b.val x) hg
    intro hx
    rw [hx, zero_mul] at h
    exact zero_ne_one h
  · intro h
    obtain ⟨F, d, e⟩ := f.property
    have nz : ∀ x ∈ U, F x ≠ 0 := by
      intro x hx
      exact (e ⟨x, hx⟩).trans_ne (h ⟨x, hx⟩)
    have g : (fun x : U => (f.val x)⁻¹) ∈ definition_1_2_9 U o :=
      ⟨F⁻¹, of_joint o ((joint o d).inv nz), fun x => congrArg Inv.inv (e x)⟩
    exact ⟨⟨_, g⟩, Subtype.ext (funext fun x => mul_inv_cancel₀ (h x))⟩
abbrev HolomorphicUnitCriterion := @p226_l29

def p226_l30 (o : IsOpen U) : CommGroup (definition_1_2_9 U o)ˣ := inferInstance
abbrev HolomorphicUnitGroup := @p226_l30

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixD

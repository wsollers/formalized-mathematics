import Laures.ABasicCourseInTopology.Chapter07.Torus
import Laures.ABasicCourseInTopology.Chapter07.TwoArcs
import Laures.ABasicCourseInTopology.Chapter05.Actions
import Mathlib.Algebra.Group.Int.Units

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter05 Chapter06 ContinuousMap
open scoped unitInterval

local instance : TopologicalSpace (Torus ≃ₜ Torus) := Chapter05.autTopology
abbrev PointStabilizer := {e : Torus ≃ₜ Torus // e 1 = 1}

lemma evalContinuous : Continuous (fun z : (Torus ≃ₜ Torus) × Torus => z.1 z.2) :=
  Chapter04.corollary_4_4_9.comp
    ((autContinuous.mp (show Continuous (fun e : Torus ≃ₜ Torus => e) from continuous_id)).prodMap continuous_id)

def p158_l36 : (Torus ≃ₜ Torus) ≃ₜ Torus × PointStabilizer where
  toFun e := (e 1,⟨e.trans (Homeomorph.mulLeft (e 1)⁻¹),inv_mul_cancel _⟩)
  invFun z := z.2.val.trans (Homeomorph.mulLeft z.1)
  left_inv e := Homeomorph.ext fun x => mul_inv_cancel_left _ _
  right_inv z := by
    apply Prod.ext
    · change z.1 * z.2.val 1 = z.1
      rw [z.2.property,mul_one]
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    change (z.1 * z.2.val 1)⁻¹ * (z.1 * z.2.val x) = z.2.val x
    rw [z.2.property,mul_one,inv_mul_cancel_left]
  continuous_toFun := by
    have ev : Continuous (fun e : Torus ≃ₜ Torus => e 1) :=
      evalContinuous.comp (continuous_id.prodMk continuous_const)
    apply ev.prodMk
    apply Continuous.subtype_mk
    exact autContinuous.mpr (continuous_of_continuous_uncurry _
      ((ev.comp continuous_fst).inv.mul evalContinuous))
  continuous_invFun := autContinuous.mpr (continuous_of_continuous_uncurry _
    (continuous_fst.fst.mul (evalContinuous.comp
      ((continuous_subtype_val.comp continuous_fst.snd).prodMk continuous_snd))))
abbrev SplitOffTranslation := p158_l36

def windAt (e : Torus ≃ₜ Torus) (z : Torus) : Z × Z ≃* Z × Z :=
  ((p154_l36 z).symm.trans (corollary_7_1_17 e.toHomotopyEquiv z)).trans (p154_l36 (e z))

def p158_l39 (e : PointStabilizer) : Z × Z ≃* Z × Z := windAt e.val 1
abbrev StabilizerOnLattice := p158_l39

theorem p159_l13 (a b c d : ℤ) : IsUnit (a*d-b*c) ↔ a*d-b*c = 1 ∨ a*d-b*c = -1 :=
  Int.isUnit_iff
abbrev DeterminantSigns := p159_l13

theorem figure_7_16 :
    ∃ f : C(I,Bool → ℂ), (∀ t, Function.Injective (f t)) ∧
      (∀ b, f 1 b = f 0 (!b)) ∧ f 1 ≠ f 0 := by
  let p := fun t : I => Wrap (t.val/2)
  let f := fun t : I => fun b : Bool => if b then (p t).val else (-p t).val
  have c : Continuous f := continuous_pi fun b => by
    cases b <;> simp [f,p] <;> fun_prop
  have h (t) : Function.Injective (f t) := by
    intro a b e
    cases a <;> cases b <;> first | rfl | exact (Circle.neg_ne_self (p t)
      (Circle.coe_injective e)).elim | exact (Circle.neg_ne_self (p t) (Circle.coe_injective e.symm)).elim
  have startPoint : p 0 = 1 := by simp [p]
  have halfTurn : p 1 = -1 := turns_half
  have s (b : Bool) : f 1 b = f 0 (!b) := by cases b <;> simp [f,startPoint,halfTurn]
  exact ⟨⟨f,c⟩,h,s,fun e => Bool.false_ne_true (h 0 ((s true).symm.trans (congrFun e true)))⟩
abbrev ExchangingStrands := figure_7_16

end Laures.ABasicCourseInTopology.Chapter07

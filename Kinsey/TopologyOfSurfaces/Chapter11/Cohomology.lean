import Kinsey.TopologyOfSurfaces.Chapter11.Forms
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 ContinuousAlternatingMap
open scoped ContDiff
noncomputable section

abbrev Domain (n : ℕ) := Fin n → ℝ
abbrev LocalForm (n k : ℕ) := Domain n → Domain n [⋀^Fin k]→L[ℝ] ℝ

variable {N d n m k : ℕ} {M : Set (Point N)}

/-- Smooth plots, including overlapping and noninjective parametrizations. -/
abbrev Param (M : Set (Point N)) (n : ℕ) :=
  {p : Domain n → M // ContDiff ℝ ∞ (fun x => (p x).val)}

def restrictParam (p : Param M n) (g : Domain m → Domain n) (hg : ContDiff ℝ ∞ g) :
    Param M m := ⟨p.val ∘ g,p.property.comp hg⟩

abbrev Family (M : Set (Point N)) (k : ℕ) :=
  ∀ n : ℕ, Param M n → LocalForm n k

def compatible (a : Family M k) :=
  (∀ n p, ContDiff ℝ ∞ (a n p)) ∧
    ∀ n m p (g : Domain m → Domain n) (hg : ContDiff ℝ ∞ g) x,
      a m (restrictParam p g hg) x =
        (a n p (g x)).compContinuousLinearMap (fderiv ℝ g x)

/-- A form is specified on all smooth parametrizations, with pullback compatibility. -/
def definition_11_24 (_ : SmoothSubmanifold d M) (k : ℕ) : AddSubgroup (Family M k) where
  carrier := {a | compatible a}
  zero_mem' := by
    refine ⟨fun _ _ => contDiff_const,fun n m p g hg x => ?_⟩
    ext v; rfl
  add_mem' := by
    intro a b ha hb
    refine ⟨fun n p => (ha.1 n p).add (hb.1 n p),fun n m p g hg x => ?_⟩
    simp only [Pi.add_apply,ha.2 n m p g hg x,hb.2 n m p g hg x]
    ext v; rfl
  neg_mem' := by
    intro a ha
    refine ⟨fun n p => (ha.1 n p).neg,fun n m p g hg x => ?_⟩
    simp only [Pi.neg_apply,ha.2 n m p g hg x]
    ext v; rfl
abbrev SmoothForms := @definition_11_24

variable {H : SmoothSubmanifold d M}
abbrev Form (H : SmoothSubmanifold d M) (k : ℕ) := ↥(SmoothForms H k)

lemma smoothParam (a : Form H k) (p : Param M n) : ContDiff ℝ ∞ (a.val n p) :=
  a.property.1 n p

lemma paramDerivative (a : Form H k) (p : Param M n) :
    Differentiable ℝ (a.val n p) := (smoothParam a p).differentiable (by simp)

lemma differentiates {a : LocalForm n k} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (extDeriv a) := by
  let alternate := alternatizeUncurryFinCLM (n := k) ℝ (Domain n) ℝ
  change ContDiff ℝ ∞ (alternate ∘ fderiv ℝ a)
  exact alternate.contDiff.comp (contDiff_infty_iff_fderiv.mp ha).2

def p250_l04 (H : SmoothSubmanifold d M) (k : ℕ) : Form H k →+ Form H (k+1) where
  toFun a := ⟨fun n p => extDeriv (a.val n p), by
    refine ⟨fun n p => differentiates (smoothParam a p),fun n m p g hg x => ?_⟩
    have h := funext (a.property.2 n m p g hg)
    change extDeriv (a.val m (restrictParam p g hg)) x = _
    rw [h]
    have twiceSmooth : ContDiff ℝ 2 g := contDiff_infty.mp hg 2
    exact extDeriv_pullback (paramDerivative a p (g x)) twiceSmooth.contDiffAt (by simp)⟩
  map_zero' := by
    apply Subtype.ext; funext n p x
    change extDeriv (0 : LocalForm n k) x = 0
    ext v; simp [extDeriv,alternatizeUncurryFin_apply]
  map_add' a b := by
    apply Subtype.ext; funext n p x
    exact extDeriv_add (paramDerivative a p x) (paramDerivative b p x)
abbrev Exterior := @p250_l04

theorem p250_l05 (a : Form H k) : Exterior H (k+1) (Exterior H k a) = 0 := by
  apply Subtype.ext; funext n p
  have twiceSmooth : ContDiff ℝ 2 (a.val n p) := contDiff_infty.mp (smoothParam a p) 2
  exact extDeriv_extDeriv twiceSmooth (by simp)
abbrev ExteriorSquared := @p250_l05

def definition_11_28 (H : SmoothSubmanifold d M) (k : ℕ) : AddSubgroup (Form H k) :=
  (Exterior H k).ker
abbrev ClosedForms := @definition_11_28

def definition_11_29 (H : SmoothSubmanifold d M) : (k : ℕ) → AddSubgroup (Form H k)
  | 0 => ⊥
  | k+1 => (Exterior H k).range
abbrev ExactForms := @definition_11_29

theorem p251_l20 (H : SmoothSubmanifold d M) (k : ℕ) : ExactForms H k ≤ ClosedForms H k := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    rintro _ ⟨a,rfl⟩
    exact p250_l05 a
abbrev ExactImpliesClosed := @p251_l20

def definition_11_30 (a b : Form H k) : Prop := a - b ∈ ExactForms H k
abbrev Cohomologous := @definition_11_30

def exactInClosed (H : SmoothSubmanifold d M) (k : ℕ) :=
  (ExactForms H k).comap (ClosedForms H k).subtype

abbrev definition_11_31 (H : SmoothSubmanifold d M) (k : ℕ) :=
  ↥(ClosedForms H k) ⧸ exactInClosed H k
abbrev DeRhamGroup := @definition_11_31

theorem p252_l06 (a b : ClosedForms H k) :
    (QuotientAddGroup.mk a : DeRhamGroup H k) = QuotientAddGroup.mk b ↔
      Cohomologous a.val b.val :=
  QuotientAddGroup.eq_iff_sub_mem
abbrev DeRhamClassEquality := @p252_l06

end
end Kinsey.TopologyOfSurfaces.Chapter11

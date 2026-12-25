import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Intrinsic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
## The real coefficients in the comparison on p. 223

Lebl allows complex-valued forms but states the comparison with
singular cohomology over the reals. This supplied prerequisite
constructs the real de Rham groups as a retract of those computed
with complex-valued forms. It does not assert the comparison with
singular cochains.

Projection onto the real part is compatible with all coordinate
changes. Since it commutes with the exterior derivative it preserves
closed forms and exact forms, hence passes to their quotient.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Filter Function
open scoped Topology ContDiff
namespace Intrinsic

variable {n k q : ℕ} {M : Set (R n)}

def realValue : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

def postcompose (k q : ℕ) : Fiber k q →L[ℝ] Fiber k q :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (R k) ℂ ℂ (Fin q) realValue

lemma realValue_apply (z : ℂ) : realValue z = (z.re : ℂ) := rfl

def project (M : Set (R n)) (k q : ℕ) : forms M k q →ₗ[ℝ] forms M k q where
  toFun w := ⟨fun c => postcompose k q ∘ w.val c, by
    refine ⟨fun c => (postcompose k q).contDiff.comp_contDiffOn (smoothComponent w c), ?_, ?_⟩
    · intro c x hx
      simp only [comp_apply, w.property.2.1 c x hx, map_zero]
    intro c d x hx
    simp only [comp_apply, w.property.2.2 c d x hx]
    ext v
    rfl⟩
  map_add' w u := by
    apply Subtype.ext
    funext c x
    exact map_add (postcompose k q) _ _
  map_smul' a w := by
    apply Subtype.ext
    funext c x
    exact map_smul (postcompose k q) _ _

lemma project_apply (w : forms M k q) (c : Patch M k) (x : R k) (v : Fin q → R k) :
    (project M k q w).val c x v = realValue (w.val c x v) := rfl

lemma project_idempotent (w : forms M k q) :
    project M k q (project M k q w) = project M k q w := by
  apply Subtype.ext
  funext c x
  ext v
  simp only [project_apply, realValue_apply, Complex.ofReal_re]

/-- The projection does not change the alternating signs and
commutes with the real derivative within the chart. -/
lemma project_differential (w : forms M k q) :
    project M k (q + 1) (differential M k q w) = differential M k q (project M k q w) := by
  apply Subtype.ext
  funext c x
  change postcompose k (q + 1) (values w c x) = values (project M k q w) c x
  by_cases hx : x ∈ source c
  · have diff := (smoothComponent w c x hx).differentiableWithinAt (by simp)
    have linear := (postcompose k q).hasFDerivAt (x := w.val c x)
    have derivative := (linear.comp_hasFDerivWithinAt (f := w.val c) x
      diff.hasFDerivWithinAt).fderivWithin (uniqueSource c x hx)
    rw [onSource w c hx, onSource _ c hx]
    change postcompose k (q + 1) (extDerivWithin (w.val c) (source c) x) =
      extDerivWithin (postcompose k q ∘ w.val c) (source c) x
    unfold extDerivWithin
    rw [derivative]
    ext v
    change realValue (ContinuousAlternatingMap.alternatizeUncurryFin _ v) = _
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    rfl
  · simp [values, hx]

/-- Fixed points of real projection. The pointwise criterion below
identifies them with forms having real values on all real arguments. -/
def realForms (M : Set (R n)) (k q : ℕ) : Submodule ℝ (forms M k q) :=
  { carrier := {w | project M k q w = w}
    zero_mem' := map_zero _
    add_mem' := fun {w u} hw hu => (map_add (project M k q) w u).trans (congrArg₂ (· + ·) hw hu)
    smul_mem' := fun a w hw => (map_smul (project M k q) a w).trans (congrArg (a • ·) hw) }

lemma mem_realForms {w : forms M k q} : w ∈ realForms M k q ↔ project M k q w = w :=
  Iff.rfl

lemma real_iff (w : forms M k q) :
    w ∈ realForms M k q ↔
      ∀ c x v, (w.val c x v).im = 0 := by
  rw [mem_realForms]
  constructor
  · intro h c x v
    have same := congrArg (fun u : forms M k q => u.val c x v) h
    change realValue (w.val c x v) = w.val c x v at same
    exact congrArg Complex.im same.symm
  · intro h
    apply Subtype.ext
    funext c x
    ext v
    exact Complex.ext rfl (h c x v).symm

def realDifferential (M : Set (R n)) (k q : ℕ) :
    realForms M k q →ₗ[ℝ] realForms M k (q + 1) :=
  ((differential M k q).comp (realForms M k q).subtype).codRestrict
    (realForms M k (q + 1)) fun w => by
      apply mem_realForms.mpr
      change project M k (q + 1) (differential M k q w.val) = differential M k q w.val
      rw [project_differential, mem_realForms.mp w.property]

lemma realSquare (embedded : EmbeddedWithBoundary M k) (q : ℕ) :
    (realDifferential M k (q + 1)).comp (realDifferential M k q) = 0 := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  exact LinearMap.congr_fun ((p223_l43 embedded).2.1 q) w.val

/-- In degree zero the preceding map has zero image. -/
def preceding (M : Set (R n)) (k : ℕ) : (q : ℕ) → forms M k (q - 1) →ₗ[ℝ] forms M k q
  | 0 => 0
  | q + 1 => differential M k q

def realPreceding (M : Set (R n)) (k : ℕ) :
    (q : ℕ) → realForms M k (q - 1) →ₗ[ℝ] realForms M k q
  | 0 => 0
  | q + 1 => realDifferential M k q

lemma previousZero (embedded : EmbeddedWithBoundary M k) (q : ℕ) :
    (differential M k q).comp (preceding M k q) = 0 := by
  cases q with
  | zero => exact LinearMap.ext fun _ => map_zero (differential M k 0)
  | succ q => exact (p223_l43 embedded).2.1 q

lemma realPreviousZero (embedded : EmbeddedWithBoundary M k) (q : ℕ) :
    (realDifferential M k q).comp (realPreceding M k q) = 0 := by
  cases q with
  | zero => exact LinearMap.ext fun _ => map_zero (realDifferential M k 0)
  | succ q => exact realSquare embedded q

-- Use the inherited additive groups for these nested submodules.
instance realFormsGroup (M : Set (R n)) (k q : ℕ) : AddCommGroup (realForms M k q) :=
  @Submodule.addCommGroup ℝ (forms M k q) _ _ _ (realForms M k q)

instance closedFormsGroup (M : Set (R n)) (k q : ℕ) :
    AddCommGroup (LinearMap.ker (differential M k q)) :=
  @Submodule.addCommGroup ℝ (forms M k q) _ _ _ (LinearMap.ker (differential M k q))

def realExact (M : Set (R n)) (k q : ℕ) :=
  coboundaries (E := realForms M k (q - 1)) (F := realForms M k q) (G := realForms M k (q + 1))
    (realPreceding M k q) (realDifferential M k q)

def complexExact (M : Set (R n)) (k q : ℕ) :=
  coboundaries (E := forms M k (q - 1)) (F := forms M k q) (G := forms M k (q + 1))
    (preceding M k q) (differential M k q)

/-- In degree zero the image used for the quotient is exactly the
image of the map from the trivial space, as in the printed complex. -/
lemma realInitial (M : Set (R n)) (k : ℕ) :
    realExact M k 0 =
      coboundaries (E := Fin 0 → ℝ) (F := realForms M k 0) (G := realForms M k 1)
        (0 : (Fin 0 → ℝ) →ₗ[ℝ] realForms M k 0) (realDifferential M k 0) := by
  rw [p223_l52]
  ext w
  rw [Submodule.mem_bot]
  change (∃ u, realPreceding M k 0 u = w.val) ↔ w = 0
  constructor
  · rintro ⟨u, h⟩
    exact Subtype.ext h.symm
  · rintro rfl
    exact ⟨0, rfl⟩

abbrev realClasses (M : Set (R n)) (k q : ℕ) :=
  (LinearMap.ker (realDifferential M k q)) ⧸ realExact M k q

abbrev classes (M : Set (R n)) (k q : ℕ) :=
  (LinearMap.ker (differential M k q)) ⧸ complexExact M k q

/-- Inclusion and real part on closed forms. -/
def includeClosed (M : Set (R n)) (k q : ℕ) :
    LinearMap.ker (realDifferential M k q) →ₗ[ℝ] LinearMap.ker (differential M k q) where
  toFun w := ⟨w.val.val, congrArg Subtype.val (LinearMap.mem_ker.mp w.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def projectClosed (M : Set (R n)) (k q : ℕ) :
    LinearMap.ker (differential M k q) →ₗ[ℝ] LinearMap.ker (realDifferential M k q) where
  toFun w := ⟨⟨project M k q w.val, project_idempotent w.val⟩, by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change differential M k q (project M k q w.val) = 0
    rw [← project_differential, LinearMap.mem_ker.mp w.property, map_zero]⟩
  map_add' x y := Subtype.ext (Subtype.ext (map_add (project M k q) x.val y.val))
  map_smul' a x := Subtype.ext (Subtype.ext (map_smul (project M k q) a x.val))

lemma projectPrevious (w : forms M k (q - 1)) :
    project M k q (preceding M k q w) = preceding M k q (project M k (q - 1) w) := by
  cases q with
  | zero => exact map_zero (project M k 0)
  | succ q => exact project_differential w

lemma previousRealValue (w : realForms M k (q - 1)) :
    (realPreceding M k q w).val = preceding M k q w.val := by
  cases q <;> rfl

/-- Inclusion takes every real primitive to a complex primitive. -/
def includeClasses (M : Set (R n)) (k q : ℕ) :
    realClasses M k q →ₗ[ℝ] classes M k q := by
  refine Submodule.mapQ (realExact M k q) (complexExact M k q) (includeClosed M k q) ?_
  intro w hw
  change ∃ u, realPreceding M k q u = w.val at hw
  obtain ⟨u, same⟩ := hw
  change ∃ v, preceding M k q v = w.val.val
  exact ⟨u.val, (previousRealValue u).symm.trans (congrArg Subtype.val same)⟩

/-- A change of representative by an exact form changes its real
part by the differential of the projected primitive. -/
def projectClasses (M : Set (R n)) (k q : ℕ) :
    classes M k q →ₗ[ℝ] realClasses M k q := by
  refine Submodule.mapQ (complexExact M k q) (realExact M k q) (projectClosed M k q) ?_
  intro w hw
  change ∃ u, preceding M k q u = w.val at hw
  obtain ⟨u, same⟩ := hw
  change ∃ v, realPreceding M k q v = (projectClosed M k q w).val
  refine ⟨⟨project M k (q - 1) u, project_idempotent u⟩, Subtype.ext ?_⟩
  rw [previousRealValue]
  change preceding M k q (project M k (q - 1) u) = project M k q w.val
  rw [← projectPrevious, same]

/-- A real form with a complex primitive has a real primitive.
Apply the projection to that same primitive in every chart. -/
lemma realPrimitive (η : realForms M k (q + 1)) :
    (∃ u, realDifferential M k q u = η) ↔
    (∃ v, differential M k q v = η.val) := by
  constructor
  · rintro ⟨u, same⟩
    exact ⟨u.val, congrArg Subtype.val same⟩
  rintro ⟨v, same⟩
  refine ⟨⟨project M k q v, project_idempotent v⟩, Subtype.ext ?_⟩
  change differential M k q (project M k q v) = η.val
  rw [← project_differential, same, mem_realForms.mp η.property]

lemma retract (M : Set (R n)) (k q : ℕ) :
    Function.LeftInverse (projectClasses M k q) (includeClasses M k q) := by
  intro x
  refine Submodule.Quotient.induction_on (realExact M k q) x ?_
  intro w
  have h : projectClosed M k q (includeClosed M k q w) = w :=
    Subtype.ext (Subtype.ext (mem_realForms.mp w.val.property))
  exact congrArg (Submodule.Quotient.mk (p := realExact M k q)) h

end Intrinsic

open Intrinsic in
/-- Supplied coefficient step for the comparison on p. 223.
The intrinsic real complex has a split injection into the complex-valued
cohomology in every degree. The retraction takes real parts. -/
theorem p223_l58_real {n k : ℕ} {M : Set (R n)} (embedded : EmbeddedWithBoundary M k) (q : ℕ) :
    (realDifferential M k q).comp (realPreceding M k q) = 0 ∧
    (Intrinsic.differential M k q).comp (preceding M k q) = 0 ∧
    Function.LeftInverse (projectClasses M k q) (includeClasses M k q) ∧
    Function.Injective (includeClasses M k q) :=
  ⟨realPreviousZero embedded q, previousZero embedded q, retract M k q,
    (retract M k q).injective⟩

abbrev RealDeRhamRetraction := @p223_l58_real

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC

import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.RealForms
import Mathlib.Analysis.Calculus.MeanValue

/-!
## Comparing real cohomology in degree zero, p. 223

The text names the de Rham theorem without proving it. In this
supplied proof for degree zero, a singular 0-simplex is a point
and a singular 1-simplex is an arbitrary continuous map of [0,1].
The boundary of a path is its terminal point minus its initial point.
Thus the singular coboundary below uses all paths, including those
crossing several charts. Both initial images are zero.

In a small convex part of a chart, vanishing differential implies
constancy by the mean value inequality. The overlap rule gives one
locally constant function on the manifold. Conversely, a singular
cocycle has equal values along the image of each parameter segment.
This gives a closed form, also in charts with boundary.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Filter Function Intrinsic
open scoped Topology ContDiff
namespace DegreeZero

variable {n k : ℕ} {M : Set (R n)}

abbrev Closed (M : Set (R n)) (k : ℕ) := LinearMap.ker (realDifferential M k 0)

def δ (M : Set (R n)) : (M → ℝ) →ₗ[ℝ] (C(unitInterval, M) → ℝ) where
  toFun f p := f (p 1) - f (p 0)
  map_add' f g := by funext p; simp; ring
  map_smul' a f := by funext p; simp [mul_sub]

abbrev Cocycle (M : Set (R n)) := LinearMap.ker (δ M)

abbrev singular (M : Set (R n)) :=
  (Cocycle M) ⧸ coboundaries (E := Fin 0 → ℝ) (F := M → ℝ)
    (G := C(unitInterval, M) → ℝ) 0 (δ M)

/-- A relative ball stays convex even at a boundary point. -/
lemma window (c : Patch M k) {x} (hx : x ∈ source c) :
    ∃ B ∈ 𝓝[source c] x, Convex ℝ B ∧ x ∈ B ∧ B ⊆ source c := by
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp c.openV x hx.1
  have modelConvex {m : ℕ} (model : Model m) : Convex ℝ model.region := by
    cases model with
    | full => exact convex_univ
    | upper m =>
      let h : R (m + 1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last m)
      exact convex_halfSpace_ge h.isLinear 0
    | terminal =>
      let h : R 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      exact convex_halfSpace_le h.isLinear 0
  refine ⟨Metric.ball x r ∩ c.model.region, ?_, (convex_ball x r).inter (modelConvex _),
    ⟨Metric.mem_ball_self hr, hx.2⟩, fun _ hy => ⟨sub hy.1, hy.2⟩⟩
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr))
    (mem_of_superset self_mem_nhdsWithin inter_subset_right)

def component (w : Closed M k) (c : Patch M k) (x : R k) : ℂ :=
  w.val.val.val c x Fin.elim0

lemma derivativeZero (w : Closed M k) (c : Patch M k) {x} (hx : x ∈ source c) :
    fderivWithin ℝ (component w c) (source c) x = 0 := by
  have eq : (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ (R k) (Fin 0)
      (component w c z)) = w.val.val.val c := by
    funext z
    ext v
    change w.val.val.val c z Fin.elim0 = w.val.val.val c z v
    rw [Subsingleton.elim (Fin.elim0 : Fin 0 → R k) v]
  have zero : values w.val.val c x = 0 :=
    congrArg (fun u : realForms M k 1 => u.val.val c x) (LinearMap.mem_ker.mp w.property)
  rw [onSource _ _ hx, ← eq, extDerivWithin_constOfIsEmpty _ (uniqueSource c x hx)] at zero
  exact (ContinuousAlternatingMap.ofSubsingleton ℝ (R k) ℂ (0 : Fin 1)).injective
    (zero.trans (by ext; rfl))

lemma chartConstant (w : Closed M k) (c : Patch M k) {x} (hx : x ∈ source c) :
    ∀ᶠ y in 𝓝[source c] x, component w c y = component w c x := by
  obtain ⟨B, near, conv, center, sub⟩ := window c hx
  have diff (z : R k) (hz : z ∈ B) :
      HasFDerivWithinAt (component w c) (0 : R k →L[ℝ] ℂ) B z := by
    let ev := ContinuousAlternatingMap.apply ℝ (R k) ℂ (Fin.elim0 : Fin 0 → R k)
    have smooth : ContDiffOn ℝ ∞ (component w c) (source c) :=
      ev.contDiff.comp_contDiffOn (smoothComponent w.val.val c)
    have has := ((smooth z (sub hz)).differentiableWithinAt (by simp)).hasFDerivWithinAt
    rw [derivativeZero w c (sub hz)] at has
    exact has.mono sub
  filter_upwards [near] with y hy
  have est := conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun _ => (0 : R k →L[ℝ] ℂ)) diff (C := 0) (by simp) center hy
  simpa [sub_eq_zero] using est

variable (embedded : EmbeddedWithBoundary M k)

/-- Evaluate using any chart over the point. The next lemma
shows that this value agrees with the one in every such chart. -/
def pointValue (h : EmbeddedWithBoundary M k) (w : Closed M k) (p : M) : ℝ :=
  let c := (h p p.property).choose
  (component w c (c.back p)).re

lemma pointInChart (w : Closed M k) (p : M) (c : Patch M k) (hp : p.val ∈ c.W) :
    pointValue embedded w p = (component w c (c.back p)).re := by
  let d := (embedded p p.property).choose
  have window : p.val ∈ d.W := (embedded p p.property).choose_spec
  have inverse := d.right ⟨p.property, window⟩
  have mem : d.back p ∈ Overlap d c :=
    ⟨d.onto ⟨p.property, window⟩, by rw [mem_preimage, inverse]; exact ⟨p.property, hp⟩⟩
  have same := w.val.val.property.2.2 d c _ mem
  rw [Transition, p218_l12, comp_apply, inverse] at same
  change (w.val.val.val d (d.back p) Fin.elim0).re = _
  rw [same]
  change (w.val.val.val c (c.back p) _).re = _
  unfold component
  congr 2
  exact Subsingleton.elim _ _

lemma pointConstant (w : Closed M k) : IsLocallyConstant (pointValue embedded w) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  obtain ⟨c, hp⟩ := embedded p p.property
  have near : ∀ᶠ q : M in 𝓝 p, q.val ∈ c.W :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (c.openW.mem_nhds hp)
  have tends : Tendsto (Subtype.val : M → R n) (𝓝 p) (𝓝[M ∩ c.W] p.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      near.mono (fun q hq => ⟨q.property, hq⟩)⟩
  have back := ((c.backCont _ ⟨p.property, hp⟩).tendsto_nhdsWithin c.onto).comp tends
  filter_upwards [near, back.eventually (chartConstant w c (c.onto ⟨p.property, hp⟩))] with q hq same
  rw [pointInChart embedded w q c hq, pointInChart embedded w p c hp]
  exact congrArg Complex.re same

/-- Evaluation on singular 0-simplices. -/
def evaluate (h : EmbeddedWithBoundary M k) : Closed M k →ₗ[ℝ] Cocycle M where
  toFun w := ⟨pointValue h w, by
    apply LinearMap.mem_ker.mpr
    funext p
    have along := (pointConstant h w).comp_continuous p.continuous
    exact sub_eq_zero.mpr (along.apply_eq_of_preconnectedSpace 1 0)⟩
  map_add' w u := by apply Subtype.ext; funext p; rfl
  map_smul' a w := by
    apply Subtype.ext
    funext p
    let c := (h p p.property).choose
    change (a • component w c (c.back p)).re = a • (component w c (c.back p)).re
    exact Complex.smul_re _ _

lemma evaluateOn (w : Closed M k) (c : Patch M k) {x} (hx : x ∈ source c) :
    (evaluate embedded w).val ⟨c.φ x, (c.into hx).1⟩ = (component w c x).re := by
  exact (pointInChart embedded w _ c (c.into hx).2).trans
    (congrArg (fun y => (component w c y).re) (c.left hx))

lemma injective : Function.Injective (evaluate embedded) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w zero
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext c x
  change w.val.val.val c x = 0
  by_cases hx : x ∈ source c
  · ext v
    rw [Subsingleton.elim v (Fin.elim0 : Fin 0 → R k)]
    have real := (real_iff w.val.val).mp w.val.property c x Fin.elim0
    have value := evaluateOn embedded w c hx
    rw [zero] at value
    exact Complex.ext value.symm real
  · exact w.val.val.property.2.1 c x hx

/-- Represent the pointwise values of a cocycle as a zero-form. -/
def inParameters (f : Cocycle M) (c : Patch M k) (x : R k) : Fiber k 0 := by
  classical
  exact if hx : x ∈ source c then
    ContinuousAlternatingMap.constOfIsEmpty ℝ (R k) (Fin 0) (f.val ⟨c.φ x, (c.into hx).1⟩ : ℂ)
    else 0

lemma formula (f : Cocycle M) (c : Patch M k) {x} (hx : x ∈ source c) (v : Fin 0 → R k) :
    inParameters f c x v = (f.val ⟨c.φ x, (c.into hx).1⟩ : ℂ) := by
  rw [inParameters, dif_pos hx]
  rfl

/-- The segment between two nearby parameter points gives a singular
one-simplex in M. A zero-cocycle takes the same value at its ends. -/
lemma inParametersConstant (f : Cocycle M) (c : Patch M k) {x} (hx : x ∈ source c) :
    ∀ᶠ y in 𝓝[source c] x, inParameters f c y = inParameters f c x := by
  obtain ⟨B, near, conv, center, sub⟩ := window c hx
  filter_upwards [near] with y hy
  have path := (conv.isPathConnected ⟨x, center⟩).joinedIn x center y hy
  let p : C(unitInterval, M) :=
    ⟨fun t => ⟨c.φ (path.somePath t), (c.into (sub (path.somePath_mem t))).1⟩,
      Continuous.subtype_mk (continuous_iff_continuousAt.mpr (fun t =>
        ((c.smooth _ (sub (path.somePath_mem t))).continuousAt.comp
          path.somePath.continuous.continuousAt))) _⟩
  have start : p 0 = ⟨c.φ x, (c.into hx).1⟩ := Subtype.ext (congrArg c.φ path.somePath.source)
  have finish : p 1 = ⟨c.φ y, (c.into (sub hy)).1⟩ := Subtype.ext (congrArg c.φ path.somePath.target)
  have equal : f.val (p 1) - f.val (p 0) = 0 :=
    congrFun (LinearMap.mem_ker.mp f.property) p
  rw [start, finish] at equal
  ext v
  rw [formula f c (sub hy), formula f c hx, sub_eq_zero.mp equal]

def lift (f : Cocycle M) (k : ℕ) : forms M k 0 := by
  refine ⟨inParameters f, ?_, ?_, ?_⟩
  · intro c x hx
    exact (contDiffWithinAt_const (c := inParameters f c x)).congr_of_eventuallyEq_of_mem
      (inParametersConstant f c hx) hx
  · intro c x hx
    exact dif_neg hx
  · intro c d x hx
    ext v
    rw [formula f c hx.1, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      formula f d (AtlasChange.intoOverlap c d hx).1]
    exact congrArg (fun p : M => (f.val p : ℂ)) (Subtype.ext (d.right hx.2).symm)

lemma isReal (f : Cocycle M) (k : ℕ) : lift f k ∈ realForms M k 0 := by
  apply (real_iff _).mpr
  intro c x v
  change (inParameters f c x v).im = 0
  by_cases hx : x ∈ source c
  · rw [formula f c hx, Complex.ofReal_im]
  · rw [inParameters, dif_neg hx]
    rfl

def liftClosed (f : Cocycle M) (k : ℕ) : Closed M k := by
  refine ⟨⟨lift f k, isReal f k⟩, LinearMap.mem_ker.mpr ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext c x
  change values (lift f k) c x = 0
  by_cases hx : x ∈ source c
  · rw [onSource _ c hx]
    have vanish : HasFDerivWithinAt (inParameters f c)
        (0 : R k →L[ℝ] Fiber k 0) (source c) x :=
      (hasFDerivWithinAt_const _ _ _).congr_of_eventuallyEq
        (inParametersConstant f c hx) rfl
    change extDerivWithin (inParameters f c) (source c) x = 0
    unfold extDerivWithin
    rw [vanish.fderivWithin (uniqueSource c x hx)]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (R k) ℂ (n := 0))
  · exact indicator_of_notMem hx _

lemma surjective : Function.Surjective (evaluate embedded) := by
  intro f
  refine ⟨liftClosed f k, ?_⟩
  apply Subtype.ext
  funext p
  obtain ⟨c, hp⟩ := embedded p p.property
  have member := c.onto ⟨p.property, hp⟩
  change pointValue embedded (liftClosed f k) p = _
  rw [pointInChart embedded _ p c hp]
  change (inParameters f c (c.back p) Fin.elim0).re = _
  rw [formula f c member, Complex.ofReal_re]
  exact congrArg f.val (Subtype.ext (c.right ⟨p.property, hp⟩))

/-- Pass from cocycles to both quotients by the zero initial images. -/
def comparison (h : EmbeddedWithBoundary M k) :
    realClasses M k 0 ≃ₗ[ℝ] singular M :=
  let dr := (realExact M k 0).quotEquivOfEqBot ((realInitial M k).trans (p223_l52 _))
  let sing := (coboundaries (E := Fin 0 → ℝ) (F := M → ℝ) (G := C(unitInterval, M) → ℝ)
    0 (δ M)).quotEquivOfEqBot (p223_l52 _)
  dr.trans ((LinearEquiv.ofBijective (evaluate h) ⟨injective h, surjective h⟩).trans sing.symm)

end DegreeZero

open DegreeZero in
/-- Page 223, degree zero. Sending a closed real zero-form to its
values on points gives a linear isomorphism of cohomology groups. -/
theorem p223_l58_zero {n k : ℕ} {M : Set (R n)} (embedded : EmbeddedWithBoundary M k) :
    ∃ e : realClasses M k 0 ≃ₗ[ℝ] singular M, ∀ w : Closed M k,
      e (Submodule.Quotient.mk w) = Submodule.Quotient.mk (evaluate embedded w) := by
  refine ⟨comparison embedded, ?_⟩
  intro w
  rfl

abbrev DeRhamComparisonDegreeZero := @p223_l58_zero

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC

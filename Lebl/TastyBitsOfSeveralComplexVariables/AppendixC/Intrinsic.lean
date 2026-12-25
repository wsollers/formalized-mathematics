import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.ChartChange
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Derivative
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
## The complex of forms on a submanifold, p. 223

Write k for the dimension of the submanifold and q for the degree.
In every parametrization, evaluate forms on real tangent vectors
with complex values. On overlaps transform all arguments by the
derivative of the coordinate change. Even at a face, the relative
derivative is unique and the interior is dense in the source.

Lebl's rule differentiates the coefficient and puts its new
coordinate differential on the left. We use the alternating sum of
first derivatives and verify the rule by expanding the first row of
a determinant. This lets us differentiate through a chart change.
As in Lebl's argument for d² = 0, mixed second derivatives commute,
and alternation cancels the symmetric terms.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Filter Function
open scoped Topology ContDiff
namespace Intrinsic
open AtlasChange ContinuousAlternatingMap

variable {n k q : ℕ} {M : Set (R n)} {c d : Patch M k}

abbrev Fiber (k q : ℕ) := R k [⋀^Fin q]→L[ℝ] ℂ
abbrev Family (M : Set (R n)) (k q : ℕ) := Patch M k → R k → Fiber k q

lemma uniqueSource (c : Patch M k) : UniqueDiffOn ℝ (source c) := by
  rw [source, inter_comm]
  exact fun x hx => (modelUnique c.model x hx.1).inter (c.openV.mem_nhds hx.2)

/-- Boundary points are limits of interior points in each model. -/
lemma denseModel (model : Model k) : model.region ⊆ closure (interior model.region) := by
  suffices ∃ h : Convex ℝ model.region, (interior model.region).Nonempty by
    obtain ⟨h, openPart⟩ := this
    rw [h.closure_interior_eq_closure_of_nonempty_interior openPart]
    exact subset_closure
  cases model with
  | full => exact ⟨convex_univ, by simp [Model.region]⟩
  | upper k =>
    let h : R (k + 1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last k)
    refine ⟨convex_halfSpace_ge h.isLinear 0, fun _ => 1, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact h.continuous.continuousAt.preimage_mem_nhds
      (Ici_mem_nhds (show 0 < h (fun _ => 1) from zero_lt_one))
  | terminal =>
    let h : R 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    refine ⟨convex_halfSpace_le h.isLinear 0, fun _ => -1, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact h.continuous.continuousAt.preimage_mem_nhds
      (Iic_mem_nhds (show h (fun _ => -1) < 0 from neg_neg_of_pos zero_lt_one))

lemma denseSource (c : Patch M k) : source c ⊆ closure (interior (source c)) := by
  rw [source, interior_inter, c.openV.interior_eq]
  exact fun _ hx => c.openV.inter_closure ⟨hx.1, denseModel _ hx.2⟩

lemma denseOverlap (c d : Patch M k) : Overlap c d ⊆ closure (interior (Overlap c d)) := by
  rw [overlapWindow, inter_comm, interior_inter, interior_interior]
  exact fun _ hx => isOpen_interior.inter_closure ⟨hx.1, denseSource c hx.2⟩

def transitionDerivative (c d : Patch M k) (x : R k) :=
  fderivWithin ℝ (Transition c d) (Overlap c d) x

/-- Families in all parametrizations, with chartwise smoothness and the
covariant change of coordinates. Values off each source are fixed to
zero so they do not enter the space of forms as extra degrees of freedom. -/
def forms (M : Set (R n)) (k q : ℕ) : Submodule ℝ (Family M k q) where
  carrier := {w | (∀ c, ContDiffOn ℝ ∞ (w c) (source c)) ∧
    (∀ c, ∀ x ∉ source c, w c x = 0) ∧
    ∀ c d, ∀ x ∈ Overlap c d, w c x =
      (w d (Transition c d x)).compContinuousLinearMap (transitionDerivative c d x)}
  zero_mem' := ⟨fun _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ _ => by ext; rfl⟩
  add_mem' := by
    rintro w u ⟨sw, zw, cw⟩ ⟨su, zu, cu⟩
    refine ⟨fun c => (sw c).add (su c), ?_, ?_⟩
    · intro c x hx
      simp [zw c x hx, zu c x hx]
    intro c d x hx
    simp only [Pi.add_apply, cw c d x hx, cu c d x hx]
    ext v
    rfl
  smul_mem' := by
    rintro a w ⟨sw, zw, cw⟩
    refine ⟨fun c => (sw c).const_smul a, ?_, ?_⟩
    · intro c x hx
      simp [zw c x hx]
    intro c d x hx
    simp only [Pi.smul_apply, cw c d x hx]
    ext v
    rfl

lemma smoothComponent (w : forms M k q) (c : Patch M k) :
    ContDiffOn ℝ ∞ (w.val c) (source c) := w.property.1 c

lemma symmOrder : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top 2)).le

/-- Differentiate the change of coordinates on the overlap.
The terms from differentiating the tangent vectors contain a
symmetric second derivative of the transition. Alternation kills
these terms, leaving the pullback of the differential. -/
lemma compatible (w : forms M k q) (c d : Patch M k) {x} (hx : x ∈ Overlap c d) :
    extDerivWithin (w.val c) (source c) x =
      (extDerivWithin (w.val d) (source d) (Transition c d x)).compContinuousLinearMap
        (transitionDerivative c d x) := by
  have unique := uniqueOverlap c d
  have target : MapsTo (Transition c d) (Overlap c d) (source d) :=
    fun _ hy => (intoOverlap c d hy).1
  have smooth := p218_l35 c d
  have base := (smooth x hx).differentiableWithinAt (by simp)
  have coefficient := (smoothComponent w d _ (target hx)).differentiableWithinAt (by simp)
  have vectors := ((smooth.fderivWithin unique
    (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)) x hx).differentiableWithinAt (by simp)
  have symmetric := (smooth x hx).isSymmSndFDerivWithinAt symmOrder unique (denseOverlap c d hx) hx
  have same : EqOn (w.val c) (fun y =>
      (w.val d (Transition c d y)).compContinuousLinearMap (transitionDerivative c d y)) (Overlap c d) :=
    fun _ hy => w.property.2.2 c d _ hy
  have window : fderivWithin ℝ (w.val c) (Overlap c d) x =
      fderivWithin ℝ (w.val c) (source c) x := by
    rw [overlapWindow] at hx ⊢
    exact fderivWithin_inter (isOpen_interior.mem_nhds hx.2)
  have product := fderivWithin_continuousAlternatingMapCompContinuousLinearMap
    (f := fun y => w.val d (Transition c d y)) (coefficient.comp x base target)
    vectors (unique x hx)
  unfold extDerivWithin
  rw [← window, fderivWithin_congr' same hx]
  unfold transitionDerivative
  rw [product, alternatizeUncurryFin_add,
    alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero _ _ symmetric, add_zero,
    fderivWithin_fun_comp x coefficient base target (unique x hx)]
  ext v
  simp +unfoldPartialApp [alternatizeUncurryFin_apply, Fin.removeNth, Function.comp_def]

/-- The same derivative rule as on an open chart, with derivatives
taken within the model side and zero representatives off the source. -/
def values (w : forms M k q) (c : Patch M k) :=
  (source c).indicator (extDerivWithin (w.val c) (source c))

lemma onSource (w : forms M k q) (c : Patch M k) {x} (hx : x ∈ source c) :
    values w c x = extDerivWithin (w.val c) (source c) x := indicator_of_mem hx _

lemma isForm (w : forms M k q) : values w ∈ forms M k (q + 1) := by
  refine ⟨?_, fun c x hx => indicator_of_notMem hx _, ?_⟩
  · intro c
    have regular := (smoothComponent w c).fderivWithin (uniqueSource c)
      (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    have exterior : ContDiffOn ℝ ∞ (extDerivWithin (w.val c) (source c)) (source c) := by
      let A := alternatizeUncurryFinCLM ℝ (R k) ℂ (n := q)
      change ContDiffOn ℝ ∞ (A ∘ fderivWithin ℝ (w.val c) (source c)) (source c)
      exact A.contDiff.comp_contDiffOn regular
    exact exterior.congr (fun _ hx => onSource w c hx)
  intro c d x hx
  rw [onSource w c hx.1, onSource w d (intoOverlap c d hx).1]
  exact compatible w c d hx

def differential (M : Set (R n)) (k q : ℕ) :
    forms M k q →ₗ[ℝ] forms M k (q + 1) where
  toFun w := ⟨values w, isForm w⟩
  map_add' w u := by
    apply Subtype.ext
    funext c x
    change values (w + u) c x = values w c x + values u c x
    by_cases hx : x ∈ source c
    · rw [onSource _ c hx, onSource _ c hx, onSource _ c hx]
      exact extDerivWithin_add (uniqueSource c x hx)
        ((smoothComponent w c x hx).differentiableWithinAt (by simp))
        ((smoothComponent u c x hx).differentiableWithinAt (by simp))
    simp [values, hx]
  map_smul' a w := by
    apply Subtype.ext
    funext c x
    change values (a • w) c x = a • values w c x
    by_cases hx : x ∈ source c
    · rw [onSource _ c hx, onSource _ c hx]
      exact extDerivWithin_smul a (w.val c) (uniqueSource c x hx)
    simp [values, hx]

/-- The second derivative is symmetric, including at a boundary point.
Alternating over its first two slots therefore gives zero. -/
lemma square (w : forms M k q) (c : Patch M k) {x} (hx : x ∈ source c) :
    extDerivWithin (values w c) (source c) x = 0 := by
  let u := fderivWithin ℝ (w.val c) (source c)
  let A := alternatizeUncurryFinCLM ℝ (R k) ℂ (n := q)
  have unique := uniqueSource c
  have smooth := smoothComponent w c
  have diff : DifferentiableWithinAt ℝ u (source c) x :=
    ((smooth.fderivWithin unique (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)) x hx).differentiableWithinAt
      (by simp)
  have same : EqOn (values w c) (A ∘ u) (source c) := fun _ hy => onSource w c hy
  have linear : HasFDerivAt A A (u x) := A.hasFDerivAt
  have derivative : fderivWithin ℝ (A ∘ u) (source c) x = A.comp (fderivWithin ℝ u (source c) x) :=
    (linear.comp_hasFDerivWithinAt (f := u) x diff.hasFDerivWithinAt).fderivWithin (unique x hx)
  have symmetric := (smooth x hx).isSymmSndFDerivWithinAt symmOrder unique (denseSource c hx) hx
  unfold extDerivWithin
  rw [fderivWithin_congr' same hx, derivative]
  exact alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric symmetric

lemma aboveDimension (h : k < q) (w : forms M k q) : w = 0 := by
  apply Subtype.ext
  funext c x
  ext v
  apply (w.val c x).toAlternatingMap.map_linearDependent
  intro independent
  have card := independent.fintype_card_le_finrank
  have : q ≤ k := by simpa [R] using card
  exact h.not_ge this

/-! ### Comparison with the coordinate formula -/

def evaluateBlade (I : Fin q → Fin k) (v : Fin q → R k) :=
  Evaluate (n := k) (k := q) ⟨blade I, blade_grade I⟩ (fun i j => (v i j : ℂ))

lemma expandBlade (i : Fin k) (I : Fin q → Fin k) (v : Fin (q + 1) → R k) :
    evaluateBlade (Matrix.vecCons i I) v =
      ∑ j : Fin (q + 1), (-1 : ℂ) ^ j.val * (v j i : ℂ) * evaluateBlade I (j.removeNth v) := by
  unfold evaluateBlade
  rw [p220_l51, Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [p220_l51]
  rfl

lemma coordinates (L : R k →L[ℝ] ℂ) (v : R k) :
    L v = ∑ i, L (Pi.single i 1) * (v i : ℂ) := by
  have decomposition : (∑ i, v i • (Pi.single i 1 : R k)) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = L (∑ i, v i • (Pi.single i 1 : R k)) := congrArg L decomposition.symm
    _ = _ := by simp [_root_.map_sum, Complex.real_smul, mul_comm]

/-- In a coordinate expansion this is Lebl's rule on p. 223.
Each differentiated coefficient is multiplied by the blade with
the new coordinate prepended, with its sign given by the first-row
expansion of the determinant from p. 220. -/
lemma coordinateRule {ι : Type} [Fintype ι] (w : forms M k q) (c : Patch M k)
    (f : ι → R k → ℂ) (I : ι → Fin q → Fin k)
    (regular : ∀ a, ContDiffOn ℝ ∞ (f a) (source c))
    (expansion : ∀ y ∈ source c, ∀ v, w.val c y v = ∑ a, f a y * evaluateBlade (I a) v)
    {x : R k} (hx : x ∈ source c) (v : Fin (q + 1) → R k) :
    values w c x v =
      ∑ a, ∑ i, fderivWithin ℝ (f a) (source c) x (Pi.single i 1) *
        evaluateBlade (Matrix.vecCons i (I a)) v := by
  have unique := uniqueSource c x hx
  have diff (a : ι) := (regular a x hx).differentiableWithinAt (by simp)
  have term (u : Fin q → R k) (z : R k) :
      fderivWithin ℝ (fun y => w.val c y u) (source c) x z =
        ∑ a, evaluateBlade (I a) u * fderivWithin ℝ (f a) (source c) x z := by
    have agree : EqOn (fun y => w.val c y u)
        (fun y => ∑ a, f a y * evaluateBlade (I a) u) (source c) := fun y hy => expansion y hy u
    rw [fderivWithin_congr' agree hx, fderivWithin_fun_sum
      (A := fun a y => f a y * evaluateBlade (I a) u) unique
      (fun a _ => (diff a).mul_const _), _root_.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [fderivWithin_mul_const unique (diff a)]
    rfl
  rw [onSource w c hx, extDerivWithin_apply
    ((smoothComponent w c x hx).differentiableWithinAt (by simp)) unique]
  simp_rw [term, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [expandBlade, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [coordinates _ (v j), Finset.mul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring

/-- The coefficient of an increasing coordinate blade is the value
on its ordered list of coordinate directions. -/
def coefficient (w : forms M k q) (c : Patch M k) (S : Index k q) (x : R k) :=
  w.val c x (fun i => Pi.single (ordered S i) 1)

/-- Expand the wedge of the arguments in the exterior-power basis.
Its coefficients are precisely the signed minors used in the book. -/
lemma expansion (w : forms M k q) (c : Patch M k) (x : R k) (v : Fin q → R k) :
    w.val c x v = ∑ S : Index k q, coefficient w c S x * evaluateBlade (ordered S) v := by
  let b := Pi.basisFun ℝ (Fin k)
  let vectors := exteriorPower.ιMulti ℝ q v
  let L := exteriorPower.alternatingMapLinearEquiv (w.val c x).toAlternatingMap
  have coord (S : Index k q) :
      (((b.exteriorPower q).repr vectors S : ℝ) : ℂ) = evaluateBlade (ordered S) v := by
    rw [exteriorPower.basis_repr_apply, evaluateBlade, p220_l51]
    unfold vectors
    rw [exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
    change Complex.ofRealHom _ = _
    rw [RingHom.map_det]
    congr 1
  have value (S : Index k q) : L (b.exteriorPower q S) = coefficient w c S x := by
    rw [exteriorPower.basis_apply]
    unfold L exteriorPower.ιMulti_family
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact congrArg (w.val c x) (funext fun i => Pi.basisFun_apply ℝ (Fin k) (ordered S i))
  calc
    _ = L vectors := (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _).symm
    _ = L (∑ S, (b.exteriorPower q).repr vectors S • b.exteriorPower q S) :=
      congrArg L ((b.exteriorPower q).sum_repr vectors).symm
    _ = _ := by
      rw [_root_.map_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [map_smul, Complex.real_smul, value, coord, mul_comm]

lemma coordinateDifferential (w : forms M k q) (c : Patch M k)
    {x : R k} (hx : x ∈ source c) (v : Fin (q + 1) → R k) :
    values w c x v =
      ∑ S : Index k q, ∑ i, fderivWithin ℝ (coefficient w c S) (source c) x (Pi.single i 1) *
        evaluateBlade (Matrix.vecCons i (ordered S)) v := by
  apply coordinateRule w c (coefficient w c) (fun S => ordered S) _
    (fun y _ => expansion w c y) hx v
  intro S
  let evaluate := ContinuousAlternatingMap.apply ℝ (R k) ℂ
    (fun i => Pi.single (ordered S i) 1)
  change ContDiffOn ℝ ∞ (evaluate ∘ w.val c) (source c)
  exact evaluate.contDiff.comp_contDiffOn (smoothComponent w c)

end Intrinsic

open Intrinsic in
/-- At each point a single chart determines the value of a form in
every other chart through that point. The exterior derivatives form
a complex, with zero terminal differential and zero initial image. -/
theorem p223_l43 {n k : ℕ} {M : Set (R n)} (embedded : EmbeddedWithBoundary M k) :
    (∀ q, ∀ x ∈ M, ∃ c : Patch M k, x ∈ c.W ∧
      ∀ d : Patch M k, x ∈ d.W → ∀ w : forms M k q, w.val d (d.back x) =
        (w.val c (c.back x)).compContinuousLinearMap (transitionDerivative d c (d.back x))) ∧
    (∀ q, (Intrinsic.differential M k (q + 1)).comp (Intrinsic.differential M k q) = 0) ∧
    Intrinsic.differential M k k = 0 ∧
    coboundaries (E := Fin 0 → ℝ) (F := forms M k 0) (G := forms M k 1)
      (0 : (Fin 0 → ℝ) →ₗ[ℝ] forms M k 0) (Intrinsic.differential M k 0) = ⊥ := by
  refine ⟨?_, ?_, ?_, p223_l52 _⟩
  · intro q x hx
    obtain ⟨c, hw⟩ := embedded x hx
    refine ⟨c, hw, ?_⟩
    intro d hd w
    have right := d.right ⟨hx, hd⟩
    have member : d.back x ∈ Overlap d c :=
      ⟨d.onto ⟨hx, hd⟩, by rw [mem_preimage, right]; exact ⟨hx, hw⟩⟩
    have h := w.property.2.2 d c _ member
    simpa only [Transition, p218_l12, comp_apply, right] using h
  · intro q
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    funext c x
    change values (Intrinsic.differential M k q w) c x = 0
    by_cases hx : x ∈ source c
    · rw [onSource _ c hx]
      exact square w c hx
    exact indicator_of_notMem hx _
  · exact LinearMap.ext fun w => aboveDimension (Nat.lt_succ_self k) _

abbrev IntrinsicDeRhamComplex := @p223_l43

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC

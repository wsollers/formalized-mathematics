import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.ReflectionMoments
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
## Extending through a face, p. 219

Lebl gives the equivalence without proof. This is a supplied proof of
the half-space step. For a height functional and a transverse axis of
height one, reflect only the component parallel to the axis. The
weight and scale of each reflection come from `ReflectionMoments`.

A cutoff reduces the local question to a function bounded with all
its derivatives on the closed positive side. Sum the reflections on
the closed negative side. For derivative order k the absolute k-th
moment supplies the uniform bound. At the common face all reflected
points coincide. The signed moments then give equality with the
original derivative, so the two smooth functions join smoothly.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Filter
open scoped Topology ContDiff
namespace Reflection
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set V}

/-! ### Uniform derivative bounds on a convex set -/

section Series
variable [CompleteSpace E]

/-- Differentiate a uniformly summable series up to a closed convex face.
First work in the interior, then pass to the derivative on its closure. -/
lemma differentiate {ι : Type} {g : ι → V → E} {a b : ι → ℝ}
    (closed : IsClosed s) (conv : Convex ℝ s) (inside : (interior s).Nonempty)
    (diff : ∀ i, DifferentiableOn ℝ (g i) s)
    (regular : ∀ i, ContinuousOn (fderivWithin ℝ (g i) s) s)
    (sa : Summable a) (sb : Summable b)
    (bound : ∀ i, ∀ x ∈ s, ‖g i x‖ ≤ a i)
    (derivative : ∀ i, ∀ x ∈ s, ‖fderivWithin ℝ (g i) s x‖ ≤ b i)
    {x : V} (hx : x ∈ s) :
    HasFDerivWithinAt (fun y => ∑' i, g i y) (∑' i, fderivWithin ℝ (g i) s x) s x := by
  let G (y : V) := ∑' i, g i y
  let D (y : V) := ∑' i, fderivWithin ℝ (g i) s y
  have hG : ContinuousOn G s := continuousOn_tsum (fun i => (diff i).continuousOn) sa bound
  have hD : ContinuousOn D s := continuousOn_tsum regular sb derivative
  have dense : closure (interior s) = s :=
    (conv.closure_interior_eq_closure_of_nonempty_interior inside).trans closed.closure_eq
  have deriv (y : V) (hy : y ∈ interior s) : HasFDerivAt G (D y) y := by
    refine hasFDerivAt_tsum_of_isPreconnected (f := g)
      (f' := fun i => fderivWithin ℝ (g i) s) sb isOpen_interior
      conv.interior.isPreconnected ?_ (fun i z hz => derivative i z (interior_subset hz))
      hy (Summable.of_norm_bounded sa (fun i => bound i y (interior_subset hy))) hy
    exact fun i z hz =>
      (diff i z (interior_subset hz)).hasFDerivWithinAt.hasFDerivAt (mem_interior_iff_mem_nhds.mp hz)
  change HasFDerivWithinAt G (D x) s x
  rw [← dense]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (deriv y hy).differentiableAt.differentiableWithinAt) conv.interior isOpen_interior
  · rw [dense]
    exact fun y hy => (hG y hy).mono interior_subset
  · refine ((hD x hx).mono interior_subset).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (deriv y hy).fderiv.symm

/-- The estimates on successive derivatives give smoothness on the
closed side and an explicit sum formula for each derivative. -/
lemma smoothSeries {ι : Type} {g : ι → V → E} {a : ℕ → ι → ℝ}
    (closed : IsClosed s) (conv : Convex ℝ s) (inside : (interior s).Nonempty)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (g i) s)
    (summable : ∀ k, Summable (a k))
    (bound : ∀ k i, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ k (g i) s x‖ ≤ a k i) :
    ContDiffOn ℝ ∞ (fun y => ∑' i, g i y) s ∧
    ∀ k, ∀ x ∈ s, HasSum (fun i => iteratedFDerivWithin ℝ k (g i) s x)
      (iteratedFDerivWithin ℝ k (fun y => ∑' i, g i y) s x) := by
  let G (y : V) := ∑' i, g i y
  let d (k : ℕ) i := iteratedFDerivWithin ℝ k (g i) s
  let D (k : ℕ) (y : V) := ∑' i, d k i y
  have unique := uniqueDiffOn_convex conv inside
  have finite (k : ℕ) : (k : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)
  have regular (k : ℕ) (i : ι) : ContinuousOn (d k i) s :=
    (smooth i).continuousOn_iteratedFDerivWithin (finite k).le unique
  have order (k : ℕ) (x : V) (hx : x ∈ s) :
      HasFDerivWithinAt (D k) (∑' i, fderivWithin ℝ (d k i) s x) s x := by
    apply differentiate closed conv inside _ _ (summable k) (summable (k + 1)) (bound k) _ hx
    · exact fun i => (smooth i).differentiableOn_iteratedFDerivWithin (finite k) unique
    · intro i
      rw [fderivWithin_iteratedFDerivWithin]
      let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => V) E
      exact curry.continuous.comp_continuousOn (regular (k + 1) i)
    · intro i y hy
      rw [norm_fderivWithin_iteratedFDerivWithin]
      exact bound _ i y hy
  have formula (k : ℕ) : EqOn (iteratedFDerivWithin ℝ k G s) (D k) s := by
    induction k with
    | zero =>
      intro x _
      exact (continuousMultilinearCurryFin0 ℝ V E).symm.toContinuousLinearEquiv.map_tsum
        (f := fun i => g i x)
    | succ k ih =>
      intro x hx
      rw [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply,
        fderivWithin_congr' ih hx, (order k x hx).fderivWithin (unique x hx)]
      let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => V) E
      exact curry.symm.toContinuousLinearEquiv.map_tsum
        (f := fun i => fderivWithin ℝ (d k i) s x)
  have diff (k : ℕ) : DifferentiableOn ℝ (D k) s :=
    fun x hx => (order k x hx).differentiableWithinAt
  constructor
  · exact contDiffOn_of_continuousOn_differentiableOn (n := ⊤)
      (fun k _ => (diff k).continuousOn.congr (formula k))
      (fun k _ => (diff k).congr (formula k))
  · intro k x hx
    change HasSum (fun i => d k i x) (iteratedFDerivWithin ℝ k G s x)
    rw [formula k hx]
    exact (Summable.of_norm_bounded (summable k) (fun i => bound k i x hx)).hasSum

end Series

/-! ### The two half-spaces and the transverse reflection -/

variable (height : V →L[ℝ] ℝ) (axis : V)

def positive := {x | 0 ≤ height x}
def negative := {x | height x ≤ 0}

lemma uniquePositive (unit : height axis = 1) : UniqueDiffOn ℝ (positive height) := by
  apply uniqueDiffOn_convex (convex_halfSpace_ge height.isLinear 0)
  refine ⟨axis, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact height.continuous.continuousAt.preimage_mem_nhds
    (Ici_mem_nhds (show 0 < height axis by rw [unit]; norm_num))

lemma insideNegative (unit : height axis = 1) : (interior (negative height)).Nonempty := by
  refine ⟨-axis, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact height.continuous.continuousAt.preimage_mem_nhds
    (Iic_mem_nhds (show height (-axis) < 0 by rw [map_neg, unit]; norm_num))

lemma uniqueNegative (unit : height axis = 1) : UniqueDiffOn ℝ (negative height) :=
  uniqueDiffOn_convex (convex_halfSpace_le height.isLinear 0) (insideNegative height axis unit)

/-- Projection along the height-zero hyperplane. No orthogonality is needed. -/
def normal := height.smulRight axis
def tangent := ContinuousLinearMap.id ℝ V - normal height axis
/-- Multiply the transverse component by a negative scale and fix the face. -/
def reflect (i : Index) := scale i • normal height axis + tangent height axis

lemma reflect_apply (i : Index) (x : V) :
    reflect height axis i x = scale i • (height x • axis) + (x - height x • axis) := rfl

lemma fixesFace (i : Index) {x : V} (hx : height x = 0) : reflect height axis i x = x := by
  simp [reflect_apply, hx]

lemma preimageSide (unit : height axis = 1) (i : Index) :
    reflect height axis i ⁻¹' positive height = negative height := by
  ext x
  change 0 ≤ height (reflect height axis i x) ↔ height x ≤ 0
  have neg : scale i < 0 := by linarith [scale_le i]
  simp only [reflect_apply, map_add, map_smul, map_sub, unit, smul_eq_mul, mul_one, sub_self,
    add_zero]
  constructor
  · intro h
    by_contra! pos
    exact (mul_neg_of_neg_of_pos neg pos).not_ge h
  · exact mul_nonneg_of_nonpos_of_nonpos neg.le

def size := ‖normal height axis‖ + ‖tangent height axis‖

lemma normReflect (i : Index) : ‖reflect height axis i‖ ≤ |scale i| * size height axis := by
  unfold reflect size
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_smul, Real.norm_eq_abs, mul_add]
  exact add_le_add le_rfl (le_mul_of_one_le_left (norm_nonneg _)
    (le_trans (by linarith [scale_le i]) (neg_le_abs _)))

/-! ### Smoothness and matching derivatives of the reflected sum -/

def term (f : V → E) (i : Index) := weight i • (f ∘ reflect height axis i)

variable {f : V → E}

lemma smoothPullback (unit : height axis = 1) (smooth : ContDiffOn ℝ ∞ f (positive height))
    (i : Index) : ContDiffOn ℝ ∞ (f ∘ reflect height axis i) (negative height) := by
  apply smooth.comp (reflect height axis i).contDiff.contDiffOn
  exact (preimageSide height axis unit i).symm.subset

lemma derivativeTerm (unit : height axis = 1) (smooth : ContDiffOn ℝ ∞ f (positive height))
    (k : ℕ) (i : Index) {x : V} (hx : x ∈ negative height) :
    iteratedFDerivWithin ℝ k (term height axis f i) (negative height) x =
      weight i • (iteratedFDerivWithin ℝ k f (positive height)
        (reflect height axis i x)).compContinuousLinearMap (fun _ => reflect height axis i) := by
  have order : (k : ℕ∞ω) ≤ ∞ := (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)).le
  have unique := uniqueNegative height axis unit
  unfold term
  rw [iteratedFDerivWithin_const_smul_apply
    (((smoothPullback height axis unit smooth i) x hx).of_le order) unique hx]
  rw [← preimageSide height axis unit i] at unique hx ⊢
  rw [(reflect height axis i).iteratedFDerivWithin_comp_right smooth
    (uniquePositive height axis unit) unique hx order]

/-- The absolute k-th moment controls the whole k-th derivative series. -/
lemma boundTerm (unit : height axis = 1) (smooth : ContDiffOn ℝ ∞ f (positive height))
    (k : ℕ) (M : ℝ)
    (bound : ∀ x ∈ positive height, ‖iteratedFDerivWithin ℝ k f (positive height) x‖ ≤ M)
    (i : Index) (x : V) (hx : x ∈ negative height) :
    ‖iteratedFDerivWithin ℝ k (term height axis f i) (negative height) x‖ ≤
      |weight i * scale i ^ k| * (M * size height axis ^ k) := by
  have point : reflect height axis i x ∈ positive height :=
    (preimageSide height axis unit i).symm.subset hx
  rw [derivativeTerm height axis unit smooth k i hx, norm_smul, Real.norm_eq_abs]
  refine le_trans (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (abs_nonneg _)) ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (bound _ point) (pow_le_pow_left₀ (norm_nonneg _) (normReflect height axis i) k)
      (by positivity) ((norm_nonneg _).trans (bound _ point))) (abs_nonneg _)) ?_
  rw [abs_mul, abs_pow, mul_pow]
  exact le_of_eq (by ring)

def series (u : V → E) (x : V) := ∑' i, term height axis u i x

/-- On the face evaluate the summed derivative on an arbitrary tuple of directions.
Each direction splits into its normal and tangential components. -/
lemma matchedSeries [CompleteSpace E] (unit : height axis = 1)
    (smooth : ContDiffOn ℝ ∞ f (positive height))
    (bounded : ∀ k, ∃ M, ∀ x ∈ positive height,
      ‖iteratedFDerivWithin ℝ k f (positive height) x‖ ≤ M) :
    ContDiffOn ℝ ∞ (series height axis f) (negative height) ∧
    ∀ k, ∀ x, height x = 0 →
      iteratedFDerivWithin ℝ k (series height axis f) (negative height) x =
        iteratedFDerivWithin ℝ k f (positive height) x := by
  choose M bound using bounded
  obtain ⟨regular, formula⟩ := smoothSeries
    (s := negative height) (g := term height axis f)
    (isClosed_le height.continuous continuous_const)
    (convex_halfSpace_le height.isLinear 0) (insideNegative height axis unit)
    (fun i => (smoothPullback height axis unit smooth i).const_smul (weight i))
    (fun k => (absolute k).mul_right (M k * size height axis ^ k))
    (fun k => boundTerm height axis unit smooth k (M k) (bound k))
  refine ⟨regular, ?_⟩
  intro k x hx
  have hneg : x ∈ negative height := hx.le
  ext v
  let D := iteratedFDerivWithin ℝ k f (positive height) x
  let n (j : Fin k) := height (v j) • axis
  let t := v - n
  have split : n + t = v := add_sub_cancel _ _
  have applied := (formula k x hneg).mapL
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => V) E v)
  have mixed := p219_l03_moments D n t
  rw [split] at mixed
  refine HasSum.unique applied ?_
  convert mixed using 1
  funext i
  rw [derivativeTerm height axis unit smooth k i hneg, fixesFace height axis i hx]
  rfl

/-! ### Gluing along a common face -/

/-- If derivatives agree on a common closed face, the derivative of
the joined function exists there and is that same linear map. -/
lemma differentiableJoin {g : V → E} {a b : Set V}
    (ac : IsClosed a) (bc : IsClosed b) (cover : a ∪ b = univ)
    (da : DifferentiableOn ℝ g a) (db : DifferentiableOn ℝ g b)
    (matchFace : EqOn (fderivWithin ℝ g a) (fderivWithin ℝ g b) (a ∩ b)) :
    Differentiable ℝ g := by
  intro x
  by_cases ha : x ∈ a
  · by_cases hb : x ∈ b
    · have left := (da x ha).hasFDerivWithinAt
      rw [matchFace (show x ∈ a ∩ b from ⟨ha, hb⟩)] at left
      have both := left.union (db x hb).hasFDerivWithinAt
      rw [cover, hasFDerivWithinAt_univ] at both
      exact both.differentiableAt
    · apply (da x ha).differentiableAt
      filter_upwards [bc.isOpen_compl.mem_nhds hb] with y hy
      exact (show y ∈ a ∪ b by rw [cover]; trivial).resolve_right hy
  · have hb := (show x ∈ a ∪ b by rw [cover]; trivial).resolve_left ha
    apply (db x hb).differentiableAt
    filter_upwards [ac.isOpen_compl.mem_nhds ha] with y hy
    exact (show y ∈ a ∪ b by rw [cover]; trivial).resolve_left hy

/-- At a fixed order use the derivatives already identified on both
sides. Their relative derivatives agree because the next order agrees. -/
lemma smoothJoin {g : V → E} {a b : Set V}
    (ac : IsClosed a) (bc : IsClosed b) (cover : a ∪ b = univ)
    (ua : UniqueDiffOn ℝ a) (ub : UniqueDiffOn ℝ b)
    (sa : ContDiffOn ℝ ∞ g a) (sb : ContDiffOn ℝ ∞ g b)
    (matchFace : ∀ k,
      EqOn (iteratedFDerivWithin ℝ k g a) (iteratedFDerivWithin ℝ k g b) (a ∩ b)) :
    ContDiff ℝ ∞ g := by
  have step (k : ℕ) (s : Set V) (us : UniqueDiffOn ℝ s)
      (diff : Differentiable ℝ (iteratedFDeriv ℝ k g))
      (eq : EqOn (iteratedFDeriv ℝ k g) (iteratedFDerivWithin ℝ k g s) s) :
      EqOn (iteratedFDeriv ℝ (k + 1) g) (iteratedFDerivWithin ℝ (k + 1) g s) s := by
    intro x hx
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDerivWithin_succ_eq_comp_left,
      Function.comp_apply, Function.comp_apply, ← (diff x).fderivWithin (us x hx),
      fderivWithin_congr' eq hx]
  apply contDiff_of_differentiable_iteratedFDeriv (n := ⊤)
  intro k finite
  clear finite
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have restrict (s : Set V) (us : UniqueDiffOn ℝ s) :
        EqOn (iteratedFDeriv ℝ k g) (iteratedFDerivWithin ℝ k g s) s := by
      induction k with
      | zero => exact fun _ _ => rfl
      | succ k old => exact step k s us (ih k (by omega)) (old (fun m hm => ih m (by omega)))
    have top : (k : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)
    apply differentiableJoin ac bc cover
      ((sa.differentiableOn_iteratedFDerivWithin top ua).congr (restrict a ua))
      ((sb.differentiableOn_iteratedFDerivWithin top ub).congr (restrict b ub))
    intro x hx
    rw [fderivWithin_congr' (restrict a ua) hx.1, fderivWithin_congr' (restrict b ub) hx.2,
      fderivWithin_iteratedFDerivWithin, fderivWithin_iteratedFDerivWithin,
      Function.comp_apply, Function.comp_apply, matchFace (k + 1) hx]

/-- A supplied step for p. 219. Extend a smooth function from a closed
half-space when each derivative, including order zero, has a uniform
bound of its own. Neither compactness nor a bound common to all orders
is required. -/
lemma boundedExtension {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (height : V →L[ℝ] ℝ) (axis : V) (unit : height axis = 1)
    {f : V → E} (smooth : ContDiffOn ℝ ∞ f (positive height))
    (bounded : ∀ k, ∃ M, ∀ x ∈ positive height,
      ‖iteratedFDerivWithin ℝ k f (positive height) x‖ ≤ M) :
    ∃ g : V → E, ContDiff ℝ ∞ g ∧ EqOn g f (positive height) := by
  obtain ⟨regular, matchFace⟩ := matchedSeries height axis unit smooth bounded
  let g (x : V) := if 0 ≤ height x then f x else series height axis f x
  have left : EqOn g f (positive height) := fun _ hx => if_pos hx
  have right : EqOn g (series height axis f) (negative height) := by
    intro x hx
    by_cases h : 0 ≤ height x
    · rw [left h]
      exact (congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) E =>
        D Fin.elim0) (matchFace 0 x (le_antisymm hx h))).symm
    exact if_neg h
  refine ⟨g, ?_, left⟩
  have cover : positive height ∪ negative height = univ :=
    eq_univ_of_forall fun x => le_total 0 (height x)
  apply smoothJoin (a := positive height) (b := negative height)
    (isClosed_le continuous_const height.continuous)
    (isClosed_le height.continuous continuous_const) cover
    (uniquePositive height axis unit) (uniqueNegative height axis unit)
    (smooth.congr left) (regular.congr right)
  intro k x hx
  rw [left.iteratedFDerivWithin k hx.1, right.iteratedFDerivWithin k hx.2,
    matchFace k x (le_antisymm hx.2 hx.1)]
end Reflection

/-! ### Local extension without bounds on the given function -/

open Reflection

/-- Supplied half-space extension for the chart argument on p. 219.
On any relatively open window the extension agrees with the original
map near the point, in every derivative order simultaneously. -/
theorem p219_l03_reflections {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (height : V →L[ℝ] ℝ) (axis : V) (unit : height axis = 1)
    {f : V → E} {U : Set V} (opened : IsOpen U)
    (smooth : ContDiffOn ℝ ∞ f (U ∩ positive height))
    {x : V} (hx : x ∈ U ∩ positive height) :
    ∃ g : V → E, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝[U ∩ positive height] x] f := by
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds hx.1)
  let cutoff : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let u : V → E := (cutoff : V → ℝ) • f
  have zero (y : V) (hy : y ∉ Metric.closedBall x r) :
      u =ᶠ[𝓝[positive height] y] 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy)] with z hz
    have large : r ≤ dist z x := le_of_not_ge (mt Metric.mem_closedBall.mpr hz)
    change cutoff z • f z = 0
    rw [cutoff.zero_of_le_dist large, zero_smul]
  have regular : ContDiffOn ℝ ∞ u (positive height) := by
    intro y hy
    by_cases small : y ∈ Metric.closedBall x r
    · have localSmooth := (smooth y ⟨sub small, hy⟩).mono_of_mem_nhdsWithin
        (inter_mem (mem_nhdsWithin_of_mem_nhds (opened.mem_nhds (sub small)))
          (self_mem_nhdsWithin (s := positive height)))
      exact cutoff.contDiffWithinAt.smul localSmooth
    · exact (contDiffWithinAt_const (c := (0 : E))).congr_of_eventuallyEq_of_mem (zero y small) hy
  have bounded (k : ℕ) : ∃ M, ∀ y ∈ positive height,
      ‖iteratedFDerivWithin ℝ k u (positive height) y‖ ≤ M := by
    have order : (k : ℕ∞ω) ≤ ∞ := (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)).le
    have continuous := regular.continuousOn_iteratedFDerivWithin order (uniquePositive height axis unit)
    have compact : IsCompact (Metric.closedBall x r ∩ positive height) :=
      (isCompact_closedBall x r).inter_right (isClosed_le continuous_const height.continuous)
    obtain ⟨M, bound⟩ := compact.exists_bound_of_continuousOn (continuous.mono inter_subset_right)
    refine ⟨max M 0, ?_⟩
    intro y hy
    by_cases small : y ∈ Metric.closedBall x r
    · exact (bound y ⟨small, hy⟩).trans (le_max_left _ _)
    · have vanish := zero y small
      rw [vanish.iteratedFDerivWithin_eq (vanish.eq_of_nhdsWithin hy) k, iteratedFDerivWithin_zero,
        Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  obtain ⟨g, global, equal⟩ := boundedExtension height axis unit regular bounded
  refine ⟨g, global, ?_⟩
  filter_upwards [self_mem_nhdsWithin, cutoff.eventuallyEq_one.filter_mono nhdsWithin_le_nhds]
    with y hy one
  rw [equal hy.2]
  change cutoff y • f y = f y
  rw [show cutoff y = 1 from one, one_smul]

abbrev ExtendByReflectedSeries := @p219_l03_reflections

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC

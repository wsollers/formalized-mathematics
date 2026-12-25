import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.StokesPartition

/-!
## Restriction of a differential form, pp. 218 and 224

To interpret the left side of Theorem C.6 one needs the pullback
along the inclusion of the boundary. This supplied argument works
for any inclusion between embedded manifolds. A change of coordinates
takes a parameter of the smaller manifold to one of the larger.
Differentiate the two parametrizations of the same point. Full rank
of the larger chart determines the image of each tangent vector.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function MeasureTheory Filter Intrinsic FaceStokes AtlasChange
open scoped ContDiff Topology
variable {n k m q : ℕ} {M N : Set (R n)}

namespace Restriction

lemma expand (u : Fiber k q) (v : Fin q → R k) :
    u v = ∑ s : Fin q → Fin k, (∏ i, v i (s i)) • u (axes k ∘ s) := by
  let g (i : Fin q) (j : Fin k) := v i j • axes k j
  have basis : (fun i => ∑ j, g i j) = v := by
    funext i j
    simp [g, axes, Finset.sum_apply, Pi.single_apply]
  let f := u.toAlternatingMap.toMultilinearMap
  change f v = _
  rw [← congrArg f basis, f.map_sum g]
  apply Finset.sum_congr rfl
  intro s _
  exact f.map_smul_univ (fun i => v i (s i)) (axes k ∘ s)

def coefficients (k q : ℕ) : Fiber k q →L[ℝ] ((Fin q → Fin k) → ℂ) :=
  ContinuousLinearMap.pi fun s => ContinuousAlternatingMap.apply ℝ (R k) ℂ (axes k ∘ s)

lemma coefficientsInjective : Injective (coefficients k q) := by
  intro u w h
  have same (s : Fin q → Fin k) : u (axes k ∘ s) = w (axes k ∘ s) := congrFun h s
  ext v
  rw [expand u v, expand w v]
  simp_rw [same]

/-- Smooth dependence of the pullback on both the form and the
linear map. Test on coordinate vectors, then expand by multilinearity. -/
lemma smoothPull {S : Set (R k)} {u : R k → Fiber m q} {L : R k → R k →L[ℝ] R m}
    (hu : ContDiffOn ℝ ∞ u S) (hL : ContDiffOn ℝ ∞ L S) :
    ContDiffOn ℝ ∞ (fun x => (u x).compContinuousLinearMap (L x)) S := by
  let p (x : R k) := (u x).compContinuousLinearMap (L x)
  obtain ⟨g,hg⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (coefficientsInjective (k := k) (q := q))
  have smooth : ContDiffOn ℝ ∞ (coefficients k q ∘ p) S := by
    apply contDiffOn_pi.mpr
    intro t
    change ContDiffOn ℝ ∞ (fun x => u x (L x ∘ (axes k ∘ t))) S
    conv => arg 3; ext x; rw [expand]
    apply ContDiffOn.sum
    intro s _
    have scalar : ContDiffOn ℝ ∞ (fun x => ∏ i, L x (axes k (t i)) (s i)) S := by
      apply contDiffOn_prod
      intro i _
      exact contDiffOn_pi.mp (hL.clm_apply (contDiffOn_const (c := axes k (t i)))) (s i)
    exact scalar.smul ((ContinuousAlternatingMap.apply ℝ (R m) ℂ
      (axes m ∘ s)).contDiff.comp_contDiffOn hu)
  exact (g.contDiff.comp_contDiffOn smooth).congr fun x _ => (hg (p x)).symm

variable (c : Patch N k) (d : Patch M m)

def window := source c ∩ interior (c.φ ⁻¹' d.W)

lemma inWindow {x : R k} (hx : x ∈ source c) (w : c.φ x ∈ d.W) : x ∈ window c d :=
  ⟨hx, mem_interior_iff_mem_nhds.mpr
    ((c.smooth x hx).continuousAt.preimage_mem_nhds (d.openW.mem_nhds w))⟩

lemma uniqueWindow : UniqueDiffOn ℝ (window c d) :=
  fun x hx => (uniqueSource c x hx.1).inter (isOpen_interior.mem_nhds hx.2)

def lift := d.back ∘ c.φ
def tangent := fderivWithin ℝ (lift c d) (window c d)

variable (sub : N ⊆ M)
include sub

lemma inTarget {x} (hx : x ∈ window c d) : c.φ x ∈ M ∩ d.W :=
  ⟨sub (c.into hx.1).1, show x ∈ c.φ ⁻¹' d.W from interior_subset hx.2⟩

lemma liftSmooth : ContDiffOn ℝ ∞ (lift c d) (window c d) := by
  intro x hx
  have target := inTarget c d sub hx
  obtain ⟨g,sg,eg⟩ := inverse_extension d (d.onto target)
  rw [d.right target] at sg eg
  apply (sg.comp x (c.smooth x hx.1)).contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hx
  have t : Tendsto c.φ (𝓝[window c d] x) (𝓝[M ∩ d.W] (c.φ x)) :=
    ((c.smooth x hx.1).continuousAt.continuousWithinAt).tendsto_nhdsWithin
      (fun _ hy => inTarget c d sub hy)
  exact eg.symm.comp_tendsto t

/-- Both parametrizations give the same tangent vector in the ambient space. -/
lemma push {x} (hx : x ∈ window c d) (v : R k) :
    fderiv ℝ d.φ (lift c d x) (tangent c d x v) = fderiv ℝ c.φ x v := by
  have left := ((c.smooth x hx.1).differentiableAt (by simp)).hasFDerivAt
  have right := ((d.smooth _ (d.onto (inTarget c d sub hx))).differentiableAt
    (by simp)).hasFDerivAt
  have change := ((liftSmooth c d sub x hx).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have same : EqOn c.φ (d.φ ∘ lift c d) (window c d) :=
    fun _ hy => (d.right (inTarget c d sub hy)).symm
  have e := (uniqueWindow c d x hx).eq left.hasFDerivWithinAt
    ((right.comp_hasFDerivWithinAt x change).congr same (same hx))
  exact congrArg (fun L : R k →L[ℝ] R n => L v) e.symm

def pull (u : forms M m q) (x : R k) : Fiber k q :=
  (u.val d (lift c d x)).compContinuousLinearMap (tangent c d x)

lemma smooth (u : forms M m q) : ContDiffOn ℝ ∞ (pull c d u) (window c d) :=
  smoothPull ((smoothComponent u d).comp (liftSmooth c d sub)
    (fun _ hx => d.onto (inTarget c d sub hx)))
    ((liftSmooth c d sub).fderivWithin (uniqueWindow c d) (by simp))

/-- Pulling back with a different chart on the larger manifold gives
the same value. Full rank identifies the transformed vectors. -/
lemma sameTargetChart (e : Patch M m) (u : forms M m q) {x}
    (hx : x ∈ window c d) (hy : x ∈ window c e) : pull c d u x = pull c e u x := by
  have eq : d.φ (lift c d x) = c.φ x := d.right (inTarget c d sub hx)
  have hd : lift c d x ∈ Overlap d e :=
    ⟨d.onto (inTarget c d sub hx), by rw [mem_preimage,eq]; exact inTarget c e sub hy⟩
  have base : Transition d e (lift c d x) = lift c e x :=
    congrArg e.back eq
  have linear (v : R k) :
      transitionDerivative d e (lift c d x) (tangent c d x v) = tangent c e x v := by
    apply e.rank _ (show lift c e x ∈ source e from e.onto (inTarget c e sub hy))
    have chain := chartDerivative d e hd
    rw [base] at chain
    rw [push c e sub hy, ← push c d sub hx, chain]
    rfl
  unfold pull
  rw [u.property.2.2 d e _ hd, base]
  ext v
  apply congrArg (u.val e (lift c e x))
  exact funext fun i => linear (v i)

/-- A change of chart on the smaller manifold acts on each argument
by its derivative, as required for a form. -/
lemma sameSourceChart (b : Patch N k) (u : forms M m q) {x}
    (hx : x ∈ window c d) (hy : x ∈ Overlap c b) :
    pull c d u x = (pull b d u (Transition c b x)).compContinuousLinearMap
      (transitionDerivative c b x) := by
  have eq : b.φ (Transition c b x) = c.φ x := b.right hy.2
  have hb := inWindow b d (intoOverlap c b hy).1
    (by rw [eq]; exact (inTarget c d sub hx).2)
  have base : lift b d (Transition c b x) = lift c d x := congrArg d.back eq
  have linear (v : R k) :
      tangent c d x v = tangent b d (Transition c b x) (transitionDerivative c b x v) := by
    apply d.rank _ (show lift c d x ∈ source d from d.onto (inTarget c d sub hx))
    rw [push c d sub hx, ← base, push b d sub hb, chartDerivative c b hy]
    rfl
  unfold pull
  rw [base]
  ext v
  apply congrArg (u.val d (lift c d x))
  exact funext fun i => linear (v i)

variable (cover : EmbeddedWithBoundary M m)

open Classical in
def localForm (sub : N ⊆ M) (u : forms M m q) (c : Patch N k) (x : R k) : Fiber k q :=
  if hx : x ∈ source c then pull c (cover _ (sub (c.into hx).1)).choose u x else 0

lemma localEq (u : forms M m q) {x} (hx : x ∈ window c d) :
    localForm cover sub u c x = pull c d u x := by
  rw [localForm, dif_pos hx.1]
  exact sameTargetChart c _ sub d u
    (inWindow c _ hx.1 (cover _ (sub (c.into hx.1).1)).choose_spec) hx

lemma isForm (u : forms M m q) : localForm cover sub u ∈ forms N k q := by
  refine ⟨?_, ?_, ?_⟩
  · intro b x hx
    obtain ⟨e,he⟩ := cover _ (sub (b.into hx).1)
    have hw := inWindow b e hx he
    apply (contDiffWithinAt_inter (isOpen_interior.mem_nhds hw.2)).mp
    exact ((smooth b e sub u).congr (fun _ hz => localEq b e sub cover u hz)) x hw
  · intro b x hx
    exact dif_neg hx
  intro b r x hx
  obtain ⟨e,he⟩ := cover _ (sub (b.into hx.1).1)
  have hw := inWindow b e hx.1 he
  have ht := inWindow r e (intoOverlap b r hx).1
    (by rw [show r.φ (Transition b r x) = b.φ x from r.right hx.2]; exact he)
  rw [localEq b e sub cover u hw, localEq r e sub cover u ht]
  exact sameSourceChart b e sub r u hw hx

/-- Pullback along an inclusion between embedded manifolds. -/
def restrict (sub : N ⊆ M) (cover : EmbeddedWithBoundary M m) (k q : ℕ) :
    forms M m q →ₗ[ℝ] forms N k q where
  toFun u := ⟨localForm cover sub u, isForm sub cover u⟩
  map_add' u v := by
    apply Subtype.ext
    funext b x
    change localForm cover sub (u + v) b x = localForm cover sub u b x + localForm cover sub v b x
    by_cases hx : x ∈ source b
    · simp only [localForm, dif_pos hx, pull]
      ext
      rfl
    simp [localForm, hx]
  map_smul' a u := by
    apply Subtype.ext
    funext b x
    change localForm cover sub (a • u) b x = a • localForm cover sub u b x
    by_cases hx : x ∈ source b
    · simp only [localForm, dif_pos hx, pull]
      ext
      rfl
    simp only [localForm, dif_neg hx]
    ext
    simp

lemma supported {K : Set (R n)} {u : forms M m q} (h : supportedIn u K) :
    supportedIn (restrict sub cover k q u) (N ∩ K) := by
  intro b x hx outside
  obtain ⟨e,he⟩ := cover _ (sub (b.into hx).1)
  have hw := inWindow b e hx he
  have target := inTarget b e sub hw
  have zero := h e _ (e.onto target) (by
    rw [e.right target]
    exact fun hk => outside ⟨(b.into hx).1,hk⟩)
  change localForm cover sub u b x = 0
  rw [localEq b e sub cover u hw, pull, lift, comp_apply, zero]
  ext
  rfl

end Restriction

/-- The boundary inclusion pulls a form back by restricting its
arguments to tangent vectors. In a restricted boundary chart this
amounts to inserting a zero final coordinate in each argument. -/
def Intrinsic.boundaryTrace (cover : EmbeddedWithBoundary M (k + 1)) (q : ℕ) :
    forms M (k + 1) q →ₗ[ℝ] forms (Boundary M (k + 1)) k q :=
  Restriction.restrict (fun _ hp => hp.1) cover k q

open Restriction in
theorem p224_l03_restriction (cover : EmbeddedWithBoundary M (k + 1))
    (u : forms M (k + 1) q) (d : Patch M (k + 1)) {x} (hx : x ∈ source d)
    (edge : source d ∉ 𝓝 x) {y} (hy : y ∈ faceDomain d) :
    (boundaryTrace cover q u).val (p218_l04 d hx edge) y =
      (u.val d (plane k y)).compContinuousLinearMap (plane k) := by
  let b := p218_l04 d hx edge
  have sub : Boundary M (k + 1) ⊆ M := fun _ hp => hp.1
  have sourceY : y ∈ source b := (restrictedSource d hx edge) ▸ hy
  have hw := inWindow b d sourceY (b.into sourceY).2
  have point : lift b d y = plane k y := d.left hy.1
  have linear : tangent b d y = plane k := by
    apply ContinuousLinearMap.ext
    intro v
    apply d.rank _ hy.1
    have eq := push b d sub hw v
    rw [point] at eq
    rw [eq]
    change fderiv ℝ (d.φ ∘ plane k) y v = _
    rw [(((d.smooth _ hy.1).differentiableAt (by simp)).hasFDerivAt.comp y
      (plane k).hasFDerivAt).fderiv]
    rfl
  change localForm cover sub u b y = _
  rw [localEq b d sub cover u hw, pull, point, linear]

abbrev IntrinsicBoundaryRestriction := @p224_l03_restriction

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC

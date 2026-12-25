import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Charts
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Tangent

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function Filter Chapter02
open scoped Topology ContDiff

namespace ClosedDomain

variable {n : ℕ} {U : Set (R n)} {p : R n}

/-- A transverse vector with last coordinate one. -/
private theorem transverse {L : R (n+1) →L[ℝ] ℝ} (nonzero : L ≠ 0) :
    ∃ u : R (n+1), u (Fin.last n) = 1 ∧ L u ≠ 0 := by
  let e : R (n+1) := fun _ => 1
  by_cases zero : L e = 0
  · obtain ⟨v,hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra! all
      exact nonzero (ContinuousLinearMap.ext all)
    refine ⟨v + (1 - v (Fin.last n)) • e,?_,?_⟩
    · simp [e]
    · simpa [zero] using hv
  exact ⟨e,rfl,zero⟩

/-- Straighten the signed defining function to minus the last coordinate.
Project onto the horizontal hyperplane along a transverse vector. -/
private theorem flatten {r : R (n+1) → ℝ} {p : R (n+1)}
    (smooth : ContDiffAt ℝ ∞ r p) (regular : fderiv ℝ r p ≠ 0) :
    ∃ T : OpenPartialHomeomorph (R (n+1)) (R (n+1)), p ∈ T.source ∧
      (∀ x, T x (Fin.last n) = -r x) ∧
      (∀ x, ContDiffAt ℝ ∞ r x → ContDiffAt ℝ ∞ T x) ∧
      (∃ D : R (n+1) ≃L[ℝ] R (n+1), HasFDerivAt T (D : _ →L[ℝ] _) p) := by
  obtain ⟨u,last,across⟩ := transverse regular
  let height : R (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last n)
  let F (x : R (n+1)) := x - (r x + height x) • u
  have derivative := (hasFDerivAt_id p (𝕜 := ℝ)).sub
    ((((smooth.differentiableAt (by simp)).hasFDerivAt).add (height.hasFDerivAt)).smul_const u)
  have inj : Injective (fderiv ℝ F p) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    rw [show fderiv ℝ F p = _ from derivative.fderiv] at hx
    change x - (fderiv ℝ r p x + height x) • u = 0 at hx
    have along := sub_eq_zero.mp hx
    have eq := congrArg (fun z => z (Fin.last n)) along
    simp only [Pi.smul_apply,smul_eq_mul,last,mul_one] at eq
    have vanish : fderiv ℝ r p x = 0 := by
      change height x = _ at eq
      linarith
    have eq' := congrArg (fderiv ℝ r p) along
    rw [map_smul,smul_eq_mul,vanish] at eq'
    rw [along,vanish,(mul_eq_zero.mp eq'.symm).resolve_right across,zero_smul]
  let D := (LinearEquiv.ofBijective (fderiv ℝ F p).toLinearMap
    ⟨inj,(LinearMap.injective_iff_surjective (f := (fderiv ℝ F p).toLinearMap)).mp inj⟩
    ).toContinuousLinearEquiv
  have differentiable (x) (h : ContDiffAt ℝ ∞ r x) : ContDiffAt ℝ ∞ F x :=
    contDiffAt_id.sub ((h.add height.contDiff.contDiffAt).smul contDiffAt_const)
  have df : HasFDerivAt F (D : _ →L[ℝ] _) p :=
    ((differentiable p smooth).differentiableAt (by simp)).hasFDerivAt
  have strict := (differentiable p smooth).hasStrictFDerivAt' df (by simp)
  refine ⟨strict.toOpenPartialHomeomorph F, strict.mem_toOpenPartialHomeomorph_source,
    fun x => ?_,differentiable,D,df⟩
  change x (Fin.last n) - (r x + x (Fin.last n)) * u (Fin.last n) = -r x
  rw [last,mul_one]
  ring

/-- On a sufficiently small window the inverse of the flattened map
parametrizes the closure by the closed upper half-space. -/
private theorem boundaryPatch {U : Set (R (n+1))} {p : R (n+1)}
    {r : R (n+1) → ℝ} (signed : oriented ∞ U p r) :
    p ∈ Boundary (closure U) (n+1) := by
  obtain ⟨smooth,regular,zero,_⟩ := local_data signed.1
  obtain ⟨T,inside,height,diff,D,derivativeAtPoint⟩ := flatten smooth regular
  have invertible : ∀ᶠ x in 𝓝 p, fderiv ℝ T x ∈
      Set.range ((↑) : (R (n+1) ≃L[ℝ] R (n+1)) → R (n+1) →L[ℝ] R (n+1)) :=
    ((diff p smooth).continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearEquiv.isOpen.eventually_mem ⟨D,derivativeAtPoint.fderiv.symm⟩)
  obtain ⟨⟨front,V,near,op,smoothV,_⟩,sides⟩ := signed
  have good : ∀ᶠ x in 𝓝 p, x ∈ T.source ∧ (x ∈ closure U ↔ T x ∈ Upper n) ∧
      ContDiffAt ℝ ∞ T x ∧ ∃ E : R (n+1) ≃L[ℝ] R (n+1), HasFDerivAt T (E : _ →L[ℝ] _) x := by
    filter_upwards [T.open_source.mem_nhds inside,near,sides,invertible] with x hx hv side ⟨E,he⟩
    have sm := diff x (smoothV.contDiffAt (op.mem_nhds hv))
    refine ⟨hx,?_,sm,E,?_⟩
    · change x ∈ closure U ↔ 0 ≤ T x (Fin.last n)
      rw [height,neg_nonneg,← not_lt,← side.2,not_not]
    · rw [he]
      exact (sm.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨W,window,openW,point⟩ := mem_nhds_iff.mp good
  let c : Patch (closure U) (n+1) := {
    model := .upper n
    V := T.target ∩ T.symm ⁻¹' W
    W := W
    openV := T.isOpen_inter_preimage_symm openW
    openW := openW
    φ := T.symm
    back := T
    into := by
      rintro y ⟨⟨hy,hw⟩,half⟩
      exact ⟨(window hw).2.1.mpr (by rwa [T.right_inv hy]),hw⟩
    onto := by
      rintro x ⟨hx,hw⟩
      have source := (window hw).1
      exact ⟨⟨T.map_source source,show T.symm (T x) ∈ W by rwa [T.left_inv source]⟩,
        (window hw).2.1.mp hx⟩
    left := fun _ hy => T.right_inv hy.1.1
    right := fun _ hx => T.left_inv (window hx.2).1
    smooth := by
      intro y hy
      obtain ⟨sm,E,derivative⟩ := (window hy.1.2).2.2
      exact T.contDiffAt_symm hy.1.1 derivative sm
    rank := by
      intro y hy
      obtain ⟨_,E,derivative⟩ := (window hy.1.2).2.2
      rw [(T.hasFDerivAt_symm hy.1.1 derivative).fderiv]
      exact E.symm.injective
    backCont := T.continuousOn.mono fun _ hx => (window hx.2).1
  }
  refine ⟨front.1,c,point,fun neighborhood => ?_⟩
  have half : Upper n ∈ 𝓝 (T p) := mem_of_superset neighborhood inter_subset_right
  exact (p217_l38 (mem_of_mem_nhds half)).mp half
    (show T p (Fin.last n) = 0 by rw [height,zero,neg_zero])

theorem frontier_boundary (smooth : SmoothBoundary U) (front : p ∈ frontier U) :
    p ∈ Boundary (closure U) n := by
  obtain ⟨r,h⟩ := smooth.2 p front
  cases n with
  | zero =>
    exfalso
    apply (local_data h.1).2.1
    apply ContinuousLinearMap.ext
    intro x
    rw [Subsingleton.elim x 0,map_zero,map_zero]
  | succ n => exact boundaryPatch h

/-- Lebl's inclusion parametrization on interior points. -/
def inclusion (U : Set (R n)) (openU : IsOpen U) : Patch (closure U) n where
  model := .full n
  V := U
  W := U
  openV := openU
  openW := openU
  φ := id
  back := id
  into := fun _ h => ⟨subset_closure h.1,h.1⟩
  onto := fun _ h => ⟨h.2,mem_univ _⟩
  left := fun _ _ => rfl
  right := fun _ _ => rfl
  smooth := fun _ _ => contDiffAt_id
  rank := by intro x _; simp [fderiv_id, Function.injective_id]
  backCont := continuousOn_id

end ClosedDomain

/-- Correction to p. 217, lines 47–49. An open smooth domain has
empty intrinsic boundary by p217_l47. Its closure is the manifold
with boundary for which the intrinsic boundary is the frontier. -/
theorem p217_l49_corrected {n : ℕ} {U : Set (R n)} (smooth : SmoothBoundary U) :
    EmbeddedWithBoundary (closure U) n ∧ Boundary (closure U) n = frontier U := by
  let patch := ClosedDomain.inclusion U smooth.1
  constructor
  · intro p hp
    by_cases inside : p ∈ U
    · exact ⟨patch,inside⟩
    have front : p ∈ frontier U := by rw [smooth.1.frontier_eq]; exact ⟨hp,inside⟩
    obtain ⟨_,c,point,_⟩ := ClosedDomain.frontier_boundary smooth front
    exact ⟨c,point⟩
  apply Subset.antisymm _ (fun _ => ClosedDomain.frontier_boundary smooth)
  intro p hp
  rw [smooth.1.frontier_eq]
  refine ⟨hp.1,fun inside => ?_⟩
  have atPoint : p ∈ source patch := ⟨inside,mem_univ _⟩
  exact (boundary_in_chart patch atPoint).mp hp (inter_mem (smooth.1.mem_nhds inside) univ_mem)

abbrev SmoothDomainClosure := @p217_l49_corrected

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC

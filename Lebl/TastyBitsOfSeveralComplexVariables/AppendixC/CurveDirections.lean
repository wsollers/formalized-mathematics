import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.ChartChange

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function Filter
open scoped Topology ContDiff

namespace Curve

variable {n : ℕ} {M : Set (R n)} (c d : Patch M 1) {p : R n}

/-- The velocity for unit increase of the parameter and its unit direction. -/
def velocity (p : R n) := fderiv ℝ c.φ (c.back p) (1 : R 1)
def direction (p : R n) := ‖velocity c p‖⁻¹ • velocity c p

lemma moving (hp : p ∈ M ∩ c.W) : velocity c p ≠ 0 := by
  intro h
  exact one_ne_zero (c.rank _ (c.onto hp) (h.trans (map_zero _).symm))

lemma unit (hp : p ∈ M ∩ c.W) : ‖direction c p‖ = 1 := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (moving c hp))]

lemma directionContinuous : ContinuousOn (direction c) (M ∩ c.W) := by
  have deriv : ContinuousOn (fderiv ℝ c.φ) (source c) :=
    fun x hx => ((c.smooth _ hx).continuousAt_fderiv (by simp)).continuousWithinAt
  have continuous : ContinuousOn (velocity c) (M ∩ c.W) :=
    (deriv.comp c.backCont c.onto).clm_apply continuousOn_const
  exact (continuous.norm.inv₀ (fun _ h => norm_ne_zero_iff.mpr (moving c h))).smul continuous

lemma opposite (hp : p ∈ M ∩ c.W) : direction c p ≠ -direction c p := by
  intro equality
  have zero : direction c p = 0 := by
    ext i
    have e := congrFun equality i
    simp only [Pi.neg_apply] at e
    change direction c p i = 0
    linarith
  have := unit c hp
  rw [zero,norm_zero] at this
  exact zero_ne_one this

lemma scalarLine (A : R 1 →L[ℝ] R 1) :
    A (1 : R 1) = LinearMap.det A.toLinearMap • (1 : R 1) := by
  rw [← LinearMap.det_toMatrix',Matrix.det_fin_one,LinearMap.toMatrix'_apply]
  have axis : (Pi.single 0 1 : R 1) = 1 := by
    ext i
    simp [Subsingleton.elim i 0]
  rw [axis]
  ext i
  simp [Subsingleton.elim i 0]

/-- In dimension one, the determinant itself is the factor relating
the two velocities. This uses the derivative on the overlap, including
a one-sided endpoint. -/
lemma velocityChange {x} (hx : x ∈ Overlap c d) :
    velocity c (c.φ x) =
      LinearMap.det (fderivWithin ℝ (Transition c d) (Overlap c d) x).toLinearMap •
      velocity d (c.φ x) := by
  unfold velocity
  rw [c.left hx.1,AtlasChange.chartDerivative c d hx,ContinuousLinearMap.comp_apply,
    scalarLine,map_smul]
  rfl

lemma sameDirection {x} (hx : x ∈ Overlap c d) :
    (0 < LinearMap.det (fderivWithin ℝ (Transition c d) (Overlap c d) x).toLinearMap ↔
      direction c (c.φ x) = direction d (c.φ x)) ∧
    (direction c (c.φ x) = direction d (c.φ x) ∨
      direction c (c.φ x) = -direction d (c.φ x)) := by
  let a := LinearMap.det (fderivWithin ℝ (Transition c d) (Overlap c d) x).toLinearMap
  have relation : velocity c (c.φ x) = a • velocity d (c.φ x) := velocityChange c d hx
  have ne : a ≠ 0 := by
    intro zero
    exact moving c (c.into hx.1) (relation.trans (by rw [zero,zero_smul]))
  rcases lt_or_gt_of_ne ne with neg|pos
  · have reversed : direction c (c.φ x) = -direction d (c.φ x) := by
      unfold direction
      rw [relation,norm_smul,Real.norm_eq_abs,abs_of_neg neg,smul_smul,← neg_smul]
      congr 1
      rw [mul_inv_rev,inv_neg,mul_assoc,neg_mul,inv_mul_cancel₀ ne,mul_neg_one]
    exact ⟨iff_of_false (not_lt.mpr neg.le)
      (fun eq => opposite d hx.2 (eq.symm.trans reversed)),Or.inr reversed⟩
  have agrees : direction c (c.φ x) = direction d (c.φ x) := by
    unfold direction
    rw [relation,norm_smul,Real.norm_eq_abs,abs_of_pos pos,smul_smul,
      mul_inv_rev,mul_assoc,inv_mul_cancel₀ ne,mul_one]
  exact ⟨iff_of_true pos agrees,Or.inl agrees⟩

lemma compare (hc : p ∈ M ∩ c.W) (hd : p ∈ M ∩ d.W) :
    direction c p = direction d p ∨ direction c p = -direction d p := by
  have hx : c.back p ∈ Overlap c d := ⟨c.onto hc,by rw [mem_preimage,c.right hc]; exact hd⟩
  simpa only [c.right hc] using (sameDirection c d hx).2

lemma compatible (agree : positive c d) (hc : p ∈ M ∩ c.W) (hd : p ∈ M ∩ d.W) :
    direction c p = direction d p := by
  have hx : c.back p ∈ Overlap c d := ⟨c.onto hc,by rw [mem_preimage,c.right hc]; exact hd⟩
  simpa only [c.right hc] using (sameDirection c d hx).1.mp (agree _ hx)

/-- Reflection interchanges the two endpoint models of p. 218. -/
def oppositeModel : Model 1 → Model 1
  | .full _ => .full 1
  | .upper _ => .terminal
  | .terminal => .upper 0

lemma reflected (m : Model 1) (x : R 1) :
    x ∈ (oppositeModel m).region ↔ -x ∈ m.region := by
  cases m with
  | full => exact iff_of_true (mem_univ _) (mem_univ _)
  | upper => exact (neg_nonneg (a := x 0)).symm
  | terminal => exact (neg_nonpos (a := x 0)).symm

def reverse : Patch M 1 := by
  let A := (ContinuousLinearEquiv.neg ℝ (M := R 1)).toContinuousLinearMap
  have enters {x} (hx : x ∈ (A ⁻¹' c.V) ∩ (oppositeModel c.model).region) :
      A x ∈ source c := ⟨hx.1,(reflected _ x).mp hx.2⟩
  have undo (x) : A (A x) = x := neg_neg x
  refine {
    model := oppositeModel c.model
    V := A ⁻¹' c.V
    W := c.W
    openV := c.openV.preimage A.continuous
    openW := c.openW
    φ := c.φ ∘ A
    back := A ∘ c.back
    into := fun _ h => c.into (enters h)
    onto := ?_
    left := ?_
    right := ?_
    smooth := fun x h => (c.smooth _ (enters h)).comp x A.contDiff.contDiffAt
    rank := ?_
    backCont := A.continuous.comp_continuousOn c.backCont
  }
  · intro p hp
    refine ⟨?_,(reflected _ _).mpr ?_⟩
    · change A (A (c.back p)) ∈ c.V
      rw [undo]
      exact (c.onto hp).1
    change A (A (c.back p)) ∈ c.model.region
    rw [undo]
    exact (c.onto hp).2
  · intro x hx
    simp only [comp_apply,c.left (enters hx),undo]
  · intro x hx
    simp only [comp_apply,undo,c.right hx]
  intro x hx
  rw [((c.smooth _ (enters hx)).differentiableAt (by simp)).hasFDerivAt.comp x
    A.hasFDerivAt |>.fderiv]
  exact (c.rank _ (enters hx)).comp (show Involutive A from undo).injective

lemma reverseDirection (hp : p ∈ M ∩ c.W) : direction (reverse c) p = -direction c p := by
  let A := (ContinuousLinearEquiv.neg ℝ (M := R 1)).toContinuousLinearMap
  have undo (x) : A (A x) = x := neg_neg x
  have deriv := (c.smooth _ (c.onto hp)).differentiableAt (by simp)
  have velocityNeg : velocity (reverse c) p = -velocity c p := by
    change fderiv ℝ (c.φ ∘ A) (A (c.back p)) 1 = _
    rw [fderiv_comp _ (by rw [undo]; exact deriv) A.differentiableAt,
      ContinuousLinearMap.fderiv,undo,ContinuousLinearMap.comp_apply]
    exact map_neg _ _
  rw [direction,velocityNeg,norm_neg,smul_neg]
  rfl

/-- Restrict the ambient window. Taking the interior of its preimage
keeps the parameter window open even for a chart that is only
assumed smooth at points of its source. -/
def smaller (W : Set (R n)) (opened : IsOpen W) : Patch M 1 where
  model := c.model
  V := c.V ∩ interior (c.φ ⁻¹' W)
  W := c.W ∩ W
  openV := c.openV.inter isOpen_interior
  openW := c.openW.inter opened
  φ := c.φ
  back := c.back
  into := fun x h => ⟨(c.into ⟨h.1.1,h.2⟩).1,(c.into ⟨h.1.1,h.2⟩).2,
    show x ∈ c.φ ⁻¹' W from interior_subset h.1.2⟩
  onto := by
    intro p hp
    have point : p ∈ M ∩ c.W := ⟨hp.1,hp.2.1⟩
    have sourcePoint := c.onto point
    refine ⟨⟨sourcePoint.1,mem_interior_iff_mem_nhds.mpr ?_⟩,sourcePoint.2⟩
    exact (c.smooth _ sourcePoint).continuousAt.preimage_mem_nhds
      (opened.mem_nhds (by rw [c.right point]; exact hp.2.2))
  left := fun _ h => c.left ⟨h.1.1,h.2⟩
  right := fun _ h => c.right ⟨h.1,h.2.1⟩
  smooth := fun _ h => c.smooth _ ⟨h.1.1,h.2⟩
  rank := fun _ h => c.rank _ ⟨h.1.1,h.2⟩
  backCont := c.backCont.mono fun _ h => ⟨h.1,h.2.1⟩

/-- A field selects at each point one of the two unit tangent directions.
The test is independent of the patch by the velocity formula. -/
def follows (M : Set (R n)) (v : R n → R n) : Prop :=
  ∀ c : Patch M 1, ∀ p ∈ M ∩ c.W, v p = direction c p ∨ v p = -direction c p

lemma readAtlas (a : Orientation M 1) :
    ∃ v, ContinuousOn v M ∧ follows M v := by
  classical
  choose chart member covers using a.covers
  let v (p : R n) := if h : p ∈ M then direction (chart p h) p else 0
  have agrees (d : Patch M 1) (hd : d ∈ a.atlas) :
      EqOn v (direction d) (M ∩ d.W) := by
    intro p hp
    rw [show v p = direction (chart p hp.1) p from dif_pos hp.1]
    exact compatible _ _ (a.compatible _ (member p hp.1) _ hd) ⟨hp.1,covers p hp.1⟩ hp
  refine ⟨v,?_,?_⟩
  · intro p hp
    apply (continuousWithinAt_inter ((chart p hp).openW.mem_nhds (covers p hp))).mp
    exact ((directionContinuous _).congr (agrees _ (member p hp))) p ⟨hp,covers p hp⟩
  intro c p hp
  rw [agrees _ (member p hp.1) ⟨hp.1,covers p hp.1⟩]
  exact compare _ _ ⟨hp.1,covers p hp.1⟩ hp

/-- If the choice agrees at one point, continuity separates it
from the opposite direction throughout a relative neighborhood. -/
lemma selectPatch {v : R n → R n} (cont : ContinuousOn v M) (tangent : follows M v)
    (hp : p ∈ M ∩ c.W) (agree : v p = direction c p) :
    ∃ d : Patch M 1, EqOn v (direction d) (M ∩ d.W) ∧ p ∈ d.W := by
  have nonzero : v p + direction c p ≠ 0 :=
    fun zero => opposite c hp (agree.symm.trans (eq_neg_of_add_eq_zero_left zero))
  have near : ∀ᶠ x in 𝓝[M ∩ c.W] p, v x + direction c x ≠ 0 :=
    (((cont p hp.1).mono inter_subset_left).add (directionContinuous c p hp)).eventually
      (eventually_ne_nhds nonzero)
  obtain ⟨W,opened,here,good⟩ := mem_nhdsWithin.mp near
  refine ⟨smaller c W opened,?_,hp.2,here⟩
  intro x hx
  have point : x ∈ M ∩ c.W := ⟨hx.1,hx.2.1⟩
  rcases tangent c x point with same|opposed
  · exact same
  exfalso
  exact good ⟨hx.2.2,point⟩ (by rw [opposed,neg_add_cancel])

def fromDirection (curve : EmbeddedWithBoundary M 1)
    {v : R n → R n} (cont : ContinuousOn v M) (tangent : follows M v) : Orientation M 1 where
  pos := by decide
  atlas := {c | EqOn v (direction c) (M ∩ c.W)}
  covers := by
    intro p hp
    obtain ⟨c,inside⟩ := curve p hp
    have point : p ∈ M ∩ c.W := ⟨hp,inside⟩
    rcases tangent c p point with same|opposed
    · exact selectPatch c cont tangent point same
    exact selectPatch (reverse c) cont tangent point
      (opposed.trans (reverseDirection c point).symm)
  compatible := by
    intro c hc d hd x hx
    apply (sameDirection c d hx).1.mpr
    exact (hc (c.into hx.1)).symm.trans (hd hx.2)

end Curve

/-- Supplied reduction for p. 218. Curve orientability is equivalent
to a continuous choice of a unit tangent direction. The atlas
constructed from such a choice permits both kinds of endpoint chart. -/
theorem p218_l38_direction {n : ℕ} {M : Set (R n)} (curve : EmbeddedWithBoundary M 1) :
    Orientable M 1 ↔ ∃ v, ContinuousOn v M ∧ Curve.follows M v := by
  constructor
  · rintro ⟨a⟩
    exact Curve.readAtlas a
  rintro ⟨v,cont,tangent⟩
  exact ⟨Curve.fromDirection curve cont tangent⟩

abbrev CurveOrientationCriterion := @p218_l38_direction

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC

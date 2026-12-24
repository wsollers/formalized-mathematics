import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Interior
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Jordan separation for the paths of Appendix B

Lebl uses piecewise regular parametrizations. Localizing a smooth
line integral near one regular point shows that the winding number
cannot vanish everywhere. The index computation on p. 205 applies
to each bounded component independently of separation, so it can be
used to prove uniqueness.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Chapter00 Chapter00.JordanGreen Set Filter Metric Complex MeasureTheory
open scoped Topology Real

namespace Separation
variable (P : RegularPath) {a b : ℂ}

-- A compact trace fits in a disc. Beyond it there is just one
-- component, since every point can be joined to the surrounding circle.
lemma outsideConnected {R : ℝ} (positive : 0 < R) :
    IsConnected (ball (0:ℂ) R)ᶜ := by
  let retract (z : ℂ) := (max R ‖z‖ / ‖z‖) • z
  have rank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank,Complex.finrank_real_complex]; norm_num
  have continuous : ContinuousOn retract {0}ᶜ := by
    have numerator : Continuous (fun z : ℂ => max R ‖z‖) := by fun_prop
    exact (numerator.continuousOn.div continuous_norm.continuousOn
      (fun _ hz => norm_ne_zero_iff.mpr hz)).smul continuousOn_id
  have onto : retract '' {0}ᶜ = (ball (0:ℂ) R)ᶜ := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      have nz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      rw [mem_compl_iff,mem_ball_zero_iff,not_lt]
      unfold retract
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ nz.ne']
      exact le_max_left _ _
    intro hw
    have far := not_lt.mp (mt mem_ball_zero_iff.mpr hw)
    have nz := positive.trans_le far
    exact ⟨w,norm_pos_iff.mp nz,by unfold retract; rw [max_eq_right far,div_self nz.ne',one_smul]⟩
  rw [← onto]
  exact (isConnected_compl_singleton_of_one_lt_rank rank (0:ℂ)).image _ continuous

lemma exterior (closed : ClosedPath P) :
    ∃ z, InUnboundedComponent P z ∧ ∀ w, InUnboundedComponent P w →
      connectedComponentIn (Trace P)ᶜ w = connectedComponentIn (Trace P)ᶜ z := by
  obtain ⟨R,positive,enclosed⟩ := (loop P closed).compact.isBounded.exists_pos_norm_lt
  have outside : (ball (0:ℂ) R)ᶜ ⊆ (Trace P)ᶜ := fun w hw member =>
    hw (mem_ball_zero_iff.mpr (enclosed w member))
  have connected := outsideConnected positive
  obtain ⟨z,hz⟩ := connected.nonempty
  have entire := connected.isPreconnected.subset_connectedComponentIn hz outside
  refine ⟨z,⟨outside hz,?_⟩,?_⟩
  · intro bounded
    have all := (isBounded_ball (x := (0:ℂ)) (r := R)).union (bounded.subset entire)
    rw [union_compl_self] at all
    obtain ⟨S,hS,bound⟩ := all.exists_pos_norm_lt
    have impossible := bound (S:ℂ) (mem_univ _)
    simp [abs_of_pos hS] at impossible
  intro w hw
  obtain ⟨v,member,far⟩ := Set.not_subset.mp
    (show ¬ connectedComponentIn (Trace P)ᶜ w ⊆ ball (0:ℂ) R from
      fun subset => hw.2 (isBounded_ball.subset subset))
  exact (connectedComponentIn_eq member).trans (connectedComponentIn_eq (entire far)).symm

-- There is a parameter in the interior of a regular piece.
lemma regularPoint {γ : ℝ → ℂ} {c d : ℝ} (pieces : Pieces γ c d) :
    ∃ t ∈ Ioo c d, ContinuousAt (deriv γ) t ∧ deriv γ t ≠ 0 := by
  induction pieces with
  | @arc c d cd v continuous nonzero derivative =>
    obtain ⟨t,ct,td⟩ := exists_between cd
    have point : t ∈ Icc c d := ⟨ct.le,td.le⟩
    refine ⟨t,⟨ct,td⟩,?_,by rw [(derivative t ⟨ct,td⟩).deriv]; exact nonzero t point⟩
    apply (continuous.continuousAt (Icc_mem_nhds ct td)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ct td] with s hs
    exact (derivative s hs).deriv
  | cut _ right _ _ first _ =>
    obtain ⟨t,ht,smooth,speed⟩ := first
    exact ⟨t,⟨ht.1,ht.2.trans right⟩,smooth,speed⟩

-- Simplicity isolates a short arc from the rest of the parametrization.
lemma isolate (closed : ClosedPath P) (simple : SimplePath P) {t : ℝ}
    (ht : t ∈ Ioo P.a P.b) {S : Set ℝ} (near : S ∈ 𝓝 t) :
    ∃ r > 0, ∀ s ∈ Icc P.a P.b, P.γ s ∈ ball (P.γ t) r → s ∈ S := by
  let K := Icc P.a P.b ∩ (interior S)ᶜ
  have compact : IsCompact K := isCompact_Icc.inter_right isOpen_interior.isClosed_compl
  have off : P.γ t ∉ P.γ '' K := by
    rintro ⟨s,⟨hs,outside⟩,equal⟩
    rcases hs.1.eq_or_lt with left|strict
    · rw [← left,show P.γ P.a = P.γ P.b from closed] at equal
      exact ht.2.ne' (simple (right_mem_Ioc.mpr P.ab) (Ioo_subset_Ioc_self ht) equal)
    have same := simple ⟨strict,hs.2⟩ (Ioo_subset_Ioc_self ht) equal
    exact outside (same.symm ▸ mem_interior_iff_mem_nhds.mpr near)
  have disjoint := (compact.image_of_continuousOn (P.cont.mono inter_subset_left)
    ).isClosed.isOpen_compl.mem_nhds off
  obtain ⟨r,positive,avoid⟩ := Metric.mem_nhds_iff.mp disjoint
  refine ⟨r,positive,fun s hs close => ?_⟩
  by_contra outside
  exact avoid close ⟨s,⟨hs,fun h => outside (interior_subset h)⟩,rfl⟩

-- Choose the reciprocal of the velocity at an interior point of one arc.
-- Multiplying by it makes the velocity's real part positive nearby.
-- A bump around that point vanishes on all the remaining arcs.
lemma detectsArc (closed : ClosedPath P) (simple : SimplePath P) :
    ∃ f : ℂ → ℂ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ LineIntegral P f ≠ 0 := by
  obtain ⟨t,ht,velocity,speed⟩ := regularPoint P.pieces
  let u := (deriv P.γ t)⁻¹
  let direction (s : ℝ) := (u * deriv P.γ s).re
  have positive : 0 < direction t := by
    unfold direction
    rw [show u * deriv P.γ t = 1 from inv_mul_cancel₀ speed,one_re]
    exact one_pos
  have cont : ContinuousAt direction t :=
    continuous_re.continuousAt.comp (continuousAt_const.mul velocity)
  have good : {s | 0 < direction s} ∈ 𝓝 t := cont.preimage_mem_nhds (lt_mem_nhds positive)
  obtain ⟨r,hr,isolated⟩ := isolate P closed simple ht good
  let bump : ContDiffBump (P.γ t) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let f (z : ℂ) := (bump z : ℂ) * u
  have smooth : ContDiff ℝ 1 f :=
    (ofRealCLM.contDiff.comp bump.contDiff).mul contDiff_const
  have compact : HasCompactSupport f :=
    bump.hasCompactSupport.comp_left (g := fun x : ℝ => (x:ℂ) * u) (by simp)
  refine ⟨f,smooth,compact,?_⟩
  let integrand (s : ℝ) := f (P.γ s) * deriv P.γ s
  let h (s : ℝ) := (integrand s).re
  have realPart (s) : h s = bump (P.γ s) * direction s := by
    simp only [h,integrand,f,mul_assoc,direction,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  have finite : IntervalIntegrable integrand volume P.a P.b :=
    p204_l37 P smooth.continuous.continuousOn
  have nonnegative : 0 ≤ᵐ[volume.restrict (Ioc P.a P.b)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change 0 ≤ h s
    rw [realPart]
    by_cases near : P.γ s ∈ ball (P.γ t) r
    · exact mul_nonneg bump.nonneg
        (show 0 < direction s from isolated s (Ioc_subset_Icc_self hs) near).le
    rw [bump.zero_of_le_dist (le_of_not_gt (mt mem_ball.mpr near)),zero_mul]
  have nonzero : Function.support h ∈ 𝓝 t := by
    have center : P.γ ⁻¹' ball (P.γ t) bump.rOut ∈ 𝓝 t :=
      (P.cont.continuousAt (Icc_mem_nhds ht.1 ht.2)).preimage_mem_nhds
        (ball_mem_nhds _ hr)
    filter_upwards [center,good] with s hs favorable
    apply Function.mem_support.mpr
    rw [realPart]
    exact (mul_pos (bump.pos_of_mem_ball hs) favorable).ne'
  have integrable : IntegrableOn h (Ioc P.a P.b) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le P.ab.le).mp finite).re
  have positiveIntegral : 0 < ∫ s in P.a..P.b, h s := by
    rw [intervalIntegral.integral_of_le P.ab.le]
    apply (setIntegral_pos_iff_support_of_nonneg_ae nonnegative integrable).mpr
    exact volume.measure_pos_of_mem_nhds (inter_mem nonzero (Ioc_mem_nhds ht.1 ht.2))
  have realIntegral : (∫ s in P.a..P.b, h s) = (LineIntegral P f).re :=
    intervalIntegral.intervalIntegral_re finite
  intro zero
  rw [realIntegral,zero,zero_re] at positiveIntegral
  exact lt_irrefl _ positiveIntegral

lemma interior (closed : ClosedPath P) (simple : SimplePath P) :
    ∃ z, InBoundedComponent P z := by
  by_contra none
  obtain ⟨f,smooth,compact,nonzero⟩ := detectsArc P closed simple
  apply nonzero
  rw [smoothGreen P smooth compact]
  have vanishes : (fun z => Dbar f z * Winding P z) =ᵐ[volume] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (nullTrace P)] with z hz
    have outside : InUnboundedComponent P z := ⟨hz,fun bounded => none ⟨z,hz,bounded⟩⟩
    rw [p205_l53_exterior P closed outside,mul_zero,Pi.zero_apply]
  rw [integral_congr_ae vanishes]
  simp

-- Equal or opposite winding numbers would provide a logarithm of a
-- ratio or product on the trace. In either case, a distinct bounded
-- component would allow the zero at a to be removed continuously.
lemma sameInterior (closed : ClosedPath P) (simple : SimplePath P)
    (first : InBoundedComponent P a) (second : InBoundedComponent P b) :
    connectedComponentIn (Trace P)ᶜ a = connectedComponentIn (Trace P)ᶜ b := by
  classical
  by_contra different
  let U := connectedComponentIn (Trace P)ᶜ a
  have member : a ∈ U := mem_connectedComponentIn (show a ∈ (Trace P)ᶜ from first.1)
  have away : b ∉ closure U := by
    intro inClosure
    have outside : b ∉ U := fun h => different (connectedComponentIn_eq h)
    have edge : b ∈ frontier U := ⟨inClosure,fun h => outside (interior_subset h)⟩
    exact second.1 (InteriorWinding.componentBoundary P edge)
  have nonzero (z) (hz : z ∈ closure U) : z-b ≠ 0 :=
    sub_ne_zero.mpr (ne_of_mem_of_not_mem hz away)
  obtain ⟨L,cL,left,firstChange⟩ := pathLog P first.1
  obtain ⟨R,cR,right,secondChange⟩ := pathLog P second.1
  have signs : Winding P a = Winding P b ∨ Winding P a = -Winding P b := by
    rcases p205_l53_interior P closed simple first with h|h <;>
      rcases p205_l53_interior P closed simple second with k|k <;> simp [h,k]
  have correction : ∃ D h : ℂ → ℂ, Continuous D ∧ ContinuousOn h (closure U) ∧
      (∀ z ∈ closure U, h z ≠ 0) ∧ ∀ z ∈ frontier U, exp (D z) * h z = z-a := by
    rcases signs with same|opposite
    · have ends : L P.a - R P.a = L P.b - R P.b := by
        rw [same,secondChange] at firstChange
        linear_combination firstChange
      obtain ⟨D,cD,matchPath⟩ := descend P simple closed (cL.sub cR) ends
      refine ⟨D,fun z => z-b,cD,continuousOn_id.sub continuousOn_const,nonzero,?_⟩
      intro z hz
      obtain ⟨t,ht,rfl⟩ := InteriorWinding.componentBoundary P hz
      rw [matchPath t ht,Pi.sub_apply,exp_sub,left t ht,right t ht,
        div_mul_cancel₀ _ (nonzero _ hz.1)]
    have ends : L P.a + R P.a = L P.b + R P.b := by
      rw [opposite,mul_neg,secondChange] at firstChange
      linear_combination firstChange
    obtain ⟨D,cD,matchPath⟩ := descend P simple closed (cL.add cR) ends
    refine ⟨D,fun z => (z-b)⁻¹,cD,(continuousOn_id.sub continuousOn_const).inv₀ nonzero,
      fun z hz => inv_ne_zero (nonzero z hz),?_⟩
    intro z hz
    obtain ⟨t,ht,rfl⟩ := InteriorWinding.componentBoundary P hz
    rw [matchPath t ht,Pi.add_apply,exp_add,left t ht,right t ht,
      mul_inv_cancel_right₀ (nonzero _ hz.1)]
  obtain ⟨D,h,smooth,continuous,avoids,glue⟩ := correction
  let F := U.piecewise (fun z => exp (D z) * h z) (fun z => z-a)
  have cont : Continuous F := continuous_piecewise glue
    (smooth.cexp.continuousOn.mul continuous) (continuousOn_id.sub continuousOn_const)
  refine largeCircle (a := a) first.2 cont ?_ (fun z hz => by simp [F,U,hz])
  intro z
  by_cases hz : z ∈ U
  · simp only [F,piecewise_eq_of_mem _ _ _ hz]
    exact mul_ne_zero (exp_ne_zero _) (avoids z (subset_closure hz))
  simp only [F,piecewise_eq_of_notMem _ _ _ hz]
  exact sub_ne_zero.mpr (ne_of_mem_of_not_mem member hz).symm

end Separation

/-- The complementary components are represented by an interior and
an exterior point. Their distinctness follows from boundedness. -/
theorem p205_l50 (P : RegularPath) (closed : ClosedPath P) (simple : SimplePath P) :
    ∃ a b : ℂ, InBoundedComponent P a ∧ InUnboundedComponent P b ∧
      connectedComponentIn (Trace P)ᶜ a ≠ connectedComponentIn (Trace P)ᶜ b ∧
      ∀ z ∉ Trace P, connectedComponentIn (Trace P)ᶜ z = connectedComponentIn (Trace P)ᶜ a ∨
        connectedComponentIn (Trace P)ᶜ z = connectedComponentIn (Trace P)ᶜ b := by
  obtain ⟨a,inside⟩ := Separation.interior P closed simple
  obtain ⟨b,outside,uniqueExterior⟩ := Separation.exterior P closed
  refine ⟨a,b,inside,outside,fun same => outside.2 (same ▸ inside.2),?_⟩
  intro z off
  by_cases bounded : Bornology.IsBounded (connectedComponentIn (Trace P)ᶜ z)
  · exact Or.inl (Separation.sameInterior P closed simple ⟨off,bounded⟩ inside)
  exact Or.inr (uniqueExterior z ⟨off,bounded⟩)

abbrev JordanSeparation := p205_l50

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB

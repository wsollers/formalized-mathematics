import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Separation
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Boundary
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Rank
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Pompeiu

/-!
# The area estimate for Koebe's quarter theorem

For the supplied proof of Theorem B.35 on p. 214, consider an injective
function 1/z + h(z) on the punctured unit disc that omits zero.
The image of each centered circle has winding number −1 at zero.
Its signed area is nonpositive by the results on pp. 205–206.
The term 1/z contributes the area of a clockwise circle of radius 1/r.
The analytic part contributes at least the area of the disc of radius
r |h′(0)|. Letting r tend to one bounds |h′(0)| by one.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Chapter00 JordanGreen Set Filter Metric Function MeasureTheory Complex
open scoped Topology Real ComplexConjugate ContDiff
namespace Koebe

variable {r : ℝ} {h g : ℂ → ℂ}

lemma nonpositiveIndex (P : RegularPath) (closed : ClosedPath P) (simple : SimplePath P)
    (omits : (0:ℂ) ∉ Trace P) (clockwise : Winding P 0 = -1) {z : ℂ} (off : z ∉ Trace P) :
    (Winding P z).re ≤ 0 := by
  have inside : InBoundedComponent P 0 := by
    refine ⟨omits,?_⟩
    by_contra outside
    have zero := p205_l53_exterior P closed ⟨omits,outside⟩
    simp [clockwise] at zero
  by_cases bounded : Bornology.IsBounded (connectedComponentIn (Trace P)ᶜ z)
  · have same := Separation.sameInterior P closed simple inside (show InBoundedComponent P z from ⟨off,bounded⟩)
    have belongs : z ∈ connectedComponentIn (Trace P)ᶜ 0 :=
      same.symm ▸ mem_connectedComponentIn (show z ∈ (Trace P)ᶜ from off)
    rw [p205_l37_component P closed omits belongs,clockwise]
    simp
  rw [p205_l53_exterior P closed ⟨off,bounded⟩]
  simp

lemma nonpositiveArea (P : RegularPath) (closed : ClosedPath P) (simple : SimplePath P)
    (omits : (0:ℂ) ∉ Trace P) (clockwise : Winding P 0 = -1) :
    (LineIntegral P (fun z => conj z)).im ≤ 0 := by
  obtain ⟨R,positive,inside⟩ := (loop P closed).compact.isBounded.exists_pos_norm_lt
  -- Green's formula for a smooth compactly supported test applies
  -- after cutting off the conjugate outside a disc enclosing the trace.
  let cutoff : ContDiffBump (0:ℂ) := ⟨R,R+1,positive,by linarith⟩
  let F (z : ℂ) := (cutoff z : ℂ) * conj z
  have regular : ContDiff ℝ 1 F := (ofRealCLM.contDiff.comp cutoff.contDiff).mul
    conjCLE.toContinuousLinearMap.contDiff
  have supported : HasCompactSupport F :=
    (cutoff.hasCompactSupport.comp_left (g := fun x : ℝ => (x:ℂ)) (by simp)).mul_right
  have equal (z) (hz : z ∈ ball (0:ℂ) R) : F z = conj z := by
    simp [F,cutoff.one_of_mem_closedBall (ball_subset_closedBall hz)]
  have identity : LineIntegral P (fun z => conj z) = LineIntegral P F :=
    (loop P closed).congr continuous_conj.continuousOn
      (fun z hz => (equal z (mem_ball_zero_iff.mpr (inside z hz))).symm)
  obtain ⟨integrable,green⟩ := smoothGreenIntegrable P regular supported
  rw [identity,green,Complex.mul_im]
  norm_num [Complex.mul_re,Complex.mul_im]
  have realPart := integral_re integrable
  change _ = (∫ z, Dbar F z * Winding P z).re at realPart
  rw [← realPart]
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
  apply integral_nonpos_of_ae
  filter_upwards [ae_iff.mpr (show volume {z | ¬ z ∉ Trace P} = 0 by simpa using nullTrace P)] with z off
  change (Dbar F z * Winding P z).re ≤ 0
  by_cases near : z ∈ ball (0:ℂ) R
  · have localEq : F =ᶠ[𝓝 z] (fun x => conj x) :=
      mem_of_superset (isOpen_ball.mem_nhds near) (fun _ i => equal _ i)
    have bar : Dbar F z = 1 := by
      unfold Dbar p007_l61
      rw [localEq.fderiv_eq]
      rw [show fderiv ℝ (fun x => conj x) z = conjCLE.toContinuousLinearMap from
        conjCLE.toContinuousLinearMap.hasFDerivAt.fderiv]
      simp
    rw [bar,one_mul]
    exact nonpositiveIndex P closed simple omits clockwise off
  have zero : Winding P z = 0 := (loop P closed).index_ball
    (fun w hw => mem_ball_zero_iff.mpr (inside w hw)) near
  simp [zero]

abbrev disc := ball (0:ℂ) 1
abbrev punctured := disc \ {0}
lemma puncturedOpen : IsOpen punctured := isOpen_ball.sdiff isClosed_singleton

lemma inPunctured (positive : 0 < r) (small : r < 1) {z : ℂ}
    (onCircle : z ∈ sphere (0:ℂ) r) : z ∈ punctured := by
  have norm : ‖z‖ = r := mem_sphere_zero_iff_norm.mp onCircle
  exact ⟨mem_ball_zero_iff.mpr (norm.trans_lt small),norm_pos_iff.mp (norm.symm ▸ positive)⟩

lemma circleImage (positive : 0 < r) (small : r < 1)
    (hol : DifferentiableOn ℂ g punctured) (injective : InjOn g punctured) :
    ∃ P : RegularPath, ClosedPath P ∧ SimplePath P ∧ Trace P ⊆ g '' punctured ∧
      ∀ f : ℂ → ℂ, LineIntegral P f = ∮ z in C(0,r), f (g z) * deriv g z := by
  let c := circleMap (0:ℂ) r
  let speed (t : ℝ) := deriv c t * deriv g (c t)
  have inside (t : ℝ) : c t ∈ punctured :=
    inPunctured positive small (circleMap_mem_sphere _ positive.le _)
  have continuousC : Continuous c := continuous_circleMap _ _
  have derivative (t : ℝ) : HasDerivAt (g ∘ c) (speed t) t :=
    (hol.differentiableAt (puncturedOpen.mem_nhds (inside t))).hasDerivAt.scomp t
      (differentiable_circleMap _ _ t).hasDerivAt
  have continuousSpeed : Continuous speed := by
    have regular : Continuous (deriv c) := by
      unfold c
      simp only [funext (deriv_circleMap (0:ℂ) r)]
      fun_prop
    exact regular.mul ((hol.deriv puncturedOpen).continuousOn.comp_continuous continuousC inside)
  have nonzero (t : ℝ) : speed t ≠ 0 := mul_ne_zero (deriv_circleMap_ne_zero positive.ne')
    (Chapter01.p044_l19 puncturedOpen hol injective (inside t))
  let P : RegularPath := ⟨0,2*π,Real.two_pi_pos,g ∘ c,
    (hol.continuousOn.comp_continuous continuousC inside).continuousOn,
    .arc Real.two_pi_pos speed continuousSpeed.continuousOn (fun t _ => nonzero t)
      (fun t _ => derivative t)⟩
  refine ⟨P,congrArg g (periodic_circleMap 0 r).eq.symm,?_,?_,?_⟩
  · intro s hs t ht equal
    exact (p011_l03 0 positive).2.1 hs ht (injective (inside s) (inside t) equal)
  · rintro _ ⟨t,_,rfl⟩
    exact ⟨_,inside t,rfl⟩
  intro f
  change (∫ t in (0:ℝ)..2*π, f (g (c t)) * deriv (g ∘ c) t) = _
  unfold circleIntegral
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [(derivative t).deriv]
  change f (g (c t)) * (deriv c t * deriv g (c t)) = deriv c t * (f (g (c t)) * deriv g (c t))
  ring

lemma cauchyZero (positive : 0 < r) (small : r < 1)
    (hol : DifferentiableOn ℂ h disc) : (∮ z in C(0,r), h z) = 0 :=
  theorem_B_3_disc positive ⟨hol.mono (ball_subset_ball small.le),
    hol.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball small))⟩

def exterior (h : ℂ → ℂ) (z : ℂ) := z⁻¹ + h z

lemma exteriorDeriv (hol : DifferentiableOn ℂ h disc) {z} (inside : z ∈ punctured) :
    HasDerivAt (exterior h) (-(z^2)⁻¹ + deriv h z) z := by
  simpa only [neg_div,one_div] using!
    ((hasDerivAt_id' z).inv (show z ≠ 0 from inside.2)).add
      (hol.differentiableAt (isOpen_ball.mem_nhds inside.1)).hasDerivAt

lemma clockwise (positive : 0 < r) (small : r < 1)
    (hol : DifferentiableOn ℂ h disc) (nonzero : ∀ z ∈ punctured, exterior h z ≠ 0) :
    (∮ z in C(0,r), (exterior h z)⁻¹ * deriv (exterior h) z) = -period := by
  -- The logarithmic derivative splits into that of 1+zh and −1/z.
  let numerator (z : ℂ) := 1 + z * h z
  have analytic : DifferentiableOn ℂ numerator disc :=
    (differentiableOn_const _).add (differentiableOn_id.mul hol)
  have avoids (z) (hz : z ∈ disc) : numerator z ≠ 0 := by
    by_cases zero : z = 0
    · simp [numerator,zero]
    rw [show numerator z = z * exterior h z by simp [numerator,exterior,mul_add,zero]]
    exact mul_ne_zero zero (nonzero z ⟨hz,zero⟩)
  let ratio (z : ℂ) := deriv numerator z / numerator z
  have ratioHol : DifferentiableOn ℂ ratio disc := (analytic.deriv isOpen_ball).div analytic avoids
  have onCircle : sphere (0:ℂ) r ⊆ disc := sphere_subset_closedBall.trans (closedBall_subset_ball small)
  have eq : EqOn (fun z => (exterior h z)⁻¹ * deriv (exterior h) z)
      (fun z => ratio z - (z-0)⁻¹) (sphere 0 r) := by
    intro z hz
    have inside := inPunctured positive small hz
    have nz : z ≠ 0 := inside.2
    have dn : deriv numerator z = 1*h z + z*deriv h z :=
      (((hasDerivAt_id' z).mul (hol.differentiableAt (isOpen_ball.mem_nhds inside.1)).hasDerivAt).const_add 1).deriv
    dsimp only [ratio]
    rw [(exteriorDeriv hol inside).deriv,dn,sub_zero,
      show numerator z = z * exterior h z by simp [numerator,exterior,mul_add,nz]]
    have ne := nonzero z inside
    field_simp
    unfold exterior
    field_simp
    ring
  rw [circleIntegral.integral_congr positive.le eq,
    circleIntegral.integral_sub (g := fun z => (z-0)⁻¹) (ratioHol.continuousOn.mono onCircle |>.circleIntegrable positive.le)
      (((continuousOn_id.sub continuousOn_const).inv₀
        (fun z hz => sub_ne_zero.mpr (inPunctured positive small hz).2)).circleIntegrable positive.le),
    cauchyZero positive small ratioHol,circleIntegral.integral_sub_inv_of_mem_ball
      (mem_ball_self positive),zero_sub]

lemma signedBound (positive : 0 < r) (small : r < 1)
    (hol : DifferentiableOn ℂ h disc) (nonzero : ∀ z ∈ punctured, exterior h z ≠ 0)
    (injective : InjOn (exterior h) punctured) :
    (∮ z in C(0,r), conj (exterior h z) * deriv (exterior h) z).im ≤ 0 := by
  obtain ⟨P,closed,simple,trace,integral⟩ := circleImage positive small
    (fun _ i => (exteriorDeriv hol i).differentiableAt.differentiableWithinAt) injective
  have omits : (0:ℂ) ∉ Trace P := by
    intro i
    obtain ⟨z,hz,e⟩ := trace i
    exact nonzero z hz e
  have direction : Winding P 0 = -1 := by
    rw [Winding,p205_l28,integral]
    simp only [sub_zero,clockwise positive small hol nonzero,mul_neg,inv_mul_cancel₀ period_ne]
  rw [← integral (fun z => conj z)]
  exact nonpositiveArea P closed simple omits direction

lemma discGreen (positive : 0 < r) (small : r < 1)
    (smooth : ContDiffOn ℝ 1 g disc) :
    (∮ z in C(0,r), g z) = (2*I) * ∫ z in ball 0 r, Dbar g z := by
  have inside : closedBall (0:ℂ) r ⊆ disc := closedBall_subset_ball small
  have bar := (Chapter04.Pompeiu.continuousBar isOpen_ball smooth).mono inside
  obtain ⟨B,bound⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn bar
  rw [← ring_integral _ positive]
  refine green _ isOpen_ball isBounded_ball ?_ (traceCover (circle 0 positive))
    (nullTrace (circle 0 positive)) (fun z hz => ring_index_in _ positive hz) ?_
    (fun _ reg k => smoothGreen (circle 0 positive) reg k)
    (smooth.continuousOn.mono (closure_ball_subset_closedBall.trans inside))
    (smooth.mono (ball_subset_ball small.le)) (fun z hz => bound z (ball_subset_closedBall hz))
    ((bar.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  · rw [ring_trace,frontier_ball _ positive.ne']
  intro z off outside
  rw [ring_trace,mem_sphere] at off
  exact ring_index_out _ positive (not_le.mpr (lt_of_le_of_ne
    (not_lt.mp (mt mem_ball.mpr outside)) (Ne.symm off)))

lemma conjDerivative (hol : DifferentiableOn ℂ h disc) (analytic : DifferentiableOn ℂ g disc) :
    ContDiffOn ℝ 1 (fun z => conj (h z) * g z) disc ∧
    ∀ z ∈ disc, Dbar (fun z => conj (h z) * g z) z = conj (deriv h z) * g z := by
  have regular : ContDiffOn ℝ 1 h disc :=
    (hol.contDiffOn isOpen_ball).restrict_scalars ℝ
  have other : ContDiffOn ℝ 1 g disc :=
    (analytic.contDiffOn isOpen_ball).restrict_scalars ℝ
  refine ⟨(conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn regular).mul other,?_⟩
  intro z hz
  have d := (hol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.complexToReal_fderiv
  have e := (analytic.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.complexToReal_fderiv
  have pair := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z d).mul e
  unfold Dbar p007_l61
  change ((fderiv ℝ ((conjCLE.toContinuousLinearMap ∘ h) * g) z) 1 +
    I * (fderiv ℝ ((conjCLE.toContinuousLinearMap ∘ h) * g) z) I) / 2 = _
  rw [pair.fderiv]
  simp [mul_add]
  ring_nf
  simp [I_sq]
  ring

lemma conjugateCircle (positive : 0 < r) {z : ℂ} (onCircle : z ∈ sphere (0:ℂ) r) :
    conj z = (r:ℂ)^2 * z⁻¹ := by
  have norm := mem_sphere_zero_iff_norm.mp onCircle
  have ne : z ≠ 0 := norm_pos_iff.mp (norm.symm ▸ positive)
  apply mul_left_cancel₀ ne
  rw [mul_conj,normSq_eq_norm_sq,norm,ofReal_pow]
  field_simp

lemma moment (positive : 0 < r) (small : r < 1) (hol : DifferentiableOn ℂ h disc) :
    (∮ z in C(0,r), conj z * h z) = (r:ℂ)^2 * (period * h 0) := by
  have regular : DiffContOnCl ℂ h (ball 0 r) := ⟨hol.mono (ball_subset_ball small.le),
    hol.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball small))⟩
  have identity : (∮ z in C(0,r), z⁻¹ * h z) = period * h 0 := by
    have formula := p011_l04 regular (mem_ball_self positive)
    simp only [sub_zero,div_eq_inv_mul] at formula
    exact ((mul_inv_cancel_left₀ period_ne _).symm).trans
      (congrArg (period * ·) formula.symm)
  rw [← identity,← circleIntegral.integral_const_mul]
  apply circleIntegral.integral_congr positive.le
  intro z hz
  dsimp only
  rw [conjugateCircle positive hz,mul_assoc]

lemma areaLower (positive : 0 < r) (small : r < 1)
    (hol : DifferentiableOn ℂ h disc) :
    2*π*r^2*‖deriv h 0‖^2 ≤ (∮ z in C(0,r), conj (h z) * deriv h z).im := by
  let b := deriv h 0
  -- The real part of the resulting Green density is |h′(z)−b|².
  let q (z : ℂ) := conj b * b - 2 * conj b * deriv h z
  have derivative := hol.deriv isOpen_ball
  have analytic : DifferentiableOn ℂ q disc :=
    (differentiableOn_const _).sub (derivative.const_mul _)
  obtain ⟨smooth,density⟩ := conjDerivative hol derivative
  obtain ⟨other,correction⟩ := conjDerivative differentiableOn_id analytic
  let F (z : ℂ) := conj (h z) * deriv h z + conj (id z) * q z
  have regular : ContDiffOn ℝ 1 F disc := smooth.add other
  have integrable : IntegrableOn (Dbar F) (ball 0 r) volume := ((Chapter04.Pompeiu.continuousBar isOpen_ball regular).mono
    (closedBall_subset_ball small)).integrableOn_compact (isCompact_closedBall _ _)
    |>.mono_set ball_subset_closedBall
  have nonnegative : 0 ≤ (∫ z in ball (0:ℂ) r, Dbar F z).re := by
    have realPart := integral_re integrable
    change _ = (∫ z in ball (0:ℂ) r, Dbar F z).re at realPart
    rw [← realPart]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    change 0 ≤ (Dbar F z).re
    have inside : z ∈ disc := ball_subset_ball small.le hz
    have equality : Dbar F z = conj (deriv h z) * deriv h z + q z := by
      have first := (smooth.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds inside)
      have second := (other.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds inside)
      have add : Dbar F z = Dbar (fun w => conj (h w) * deriv h w) z +
          Dbar (fun w => conj (id w) * q w) z := by
        unfold Dbar p007_l61 F
        rw [fderiv_fun_add first second]
        simp only [add_apply]
        ring
      rw [add,density z inside,correction z inside,deriv_id]
      simp
    rw [equality]
    unfold q
    norm_num [Complex.mul_re,Complex.mul_im]
    nlinarith [sq_nonneg ((deriv h z).re-b.re),sq_nonneg ((deriv h z).im-b.im)]
  have sphereIn : sphere (0:ℂ) r ⊆ disc :=
    sphere_subset_closedBall.trans (closedBall_subset_ball small)
  have bound : 0 ≤ (∮ z in C(0,r), F z).im := by
    rw [discGreen positive small regular]
    norm_num [Complex.mul_im]
    exact nonnegative
  have adjust : q 0 = -(‖deriv h 0‖^2:ℝ) := by
    unfold q b
    rw [← normSq_eq_norm_sq,← mul_conj]
    ring
  unfold F at bound
  simp only [id_eq] at bound
  rw [circleIntegral.integral_add (smooth.continuousOn.mono sphereIn |>.circleIntegrable positive.le)
    (g := fun z => conj z * q z) (other.continuousOn.mono sphereIn |>.circleIntegrable positive.le),
    moment positive small analytic,adjust] at bound
  norm_num [period,mul_im,mul_re,pow_two] at bound
  linarith

-- Conjugating the zero circle integral kills the second mixed term.
lemma crossTerm (positive : 0 < r) (small : r < 1)
    (hol : DifferentiableOn ℂ h disc) :
    (∮ z in C(0,r), conj (h z) * (z^2)⁻¹) = 0 := by
  have identity : (∮ z in C(0,r), conj (h z) * (z^2)⁻¹) =
      -((r:ℂ)^2)⁻¹ * conj (∮ z in C(0,r), h z) := by
    unfold circleIntegral
    rw [← intervalIntegral.intervalIntegral_conj,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    have sphere := circleMap_mem_sphere (0:ℂ) positive.le t
    have nz : circleMap 0 r t ≠ 0 := (inPunctured positive small sphere).2
    have radius : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr positive.ne'
    simp only [(p011_l03 0 positive).2.2 t,sub_zero,smul_eq_mul,map_mul,conj_I,
      conjugateCircle positive sphere]
    field_simp
  rw [identity,cauchyZero positive small hol,map_zero,mul_zero]

lemma areaUpper (positive : 0 < r) (small : r < 1)
    (hol : DifferentiableOn ℂ h disc) (nonzero : ∀ z ∈ punctured, exterior h z ≠ 0)
    (injective : InjOn (exterior h) punctured) :
    (∮ z in C(0,r), conj (h z) * deriv h z).im ≤ (r^2)⁻¹ * (2*π) := by
  -- Separate the two mixed terms, both with integral zero, from the
  -- analytic part and the clockwise contribution of the simple pole.
  let R : ℂ := ((r:ℂ)^2)⁻¹
  let A (z : ℂ) := conj (h z) * deriv h z
  let B (z : ℂ) := z * deriv h z
  let C (z : ℂ) := conj (h z) * (z^2)⁻¹
  let D (z : ℂ) := (z-0)⁻¹
  have derivative := hol.deriv isOpen_ball
  have sphereIn : sphere (0:ℂ) r ⊆ disc := sphere_subset_closedBall.trans (closedBall_subset_ball small)
  have nowhere (z) (hz : z ∈ sphere (0:ℂ) r) : z ≠ 0 := (inPunctured positive small hz).2
  have a : ContinuousOn A (sphere 0 r) := (continuous_conj.comp_continuousOn
    (hol.continuousOn.mono sphereIn)).mul (derivative.continuousOn.mono sphereIn)
  have b : DifferentiableOn ℂ B disc := differentiableOn_id.mul derivative
  have c : ContinuousOn C (sphere 0 r) := (continuous_conj.comp_continuousOn
    (hol.continuousOn.mono sphereIn)).mul ((continuousOn_id.pow 2).inv₀
      (fun z hz => pow_ne_zero _ (nowhere z hz)))
  have d : ContinuousOn D (sphere 0 r) := (continuousOn_id.sub continuousOn_const).inv₀
      (fun z hz => sub_ne_zero.mpr (nowhere z hz))
  have identity : EqOn (fun z => conj (exterior h z) * deriv (exterior h) z)
      (fun z => (A z - C z) + R * (B z - D z)) (sphere 0 r) := by
    intro z hz
    have nz := nowhere z hz
    dsimp only
    rw [(exteriorDeriv hol (inPunctured positive small hz)).deriv]
    unfold exterior A B C D R
    rw [map_add,map_inv₀,conjugateCircle positive hz,sub_zero]
    have radius : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr positive.ne'
    field_simp
    ring
  have bound := signedBound positive small hol nonzero injective
  have rest : ContinuousOn (fun z => R * (B z - D z)) (sphere 0 r) :=
    continuousOn_const.mul ((b.continuousOn.mono sphereIn).sub d)
  have first : ContinuousOn (fun z => A z - C z) (sphere 0 r) := a.sub c
  have second : (∮ z in C(0,r), C z) = 0 := crossTerm positive small hol
  have last : (∮ z in C(0,r), D z) = period :=
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self positive)
  rw [circleIntegral.integral_congr positive.le identity,
    circleIntegral.integral_add (first.circleIntegrable positive.le) (rest.circleIntegrable positive.le),
    circleIntegral.integral_sub (a.circleIntegrable positive.le) (c.circleIntegrable positive.le),
    circleIntegral.integral_const_mul,
    circleIntegral.integral_sub ((b.continuousOn.mono sphereIn).circleIntegrable positive.le)
      (d.circleIntegrable positive.le),second,last,cauchyZero positive small b] at bound
  have realR : R = ((r^2)⁻¹:ℝ) := by simp [R]
  rw [realR] at bound
  have scalar (x : ℝ) : ((x : ℂ) * (0 - period)).im = -(x * (2 * π)) := by
    norm_num [period,Complex.mul_im,Complex.mul_re]
  rw [sub_zero,add_im,scalar] at bound
  change (∮ z in C(0,r), A z).im ≤ _
  linarith

/-- The first coefficient estimate from the area theorem. -/
lemma firstCoefficient (hol : DifferentiableOn ℂ h disc)
    (nonzero : ∀ z ∈ punctured, exterior h z ≠ 0)
    (injective : InjOn (exterior h) punctured) : ‖deriv h 0‖ ≤ 1 := by
  have bound (r : ℝ) (positive : 0 < r) (small : r < 1) :
      r^2 * ‖deriv h 0‖^2 ≤ (r^2)⁻¹ := by
    apply le_of_mul_le_mul_left _ Real.two_pi_pos
    rw [← mul_assoc,mul_comm (2*π) ((r^2)⁻¹)]
    exact (areaLower positive small hol).trans (areaUpper positive small hol nonzero injective)
  have limit : Tendsto (fun r : ℝ => r^2 * ‖deriv h 0‖^2) (𝓝[<] 1) (𝓝 (1^2 * ‖deriv h 0‖^2)) :=
    (show ContinuousAt (fun r : ℝ => r^2 * ‖deriv h 0‖^2) 1 by fun_prop).tendsto
      |>.mono_left nhdsWithin_le_nhds
  have right : ContinuousAt (fun r : ℝ => (r^2)⁻¹) 1 := by fun_prop (disch := norm_num)
  have estimate := le_of_tendsto_of_tendsto limit (right.tendsto.mono_left nhdsWithin_le_nhds)
    (show ∀ᶠ r in 𝓝[<] (1:ℝ), r^2 * ‖deriv h 0‖^2 ≤ (r^2)⁻¹ by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with r hr
      exact bound r hr.1 hr.2)
  norm_num at estimate
  nlinarith

end Koebe

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB

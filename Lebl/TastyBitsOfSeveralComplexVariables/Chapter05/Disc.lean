import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.ChangeOfVariables
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Dilation

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter00 Chapter01 Complex MeasureTheory Set Metric
open scoped ComplexConjugate Real
variable {z w : ℂ} {f : ℂ → ℂ}

abbrev p162_l45 := @Chapter00.p011_l04
abbrev DiscCauchyStart := @p162_l45

theorem p163_l03 (t : ℝ) :
    let u := circleMap 0 1 t
    u * conj u = 1 ∧ conj u * deriv (circleMap 0 1) t = I := by
  have e : ‖circleMap 0 1 t‖ = 1 := by
    simpa [mem_sphere] using circleMap_mem_sphere (0:ℂ) zero_le_one t
  have m := (p006_l28 (circleMap 0 1 t)).1
  rw [e,one_pow,ofReal_one] at m
  refine ⟨m,?_⟩
  rw [deriv_circleMap,← mul_assoc,mul_comm (conj _),m,one_mul]
abbrev AngularArcDifferential := p163_l03

theorem p163_l24 (hz : z ∈ UnitDisc) (hw : w ∈ closure UnitDisc) : 1-z*conj w ≠ 0 := by
  rw [UnitDisc,p009_l14,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hw
  apply sub_ne_zero.mpr
  intro e
  have q := (mul_le_of_le_one_right (norm_nonneg z) hw).trans_lt (mem_ball_zero_iff.mp hz)
  rw [← norm_conj w,← norm_mul,← e,norm_one] at q
  exact lt_irrefl _ q
abbrev ReflectedDenominatorRegular := @p163_l24

def p163_l26 (z w : ℂ) := (2*π:ℂ)⁻¹ / (1-z*conj w)
abbrev DiscSzego := p163_l26

theorem example_5_3_1 (hf : DiffContOnCl ℂ f UnitDisc) (hz : z ∈ UnitDisc) :
    f z = ∫ t in 0..2*π, f (circleMap 0 1 t) * p163_l26 z (circleMap 0 1 t) := by
  rw [(Chapter00.p009_l28 hf hz).2,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only; rw [← (Chapter00.p009_l26.2 t).1]
  let u := circleMap 0 1 t
  have m : u * conj u = 1 := (p163_l03 t).1
  have h : u ∈ closure UnitDisc := frontier_subset_closure (by
    rw [Chapter00.p009_l21.2]
    simpa [u,mem_sphere] using circleMap_mem_sphere (0:ℂ) zero_le_one t)
  have e : u * (1-z*conj u) = u-z := by linear_combination -z*m
  change (2*π:ℂ)⁻¹ * (f u * u / (u-z)) = f u * p163_l26 z u
  rw [← e,p163_l26]
  field_simp [p163_l24 hz h,left_ne_zero_of_mul_eq_one m]
abbrev DiscBoundaryReproduction := @example_5_3_1

-- In the angle parametrization of a radius-R circle the element of
-- arc length is R dt. At its center the Riesz section is constant.
def centerDensity (R : ℝ) := (2 * π * R : ℂ)⁻¹

theorem p160_l03 {R T : ℝ} (hr : 0 < R) (ht : 0 < T) (ne : R ≠ T) :
    centerDensity R ≠ centerDensity T ∧
    ∀ r : ℝ, 0 < r → ∀ g : ℂ → ℂ, DiffContOnCl ℂ g (ball 0 r) →
      g 0 = ∫ t in 0..2*π, g (circleMap 0 r t) * centerDensity r * r := by
  constructor
  · intro e
    exact ne (ofReal_injective (mul_left_cancel₀ (by exact_mod_cast (by positivity : (2*π:ℝ) ≠ 0) : (2*π:ℂ) ≠ 0)
      (inv_injective e)))
  intro r p g h
  have c : DiffContOnCl ℂ g (ball 0 |r|) := by rwa [abs_of_pos p]
  have mean : (2*π)⁻¹ • (∫ t in 0..2*π, g (circleMap 0 r t)) = g 0 := c.circleAverage
  rw [← mean,Complex.real_smul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [centerDensity,ofReal_inv,ofReal_mul,ofReal_ofNat]
  field_simp [Complex.ofReal_ne_zero.mpr p.ne']
abbrev SzegoDependsOnRadius := @p160_l03

theorem p163_l42 (hz : z ∈ UnitDisc) (hw : w ∈ closure UnitDisc) :
    HasDerivAt (fun t : ℂ => t / (1-z*t)) ((1-z*conj w)^2)⁻¹ (conj w) := by
  convert! (hasDerivAt_id' (conj w)).fun_div
    (((hasDerivAt_id' (conj w)).const_mul z).const_sub 1) (p163_l24 hz hw) using 1
  ring
abbrev ReflectedPrimitiveDerivative := @p163_l42

def scalarPoint (z : ℂ) : Space 1 := fun _ => z
lemma scalar_mem (hz : z ∈ UnitDisc) : scalarPoint z ∈ UnitPolydisc 1 :=
  p013_l32.mpr (fun _ => mem_ball_zero_iff.mp hz)

theorem example_5_2_3 (hz : z ∈ UnitDisc) (hw : w ∈ UnitDisc) :
    p162_l09 (U := UnitPolydisc 1) isOpen_ball (scalarPoint z) (scalarPoint w) =
      (π:ℂ)⁻¹ / (1-z*conj w)^2 := by
  rw [exercise_5_2_8 (scalar_mem hz) (scalar_mem hw)]
  simp [scalarPoint,div_eq_mul_inv]
abbrev DiscBergmanKernel := @example_5_2_3

theorem p162_l22 :
    p162_l09 (U := UnitPolydisc 1) isOpen_ball 0 0 ≠
      p162_l09 (U := (univ : Set (Space 1))) isOpen_univ 0 0 := by
  rw [p164_l62_center isOpen_ball (mem_ball_self zero_lt_one),example_5_2_4,pow_one]
  exact inv_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
abbrev BergmanDependsOnDomain := p162_l22

theorem p163_l49 (d : DifferentiableOn ℂ f UnitDisc) (m : MemLp f 2 (volume.restrict UnitDisc))
    (hz : z ∈ UnitDisc) :
    f z = (π:ℂ)⁻¹ * ∫ w in UnitDisc, f w / (1-z*conj w)^2 := by
  let T := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℂ)
  have mp : MeasurePreserving T volume volume :=
    volume_preserving_piUnique (fun _ : Fin 1 => ℂ)
  have e : T ⁻¹' UnitDisc = UnitPolydisc 1 := by
    ext x
    rw [mem_preimage,p013_l32]
    exact ⟨fun h i => by rw [Subsingleton.elim i 0]; exact mem_ball_zero_iff.mp h,
      fun h => mem_ball_zero_iff.mpr (h 0)⟩
  have t : MapsTo T (UnitPolydisc 1) UnitDisc := e.ge
  have d' : DifferentiableOn ℂ (f ∘ T) (UnitPolydisc 1) :=
    d.comp (show Differentiable ℂ (fun x : Space 1 => x 0) by fun_prop).differentiableOn t
  have m' : MemLp (f ∘ T) 2 (bulk (UnitPolydisc 1)) := by
    have a := mp.restrict_preimage (show MeasurableSet UnitDisc from measurableSet_ball)
    rw [e] at a
    exact m.comp_measurePreserving a
  let F := embed d' m'
  have a := equation_5_1 isOpen_ball (scalar_mem hz) F
  have b := mp.setIntegral_preimage_emb T.measurableEmbedding
    (fun w => f w / (1-z*conj w)^2) UnitDisc
  rw [e] at b
  rw [← b,← integral_const_mul,← show rep F (scalarPoint z) = f z from
    rep_embed isOpen_ball d' m' (scalar_mem hz),a]
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  have id : scalarPoint (T x) = x := by funext i; rw [Subsingleton.elim i 0]; rfl
  have k := example_5_2_3 hz (t hx)
  rw [id] at k
  dsimp only; rw [k,show rep F x = f (T x) from rep_embed isOpen_ball d' m' hx]
  ring
abbrev DiscAreaReproduction := @p163_l49

theorem p163_l30 (hf : DiffContOnCl ℂ f UnitDisc) (hz : z ∈ UnitDisc) :
    (∫ t in 0..2*π, f (circleMap 0 1 t) * p163_l26 z (circleMap 0 1 t)) =
      (π:ℂ)⁻¹ * ∫ w in UnitDisc, f w / (1-z*conj w)^2 := by
  have b : Bornology.IsBounded UnitDisc := isBounded_ball
  have m : MemLp f 2 (volume.restrict UnitDisc) :=
    (memLp_two_iff_integrable_sq_norm
      (hf.differentiableOn.continuousOn.aestronglyMeasurable measurableSet_ball)).mpr
        (((hf.continuousOn.norm.pow 2).integrableOn_compact b.isCompact_closure).mono_set
          subset_closure)
  exact (example_5_3_1 hf hz).symm.trans (p163_l49 hf.differentiableOn m hz)
abbrev DiscBoundaryAreaIdentity := @p163_l30

theorem p163_l63 : Dense (regularElements (UnitPolydisc 1)) := (exercise_5_2_6 1).2
abbrev DiscAlgebraDenseInBergman := p163_l63

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05

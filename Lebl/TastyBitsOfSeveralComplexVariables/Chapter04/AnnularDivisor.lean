import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.AffineExtension
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Divisors
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible

/-!
# Local unit ratios in Exercise 4.6.5

The hypothesis on p. 155 controls the continuous function g near M.
It allows g to vanish elsewhere. This supplied counterexample separates
the local hypothesis from the global one used in the logarithm hint.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Set Complex
open scoped Real

namespace AnnularDivisor

def annuli : Set (Space 2) := {z | ∀ i, 3 / 4 < ‖z i‖ ∧ ‖z i‖ < 5 / 4}
def U := connectedComponentIn annuli 1

lemma unit_pair {z : Space 2} (u : ∀ i, ‖z i‖ = 1) : z ∈ annuli := by
  intro i
  rw [u]
  constructor <;> norm_num

-- A point outside either annulus gives a coordinate pole. Thus no
-- connected continuation patch can leave the component containing (1,1).
lemma domain : DomainOfHolomorphy U := by
  have op : IsOpen annuli := by
    unfold annuli
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_apply i).norm).inter
        (isOpen_lt (continuous_apply i).norm continuous_const)
  have inside : U ⊆ annuli := connectedComponentIn_subset _ _
  refine ⟨⟨op.connectedComponentIn,isConnected_connectedComponentIn_iff.mpr
    (unit_pair fun _ => norm_one)⟩,fun W V extension => ?_⟩
  have staysInside : W ⊆ annuli := by
    intro z hz i
    by_contra miss
    apply barrier extension (g := fun x => x i - z i) (by fun_prop) (by fun_prop)
      _ z hz (sub_self _)
    intro x hx vanish
    exact miss (sub_eq_zero.mp vanish ▸ inside hx i)
  obtain ⟨x,hx⟩ := extension.2.1
  have meet := extension.2.2.1 hx
  unfold U
  rw [connectedComponentIn_eq meet.1]
  have connected := extension.2.2.2.1.2.isPreconnected
  exact connected.subset_connectedComponentIn meet.2 staysInside

def planeEquation (z : Space 2) := z 0 + z 1 - 1
def M := {z ∈ U | 0 < (z 0).im ∧ planeEquation z = 0}

-- If z + w = 1 and z is real, the annular bounds on z force
-- either |w| < 3/4 or |w| > 5/4. This separates the two pieces.
lemma first_coordinate_not_real {z} (hu : z ∈ U) (zero : planeEquation z = 0) : (z 0).im ≠ 0 := by
  intro real
  have a : z ∈ annuli := connectedComponentIn_subset _ _ hu
  have firstBounds := a 0
  have secondBounds := a 1
  have v : z 0 = ((z 0).re : ℂ) := Complex.ext rfl (by simpa using real)
  have w : z 1 = ((1 - (z 0).re : ℝ) : ℂ) := by
    rw [ofReal_sub,ofReal_one,← v]
    unfold planeEquation at zero
    linear_combination zero
  rw [v,norm_real,Real.norm_eq_abs] at firstBounds
  rw [w,norm_real,Real.norm_eq_abs] at secondBounds
  rcases lt_abs.mp firstBounds.1 with pos|neg
  · rw [abs_of_pos (show 0 < (z 0).re by linarith)] at firstBounds
    rcases lt_abs.mp secondBounds.1 with small|large <;> linarith
  linarith [le_abs_self (1 - (z 0).re)]

-- On the upper patch, z + w − 1 cuts out precisely M. The lower
-- patch misses M, so the nonzero first coordinate defines it there.
def upper := U ∩ {z | 0 < (z 0).im ∨ planeEquation z ≠ 0}
def lower := U ∩ {z | (z 0).im < 0 ∨ planeEquation z ≠ 0}

lemma continuous_imag : Continuous (fun z : Space 2 => (z 0).im) := by fun_prop
lemma plane_holomorphic : Differentiable ℂ planeEquation := by unfold planeEquation; fun_prop

lemma upper_open : IsOpen upper := domain.1.1.inter
  ((isOpen_lt continuous_const continuous_imag).union
    (isOpen_ne_fun plane_holomorphic.continuous continuous_const))
lemma lower_open : IsOpen lower := domain.1.1.inter
  ((isOpen_lt continuous_imag continuous_const).union
    (isOpen_ne_fun plane_holomorphic.continuous continuous_const))

lemma derivative (z) : fderiv ℂ planeEquation z ≠ 0 := by
  let e := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ)
  have h : HasFDerivAt planeEquation (e 0 + e 1) z :=
    ((e 0).hasFDerivAt.add (e 1).hasFDerivAt).sub_const 1
  rw [h.fderiv]
  intro zero
  have a := DFunLike.congr_fun zero 1
  norm_num [e] at a

lemma equation : ReducedEquation upper M planeEquation := by
  refine ⟨plane_holomorphic.differentiableOn,fun z hz => ?_,fun z _ _ => derivative z⟩
  exact ⟨fun e => ⟨hz.1,hz.2.resolve_right (not_not.mpr e),e⟩,fun m => m.2.2⟩

lemma off_lower {z} (hz : z ∈ lower) : z ∉ M := by
  intro member
  exact (hz.2.elim (fun neg => lt_asymm member.2.1 neg) (fun nz => nz member.2.2))

lemma local_equations (z) (hz : z ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ z ∈ V ∧ ∃ r, ReducedEquation V M r ∧ ∀ x ∈ V, fderiv ℂ r x ≠ 0 := by
  by_cases here : z ∈ upper
  · exact ⟨upper,inter_subset_left,upper_open,here,planeEquation,equation,fun x _ => derivative x⟩
  have zero : planeEquation z = 0 := Classical.byContradiction fun ne => here ⟨hz,Or.inr ne⟩
  have neg : (z 0).im < 0 :=
    lt_of_le_of_ne (not_lt.mp fun pos => here ⟨hz,Or.inl pos⟩) (first_coordinate_not_real hz zero)
  let r (x : Space 2) := x 0
  refine ⟨lower,inter_subset_left,lower_open,⟨hz,Or.inl neg⟩,r,
    ⟨by unfold r; fun_prop,fun x hx => ?_,fun _ hx h => (off_lower hx h).elim⟩,?_⟩
  · have a : x ∈ annuli := connectedComponentIn_subset _ _ hx.1
    have nonzero : r x ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) (a 0).1)
    exact iff_of_false nonzero (off_lower hx)
  let e := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0
  intro x _
  have h : HasFDerivAt r e x := e.hasFDerivAt
  rw [h.fderiv]
  intro zero
  have a := DFunLike.congr_fun zero 1
  norm_num [e] at a

def weight (z : Space 2) := ((max (z 0).im 0 : ℝ) : ℂ)
def g (z : Space 2) := weight z * planeEquation z

lemma weight_continuous : Continuous weight := by unfold weight; fun_prop
lemma g_continuous : Continuous g := weight_continuous.mul plane_holomorphic.continuous

lemma extra_zero : ∃ z ∈ U \ M, g z = 0 := by
  refine ⟨1,⟨mem_connectedComponentIn (unit_pair fun _ => norm_one),?_⟩,?_⟩
  · intro h
    simpa using h.2.1
  simp [g,weight]

-- On a small enough neighborhood the weight is positive. Exercise
-- 4.6.4 expresses every other reduced equation as the plane equation
-- times a unit. Dividing that unit by the weight extends r/g across M.
lemma local_unit {z} (hm : z ∈ M) {V : Set (Space 2)} (op : IsOpen V) (hz : z ∈ V)
    {r} (d : ReducedEquation V M r) :
    ∃ W ⊆ V ∩ U, IsOpen W ∧ z ∈ W ∧ ∃ v : Space 2 → ℂ,
      ContinuousOn v W ∧ (∀ x ∈ W, v x ≠ 0) ∧ EqOn r (fun x => g x * v x) W := by
  let W := (V ∩ U) ∩ {x | 0 < (x 0).im}
  have wo : IsOpen W := (op.inter domain.1.1).inter (isOpen_lt continuous_const continuous_imag)
  have sub : W ⊆ upper := fun _ h => ⟨h.1.2,Or.inl h.2⟩
  obtain ⟨u,du,unitNonzero,e⟩ := exercise_4_6_4 wo
    (restrict_equation d (inter_subset_left.trans inter_subset_left))
    (restrict_equation equation sub)
  have weightNonzero (x) (hx : x ∈ W) : weight x ≠ 0 :=
    ofReal_ne_zero.mpr ((lt_of_lt_of_le hx.2 (le_max_left _ _)).ne')
  refine ⟨W,inter_subset_left,wo,⟨⟨hz,hm.1⟩,hm.2.1⟩,fun x => u x / weight x,
    du.continuousOn.div weight_continuous.continuousOn weightNonzero,
    fun x hx => div_ne_zero (unitNonzero x hx) (weightNonzero x hx),fun x hx => ?_⟩
  dsimp only [g]
  rw [e hx,mul_comm (weight x),mul_assoc,mul_div_cancel₀ _ (weightNonzero x hx)]

-- The two first-coordinate arcs run from 1 to −1. Meanwhile the
-- second coordinate makes one full turn for each fixed arc parameter.
def arc (up : Bool) (t : ℝ) : ℂ :=
  let z := exp ((t * π : ℝ) * I)
  ⟨z.re,if up then |z.im| else -|z.im|⟩

lemma arc_norm (up t) : ‖arc up t‖ = 1 := by
  let z := exp ((t * π : ℝ) * I)
  have a : ‖z‖ = 1 := by simp [z,norm_exp]
  have b := congrArg (fun r : ℝ => r ^ 2) a
  rw [Complex.sq_norm,normSq_apply,← pow_two z.im] at b
  have c : ‖arc up t‖ ^ 2 = 1 ^ 2 := by
    rw [Complex.sq_norm,normSq_apply,← pow_two (arc up t).im]
    cases up <;> simp only [arc,Bool.false_eq_true,↓reduceIte,neg_sq,sq_abs] <;> exact b
  nlinarith [norm_nonneg (arc up t)]

def turn (s : ℝ) := exp (s * (2 * π * I))
def path (up : Bool) (p : ℝ × ℝ) : Space 2 := ![arc up p.1,turn p.2]

lemma path_continuous (up) : Continuous (path up) := by
  apply continuous_pi
  intro i
  fin_cases i
  · have h : Continuous (fun p : ℝ × ℝ => (arc up p.1).re + (arc up p.1).im * I) := by
      cases up <;> simp [arc] <;> fun_prop
    simpa [path] using h
  simp [path,turn]
  fun_prop

lemma path_mem (up p) : path up p ∈ U := by
  have start : (1 : Space 2) ∈ range (path up) := by
    refine ⟨(0,0),?_⟩
    funext i
    fin_cases i <;> simp [path,arc,turn]
    apply Complex.ext <;> simp
  have sub : range (path up) ⊆ annuli := by
    rintro _ ⟨p,rfl⟩
    apply unit_pair
    intro i
    fin_cases i <;> simp [path,arc_norm,turn,norm_exp]
  exact (isPreconnected_range (path_continuous up)).subset_connectedComponentIn start sub
    (mem_range_self p)

lemma path_upper (p) : path true p ∈ upper := by
  refine ⟨path_mem true p,or_iff_not_imp_right.mpr ?_⟩
  intro h
  have ne := first_coordinate_not_real (path_mem true p) (Classical.byContradiction h)
  exact lt_of_le_of_ne (by simp [path,arc,abs_nonneg]) ne.symm

lemma path_lower (p) : path false p ∈ lower := by
  refine ⟨path_mem false p,or_iff_not_imp_right.mpr ?_⟩
  intro h
  have ne := first_coordinate_not_real (path_mem false p) (Classical.byContradiction h)
  exact lt_of_le_of_ne (by simp [path,arc,abs_nonneg]) ne

lemma path_start (up s) : path up (0,s) = ![1,turn s] := by
  funext i
  fin_cases i <;> simp [path,arc]
  apply Complex.ext <;> simp

lemma path_finish (up s) : path up (1,s) = ![-1,turn s] := by
  funext i
  fin_cases i <;> simp [path,arc,exp_pi_mul_I]
  apply Complex.ext <;> simp

lemma periodic (up t) : path up (t,1) = path up (t,0) := by
  simp [path,turn,exp_two_pi_mul_I]

lemma turn_unit (s) : ‖turn s‖ = 1 := by simp [turn,norm_exp]
lemma turn_continuous : Continuous turn := by unfold turn; fun_prop

lemma constant_period {L : ℝ → ℂ} (c : Continuous L) (exp_one : ∀ t, exp (L t) = 1)
    (s t : ℝ) : L s = L t :=
  isCoveringMap_exp.const_of_comp c (fun a b => Subtype.ext
    ((exp_one a).trans (exp_one b).symm)) s t

-- The change of a continuous logarithm in one turn is a continuous
-- integral multiple of 2πi, hence constant in the arc parameter.
-- But w has change 2πi, and log(2 − w) + πi is periodic for w − 2.
lemma winding (L : ℝ × ℝ → ℂ) (c : Continuous L)
    (period : ∀ t : ℝ, exp (L (t,1)) = exp (L (t,0)))
    (initial : ∀ s, exp (L (0,s)) = turn s)
    (final : ∀ s, exp (L (1,s)) = turn s - 2) : False := by
  have periodConstant := constant_period (L := fun t => L (t,1) - L (t,0)) (by fun_prop) (by
    intro t
    rw [exp_sub,period,div_self (exp_ne_zero _)]) 1 0
  have windingOne := constant_period (L := fun s => L (0,s) - s * (2 * π * I)) (by fun_prop) (by
    intro s
    rw [exp_sub,initial]
    exact div_self (exp_ne_zero _)) 1 0
  let branch (s) := log (2 - turn s) + π * I
  have slit (s) : 2 - turn s ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    left
    rw [sub_re,show (2 : ℂ).re = 2 by norm_num]
    linarith [re_le_norm (turn s),turn_unit s]
  have branchContinuous : Continuous branch :=
    ((continuous_const.sub turn_continuous).clog slit).add continuous_const
  have branchValue (s) : exp (branch s) = turn s - 2 := by
    unfold branch
    rw [exp_add,exp_pi_mul_I,exp_log (slitPlane_ne_zero (slit s))]
    ring
  have windingZero := constant_period (L := fun s => L (1,s) - branch s) (by fun_prop) (by
    intro s
    rw [exp_sub,final,← branchValue,div_self (exp_ne_zero _)]) 1 0
  have branchPeriodic : branch 1 = branch 0 := by simp [branch,turn,exp_two_pi_mul_I]
  rw [branchPeriodic] at windingZero
  simp only [ofReal_one,one_mul,ofReal_zero,zero_mul,sub_zero] at windingOne
  have impossible : (2 : ℂ) * π * I = 0 := by
    linear_combination windingZero - periodConstant - windingOne
  exact (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    impossible

-- If F defined M, write F = (z + w − 1)q on the upper patch.
-- Compare F on the lower semicircle with q on the upper one. Their
-- quotient stays nonzero and equals z + w − 1 at the common endpoints.
lemma nonprincipal : ¬ ∃ F, ReducedEquation U M F := by
  rintro ⟨F,globalEquation⟩
  obtain ⟨q,dq,quotientNonzero,factorization⟩ := exercise_4_6_4 upper_open
    (restrict_equation globalEquation inter_subset_left) equation
  let R (p) := F (path false p) / q (path true p)
  have cont : Continuous R :=
    (globalEquation.1.continuousOn.comp_continuous (path_continuous false)
      (fun p => path_mem false p)).div
      (dq.continuousOn.comp_continuous (path_continuous true) path_upper)
      (fun p => quotientNonzero _ (path_upper p))
  have ne (p) : R p ≠ 0 := div_ne_zero
    (fun zero => off_lower (path_lower p) ((globalEquation.2.1 _ (path_mem false p)).mp zero))
    (quotientNonzero _ (path_upper p))
  have simplyConnected : IsSimplyConnected (univ : Set (ℝ × ℝ)) := by
    haveI := (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)).contractibleSpace univ_nonempty
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨L,c,e⟩ := exists_continuousOn_eqOn_exp_comp simplyConnected isOpen_univ cont.continuousOn
    (by rintro ⟨p,_,zero⟩; exact ne p zero)
  have value (p) : exp (L p) = R p := e (mem_univ p)
  have endpoint (p) (same : path false p = path true p) : exp (L p) = planeEquation (path true p) := by
    rw [value]
    unfold R
    rw [same,factorization (path_upper p),
      mul_div_cancel_right₀ _ (quotientNonzero _ (path_upper p))]
  apply winding L (continuousOn_univ.mp c)
  · intro t
    simp only [value,R,periodic]
  · intro s
    rw [endpoint _ (by rw [path_start,path_start]),path_start]
    simp [planeEquation]
  intro s
  rw [endpoint _ (by rw [path_finish,path_finish]),path_finish]
  simp [planeEquation]
  ring

lemma nonempty : M.Nonempty := by
  by_contra empty
  apply nonprincipal
  exact ⟨fun _ => 1,differentiableOn_const _,fun z _ =>
    iff_of_false one_ne_zero (fun hz => empty ⟨z,hz⟩),fun z _ hz => (empty ⟨z,hz⟩).elim⟩

end AnnularDivisor

open AnnularDivisor in
/-- Exercise 4.6.5, p. 155, lines 36–43. Even with first vanishing,
local continuous units r/g near every point of a smooth hypersurface
do not guarantee a global reduced holomorphic equation. -/
theorem exercise_4_6_5_counterexample :
    ∃ (U M : Set (Space 2)) (domain : Chapter00.p006_l08 U) (g : Space 2 → ℂ),
      Subsingleton (Dolbeault domain.1 0 1) ∧ M ⊆ U ∧ M.Nonempty ∧
      (∀ z ∈ U, ∃ V ⊆ U, IsOpen V ∧ z ∈ V ∧
        ∃ r, ReducedEquation V M r ∧ ∀ x ∈ V, fderiv ℂ r x ≠ 0) ∧
      ContinuousOn g U ∧ (∃ z ∈ U \ M, g z = 0) ∧
      (∀ z ∈ M, ∀ V, IsOpen V → z ∈ V → ∀ r, ReducedEquation V M r →
        ∃ W ⊆ V ∩ U, IsOpen W ∧ z ∈ W ∧ ∃ v : Space 2 → ℂ,
          ContinuousOn v W ∧ (∀ x ∈ W, v x ≠ 0) ∧ EqOn r (fun x => g x * v x) W) ∧
      ¬ ∃ F, ReducedEquation U M F :=
  ⟨U,M,domain.1,g,p139_l42 domain 0 1 le_rfl,fun _ h => h.1,nonempty,
    local_equations,g_continuous.continuousOn,extra_zero,
    fun _ hm _ op hz _ d => local_unit hm op hz d,
    nonprincipal⟩
abbrev LocalUnitRatiosNeedNotGiveGlobalEquation := exercise_4_6_5_counterexample

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04

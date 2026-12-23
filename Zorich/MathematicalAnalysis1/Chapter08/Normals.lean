import Zorich.MathematicalAnalysis1.Chapter08.Charts
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric Module Real Asymptotics
open scoped RealInnerProductSpace ContDiff
variable {n k : ℕ}

-- 560:43-561:6 Under global noncriticality a nonempty compact zero level is impossible in dimension greater than one: the extrema on an enclosing ball straddle zero on its sphere.
theorem exercise_8_7_4_global (F : Point n → ℝ) (dim : 1<Module.rank ℝ (Point n)) (h : Continuous F) (d : ∀ x, fderiv ℝ F x ≠ 0)
    (c : IsCompact {x | F x=0}) : ¬ ({x | F x=0} : Set (Point n)).Nonempty := by
  rintro ⟨x,hx⟩; obtain ⟨r,o,s⟩ := c.isBounded.subset_ball_lt 0 x
  have b : x∈closedBall x r := mem_closedBall_self o.le
  obtain ⟨y,hy,m⟩ := (isCompact_closedBall x r).exists_isMinOn ⟨x,b⟩ h.continuousOn
  obtain ⟨z,hz,M⟩ := (isCompact_closedBall x r).exists_isMaxOn ⟨x,b⟩ h.continuousOn
  have l : y∈sphere x r := le_antisymm (mem_closedBall.mp hy) (not_lt.mp (fun t => d y
    (m.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr t)) ball_subset_closedBall)).fderiv_eq_zero))
  have u : z∈sphere x r := le_antisymm (mem_closedBall.mp hz) (not_lt.mp (fun t => d z
    (M.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr t)) ball_subset_closedBall)).fderiv_eq_zero))
  have e : F x=0 := hx
  obtain ⟨w,t,a⟩ := (isPreconnected_sphere dim x r).intermediate_value l u h.continuousOn (show 0∈Icc (F y) (F z) by rw [← e];exact ⟨m b,M b⟩)
  exact (mem_ball.mp (s a)).ne (mem_sphere.mp t)

-- 560:43-561:6 On the line global noncriticality forces singleton nonempty levels by Rolle.
theorem exercise_8_7_4_line (F : ℝ → ℝ) (c : Continuous F) (h : ∀ x, deriv F x ≠ 0) : Function.Injective F := by
  have t (x y : ℝ) (a : x<y) (k : F x=F y) : False := by
    obtain ⟨w,_,e⟩ := exists_deriv_eq_zero a c.continuousOn k;exact h w e
  intro x y e;exact le_antisymm (not_lt.mp (fun a => t y x a e.symm)) (not_lt.mp (fun a => t x y a e))

-- 561:7-8 A singleton translates bijectively to a regular zero level of u↦u−(x+tη).
theorem exercise_8_7_4_a (x t η : ℝ) : BijOn (fun z => z+t*η) {x} {x+t*η} ∧
    HasDerivAt (fun z => z-(x+t*η)) 1 (x+t*η) ∧ {z | z-(x+t*η)=0}={x+t*η} := by
  refine ⟨⟨by simp [MapsTo],Set.injOn_singleton _ _,by simp [SurjOn]⟩,(hasDerivAt_id' _).sub_const _,?_⟩;ext;simp [sub_eq_zero]

-- 561:9-10 A metric neighborhood consists of points strictly within δ of some base point.
def p561_l09 (S : Set (Point n)) (δ : ℝ) := {z | ∃ x∈S, dist z x < δ}

-- 561:11-17 For F(x,y)=exp x the zero locus is empty and compact, the x derivative is positive, but positive levels are unbounded lines.
theorem exercise_8_7_4_b_obstruction : (∀ x : ℝ, exp x ≠ 0 ∧ HasDerivAt exp (exp x) x) ∧ IsCompact {p : ℝ × ℝ | exp p.1=0} ∧
    ∀ t : ℝ, 0<t → ¬IsCompact {p : ℝ × ℝ | exp p.1=t} := by
  refine ⟨fun x => ⟨(exp_pos x).ne',hasDerivAt_exp x⟩,by simp [exp_ne_zero],?_⟩
  intro t a k; obtain ⟨r,h⟩ := k.isBounded.subset_ball (0,0)
  have b := mem_ball.mp (h (show (log t,|r|+1)∈{p : ℝ × ℝ | exp p.1=t} from exp_log a))
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at b;dsimp at b;nlinarith [le_abs_self (|r|+1-0),le_abs_self r,b.2]

-- 561:11-17 The level t near a nonempty regular line level is a singleton and its offset from gradient translation is O(t).
theorem exercise_8_7_4_b_corrected (F : ℝ → ℝ) (c : ContDiff ℝ 1 F) (h : ∀ x, deriv F x ≠ 0) (x : ℝ) (a : F x=0) :
    ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 0, {y | F y=t}={g t}) ∧ (fun t => x+t*deriv F x-g t) =O[𝓝 0] (fun t => t) := by
  have d := (c.contDiffAt (x:=x)).hasStrictDerivAt one_ne_zero
  let g := d.localInverse F (deriv F x) x (h x)
  have r : ∀ᶠ t in 𝓝 0, F (g t)=t := by rw [← a];exact d.eventually_right_inverse (h x)
  have e : g 0=x := exercise_8_7_4_line F c.continuous h (r.self_of_nhds.trans a.symm)
  refine ⟨g,r.mono (fun t k => Set.ext fun y => ?_),?_⟩
  · change F y=t ↔ y=g t;exact ⟨fun q => exercise_8_7_4_line F c.continuous h (q.trans k.symm),fun q => q.symm ▸ k⟩
  · have q : DifferentiableAt ℝ g 0 := by rw [← a];exact (d.to_localInverse (h x)).hasDerivAt.differentiableAt
    have j : DifferentiableAt ℝ (fun t => x+t*deriv F x-g t) 0 := by fun_prop
    simpa [e] using j.isBigO_sub

-- 561:18-28 Normalize the nonzero line gradient. The leaves are translated points and distinct times produce disjoint leaves.
theorem exercise_8_7_4_c (x η t s : ℝ) (h : η≠0) (u : t≠s) : abs (η / |η|) = 1 ∧ Disjoint ({x+t*(η/|η|)} : Set ℝ) {x+s*(η/|η|)} := by
  have d : η/|η| ≠ 0 := div_ne_zero h (abs_ne_zero.mpr h)
  exact ⟨by rw [abs_div,abs_abs,div_self (abs_ne_zero.mpr h)],by simp [mul_left_inj' d,u]⟩

-- 561:29-34 Signed distance with either unit orientation parametrizes the open tube around the point with affine inverse.
theorem exercise_8_7_4_d (x v δ : ℝ) (h : |v|=1) : BijOn (fun t => x+t*v) (Ioo (-δ) δ) (ball x δ) := by
  have k : v≠0 := by intro e;simp [e] at h
  refine ⟨fun t ht => ?_,fun t _ s _ e => mul_right_cancel₀ k (add_left_cancel e),fun y hy => ⟨(y-x)/v,?_,?_⟩⟩
  · simpa [mem_ball,Real.dist_eq,abs_mul,h,abs_lt] using ht
  · apply abs_lt.mp; rw [abs_div,h,div_one]; simpa [mem_ball,Real.dist_eq] using hy
  · dsimp only; rw [div_mul_cancel₀ _ k];ring

-- 561:35-38 For F=id, S={0}, −t lies at distance |t| but is not on the +t leaf when t≠0.
theorem exercise_8_7_4_e_obstruction (t : ℝ) (h : t≠0) : HasDerivAt (fun x : ℝ => x) 1 0 ∧ IsCompact ({0}:Set ℝ) ∧ dist (-t) 0=|t| ∧ -t∉({t}:Set ℝ) := by
  exact ⟨hasDerivAt_id' _,isCompact_singleton,by simp [Real.dist_eq],by simp only [mem_singleton_iff];intro e;apply h;linarith⟩

-- 561:35-38 A singleton base is nearest and the locus consists of the union of the two signed translates.
theorem exercise_8_7_4_e_corrected (x v t : ℝ) (h : |v|=1) : IsMinOn (fun y => dist (x+t*v) y) {x} x ∧
    {y | dist y x=|t|} = {x+t*v,x-t*v} := by
  refine ⟨fun y e => by simp [show y=x from e],?_⟩; ext y
  have u : |t|=|t*v| := by rw [abs_mul,h,mul_one]
  simp only [mem_setOf_eq,Real.dist_eq,u,abs_eq_abs,mem_insert_iff,mem_singleton_iff];constructor <;> rintro (e|e) <;> first | left;linarith | right;linarith

-- 561:39-43 Every feasible velocity at a distance extremum is perpendicular to p−x. Squaring handles p=x.
theorem exercise_8_7_5_a (p x v : Point n) (S : Set (Point n)) (h : IsLocalExtrOn (fun y => ‖p-y‖) S x)
    (γ : ℝ → Point n) (a : γ 0=x) (b : HasDerivAt γ v 0) (s : ∀ᶠ t in 𝓝 0, γ t∈S) : ⟪p-x,v⟫=0 := by
  subst x
  have k : Tendsto γ (𝓝 0) (𝓝[S] (γ 0)) := tendsto_nhdsWithin_iff.mpr ⟨b.continuousAt,s⟩
  have e : IsLocalExtr (fun t => ‖p-γ t‖^2) 0 := by
    rcases h with h|h
    · left;exact (k.eventually h).mono fun _ t => pow_le_pow_left₀ (norm_nonneg _) t 2
    · right;exact (k.eventually h).mono fun _ t => pow_le_pow_left₀ (norm_nonneg _) t 2
  have u := e.hasDerivAt_eq_zero (b.const_sub p).norm_sq; simpa using u

-- 561:44-46 In an orthonormal tangent frame a singular distance Hessian I−tA requires one of k reciprocal principal curvatures.
theorem exercise_8_7_5_b (A : Point k →ₗ[ℝ] Point k) (h : A.IsSymmetric) : ∃ r : Fin k → ℝ,
    ∀ (t : ℝ) (v : Point k), v≠0 → v-t • A v=0 → ∃ i, t=r i := by
  have d : finrank ℝ (Point k)=k := by simp [Point]
  refine ⟨fun i => (h.eigenvalues d i)⁻¹,fun t v u e => ?_⟩
  have z : t≠0 := by intro a;simp [a,u] at e
  have a : A v=t⁻¹ • v := by conv_rhs => rw [sub_eq_zero.mp e,inv_smul_smul₀ z]
  have b : Module.End.HasEigenvector A t⁻¹ v := ⟨Module.End.mem_eigenspace_iff.mpr a,u⟩
  obtain ⟨i,q⟩ := h.exists_eigenvalues_eq d (Module.End.hasEigenvalue_of_hasEigenvector b)
  have e : h.eigenvalues d i = t⁻¹ := by exact_mod_cast q
  exact ⟨i,by dsimp only; rw [e,inv_inv]⟩

-- Keep the distance itself in the critical-point test. Squaring is only
-- used to compute its first and second derivatives.
def chartDistance (F : Point k → Point n) (p : Point n) (z : Point k) := ‖p - F z‖

def degenerateDistance (F : Point k → Point n) (p : Point n) (x : Point k) : Prop :=
  let d := chartDistance F p
  ContDiffAt ℝ 2 d x ∧ fderiv ℝ d x = 0 ∧ (p515_l51 d x).det = 0

section Distance
variable {F : Point k → Point n} {p : Point n} {x : Point k}

-- Relate the Cartesian matrix of §8.5 to the bilinear second derivative.
theorem singularHessian_iff {d : Point k → ℝ} (smooth : ContDiffAt ℝ 2 d x) :
    (p515_l51 d x).det = 0 ↔
      ∃ v : Point k, v ≠ 0 ∧ ∀ w, fderiv ℝ (fderiv ℝ d) x v w = 0 := by
  let H := fderiv ℝ (fderiv ℝ d) x
  let M := p515_l51 d x
  have second := (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have entry (i j) : M i j = H (p447_l32 i) (p447_l32 j) := by
    have partialEq : partialAt d j =ᶠ[𝓝 x] fun y => fderiv ℝ d y (p447_l32 j) := by
      filter_upwards [smooth.eventually (by simp)] with y hy
      exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt _).lineDeriv
    have derivative := second.hasFDerivAt.clm_apply (hasFDerivAt_const (p447_l32 j) x)
    have value := (partialEq.lineDeriv_eq (𝕜 := ℝ) (v := p447_l32 i)).trans
      (derivative.hasLineDerivAt _).lineDeriv
    simpa [M, p515_l51, p477_l45, partialAt, definition_8_2_2, H] using value
  let read := EuclideanSpace.equiv (Fin k) ℝ
  have row (v : Point k) (j) : Matrix.vecMul (read v) M j = H v (p447_l32 j) := by
    calc
      _ = ∑ i, v i * H (p447_l32 i) (p447_l32 j) := by
        simp only [Matrix.vecMul, dotProduct, entry]
        rfl
      _ = H (∑ i, v i • p447_l32 i) (p447_l32 j) := by simp
      _ = _ := by rw [p447_l39]
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  constructor
  · rintro ⟨u, nonzero, kernel⟩
    obtain ⟨v, rfl⟩ := read.surjective u
    refine ⟨v, fun zero => nonzero (by rw [zero, map_zero]), ?_⟩
    intro w
    have basis (j) : H v (p447_l32 j) = 0 := (row v j).symm.trans (congrFun kernel j)
    change H v w = 0
    rw [← p447_l39 w, map_sum]
    simp only [map_smul, basis, smul_zero, Finset.sum_const_zero]
  · rintro ⟨v, nonzero, kernel⟩
    refine ⟨read v, fun zero => nonzero (read.injective (zero.trans read.map_zero.symm)), ?_⟩
    funext j
    exact (row v j).trans (kernel _)

private theorem distanceFirst (smooth : DifferentiableAt ℝ F x)
    (regular : DifferentiableAt ℝ (chartDistance F p) x) (v : Point k) :
    chartDistance F p x * fderiv ℝ (chartDistance F p) x v =
      ⟪F x - p, fderiv ℝ F x v⟫ := by
  let d := chartDistance F p
  have equal : d * d = fun z => ‖F z - p‖ ^ 2 := by
    funext z
    simp only [Pi.mul_apply, d, chartDistance, pow_two, norm_sub_rev p]
  have left := regular.hasFDerivAt.mul regular.hasFDerivAt
  have right := (smooth.hasFDerivAt.sub_const p).norm_sq
  have comparison := left.unique (right.congr_of_eventuallyEq
    (Eventually.of_forall fun z => congrFun equal z))
  have value := DFunLike.congr_fun comparison v
  simp [two_smul ℕ] at value
  rw [inner_sub_left]
  linarith

private theorem distanceSecond (smooth : ContDiffAt ℝ 2 F x)
    (regular : ContDiffAt ℝ 2 (chartDistance F p) x)
    (critical : fderiv ℝ (chartDistance F p) x = 0) (v w : Point k) :
    chartDistance F p x * fderiv ℝ (fderiv ℝ (chartDistance F p)) x v w =
      ⟪F x - p, fderiv ℝ (fderiv ℝ F) x v w⟫ + ⟪fderiv ℝ F x v, fderiv ℝ F x w⟫ := by
  let d := chartDistance F p
  have near : (d * (fun z => fderiv ℝ d z w)) =ᶠ[𝓝 x]
      fun z => ⟪F z - p, fderiv ℝ F z w⟫ := by
    filter_upwards [smooth.eventually (by simp), regular.eventually (by simp)] with z hz hd
    exact distanceFirst (hz.differentiableAt (by norm_num)) (hd.differentiableAt (by norm_num)) w
  have fixed := hasFDerivAt_const (𝕜 := ℝ) w x
  have secondD := (regular.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have secondF := (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have left := (regular.differentiableAt (by norm_num)).hasFDerivAt.mul
    (secondD.hasFDerivAt.clm_apply fixed)
  have right := ((smooth.differentiableAt (by norm_num)).hasFDerivAt.sub_const p).inner ℝ
    (secondF.hasFDerivAt.clm_apply fixed)
  have comparison := left.unique (right.congr_of_eventuallyEq near)
  have value := DFunLike.congr_fun comparison v
  simpa [critical, fderivInnerCLM_apply] using value

-- Orthogonalize the tangent frame, keeping the original parameters in the
-- Hessian. The map L converts orthonormal-frame vectors to parameter vectors.
private theorem tangentFrame (rank : p523_l10 F x = k) :
    ∃ L : Point k ≃L[ℝ] Point k, ∀ v w, ⟪fderiv ℝ F x (L v), fderiv ℝ F x (L w)⟫ = ⟪v, w⟫ := by
  let D := fderiv ℝ F x
  change finrank ℝ D.range = k at rank
  have count := D.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ D.range + finrank ℝ D.ker = finrank ℝ (Point k) at count
  rw [rank, p447_l36] at count
  have trivial : finrank ℝ D.ker = 0 := by omega
  have injective := (LinearMap.ker_eq_bot (f := D.toLinearMap)).mp
    (Submodule.finrank_eq_zero.mp trivial)
  let coordinates := LinearEquiv.ofInjective D.toLinearMap injective
  let frame : Point k ≃ₗᵢ[ℝ] D.range :=
    ((stdOrthonormalBasis ℝ D.range).reindex (finCongr rank)).repr.symm
  let L := (frame.toLinearEquiv.trans coordinates.symm).toContinuousLinearEquiv
  have represented (v) : D (L v) = (frame v).val :=
    congrArg Subtype.val (coordinates.apply_symm_apply (frame v))
  refine ⟨L, fun v w => ?_⟩
  change ⟪D (L v), D (L w)⟫ = _
  rw [represented, represented]
  exact frame.inner_map_map v w

private theorem normalShape (smooth : ContDiffAt ℝ 2 F x) (normal : Point n)
    (L : Point k ≃L[ℝ] Point k) :
    ∃ A : Point k →ₗ[ℝ] Point k, A.IsSymmetric ∧
      ∀ v w, ⟪A v, w⟫ = ⟪normal, fderiv ℝ (fderiv ℝ F) x (L v) (L w)⟫ := by
  let B := fderiv ℝ (fderiv ℝ F) x
  let form := fun v => ((innerSL ℝ normal).comp (B (L v))).comp L.toContinuousLinearMap
  let dual := InnerProductSpace.toDual ℝ (Point k)
  let A : Point k →ₗ[ℝ] Point k :=
    { toFun := fun v => dual.symm (form v)
      map_add' := by
        intro v w
        rw [← map_add]
        congr 1
        ext u
        simp [form]
      map_smul' := by
        intro r v
        simp [form] }
  have represents (v w) : ⟪A v, w⟫ = ⟪normal, B (L v) (L w)⟫ :=
    InnerProductSpace.toDual_symm_apply (y := form v) (x := w)
  refine ⟨A, ?_, represents⟩
  intro v w
  rw [real_inner_comm (A w) v, represents, represents]
  exact congrArg (fun u => ⟪normal, u⟫) (smooth.isSymmSndFDerivAt (by simp) (L v) (L w))

-- §8.7 Exercise 5(b), 561:44–46. Supplied proof in an arbitrary regular
-- C² parametrization. A single shape operator controls the entire normal line.
theorem exercise_8_7_5_b_hessian (smooth : ContDiffAt ℝ 2 F x) (rank : p523_l10 F x = k)
    (normal : Point n) (unit : ‖normal‖ = 1) (perpendicular : ∀ v, ⟪normal, fderiv ℝ F x v⟫ = 0) :
    ∃ A : Point k →ₗ[ℝ] Point k, A.IsSymmetric ∧
      (∀ t : ℝ, degenerateDistance F (F x + t • normal) x ↔
        ∃ v, v ≠ 0 ∧ v - t • A v = 0) ∧
      ∃ radii : Fin k → ℝ, ∀ t : ℝ, degenerateDistance F (F x + t • normal) x →
        ∃ i, t = radii i := by
  obtain ⟨L, frame⟩ := tangentFrame rank
  obtain ⟨A, symmetric, represents⟩ := normalShape smooth normal L
  have criterion (t : ℝ) : degenerateDistance F (F x + t • normal) x ↔
      ∃ v, v ≠ 0 ∧ v - t • A v = 0 := by
    let p := F x + t • normal
    let d := chartDistance F p
    have displacement : F x - p = (-t) • normal := by simp [p]
    -- Differentiate d · Dd = ⟪F − p, DF⟫. At a critical point the product
    -- term involving Dd drops out. No division at zero is needed.
    have formula (regular : ContDiffAt ℝ 2 d x) (critical : fderiv ℝ d x = 0) (v w) :
        d x * fderiv ℝ (fderiv ℝ d) x (L v) (L w) = ⟪v - t • A v, w⟫ := by
      have second := distanceSecond smooth regular critical (L v) (L w)
      rw [displacement, real_inner_smul_left, frame, ← represents] at second
      rw [inner_sub_left, real_inner_smul_left, second]
      ring
    constructor
    · rintro ⟨regular, critical, singular⟩
      obtain ⟨u, nonzero, kernel⟩ := (singularHessian_iff regular).mp singular
      obtain ⟨v, rfl⟩ := L.surjective u
      refine ⟨v, fun zero => nonzero (by rw [zero, map_zero]), ?_⟩
      have vanishes (w) : ⟪v - t • A v, w⟫ = 0 := by
        rw [← formula regular critical, kernel, mul_zero]
      exact inner_self_eq_zero.mp (vanishes _)
    · rintro ⟨v, nonzero, kernel⟩
      have away : t ≠ 0 := by
        intro zero
        apply nonzero
        simpa [zero] using kernel
      have length : d x = |t| := by simp [d, chartDistance, p, norm_smul, unit]
      have positive : d x ≠ 0 := by rw [length]; exact abs_ne_zero.mpr away
      have offset : p - F x ≠ 0 := norm_ne_zero_iff.mp positive
      have regular : ContDiffAt ℝ 2 d x :=
        ((contDiffAt_const (c := p)).sub smooth).norm ℝ offset
      have critical : fderiv ℝ d x = 0 := by
        apply ContinuousLinearMap.ext
        intro u
        have first := distanceFirst (smooth.differentiableAt (by norm_num))
          (regular.differentiableAt (by norm_num)) u
        rw [displacement, real_inner_smul_left, perpendicular, mul_zero] at first
        exact (mul_eq_zero.mp first).resolve_left positive
      refine ⟨regular, critical, (singularHessian_iff regular).mpr
        ⟨L v, fun zero => nonzero (L.injective (zero.trans L.map_zero.symm)), ?_⟩⟩
      intro u
      obtain ⟨w, rfl⟩ := L.surjective u
      have second := formula regular critical v w
      rw [kernel, inner_zero_left] at second
      exact (mul_eq_zero.mp second).resolve_left positive
  obtain ⟨radii, bound⟩ := exercise_8_7_5_b A symmetric
  refine ⟨A, symmetric, criterion, radii, fun t degenerate => ?_⟩
  obtain ⟨v, nonzero, kernel⟩ := (criterion t).mp degenerate
  exact bound t v nonzero kernel

abbrev DistanceHessianOnNormal := @exercise_8_7_5_b_hessian

end Distance

-- 561:47-49 For a unit-speed plane curve the second variation vanishes at signed radius 1/κ only; zero curvature gives no finite focal point.
theorem exercise_8_7_5_c (κ t : ℝ) : 1-t*κ=0 ↔ κ≠0 ∧ t=1/κ := by
  constructor
  · intro h; have z : κ≠0 := by intro e;simp [e] at h
    exact ⟨z,(eq_div_iff z).mpr (by linarith)⟩
  · rintro ⟨z,rfl⟩; rw [div_mul_cancel₀ _ z,sub_self]

abbrev CompactRegularLevelObstruction := @exercise_8_7_4_global
abbrev RegularLineLevel := @exercise_8_7_4_line
abbrev NormalTranslation := @exercise_8_7_4_a
abbrev StrictMetricTube := @p561_l09
abbrev EscapingExponentialLevels := @exercise_8_7_4_b_obstruction
abbrev NearbyLineLevels := @exercise_8_7_4_b_corrected
abbrev ParallelLineLeaves := @exercise_8_7_4_c
abbrev NormalCoordinatesLine := @exercise_8_7_4_d
abbrev MissingOppositeLeaf := @exercise_8_7_4_e_obstruction
abbrev UnsignedTubeLocus := @exercise_8_7_4_e_corrected
abbrev DistanceNormal := @exercise_8_7_5_a
abbrev FocalParameters := @exercise_8_7_5_b
abbrev CurvatureCenter := @exercise_8_7_5_c

end
end Zorich.MathematicalAnalysis1.Chapter08

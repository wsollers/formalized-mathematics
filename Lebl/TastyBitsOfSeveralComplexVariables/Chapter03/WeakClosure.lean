import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.GlobalDefiner
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Traces
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Support
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Weak compatibility of the Hartogs–Bochner data (p. 128)

Lebl states the theorem without proof. For the C¹ case in the footnote
we supply a proof by regularizing the data of the compact support
problem of §4.2. This is a forward use of Theorem 4.2.1. Its proof
depends on plane integrals and has no dependence on the present claim.

Start with a C¹ representative F of the trace. Extend ∂̄F by zero
outside the domain. Its coefficients need not even be continuous.
We prove their compatibility against smooth compactly supported test
functions, then convolve with a smooth kernel before applying §4.2.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.HartogsBochner
open Chapter01 Chapter02 Chapter04 Complex Set Filter Metric MeasureTheory
open scoped Topology ContDiff Real Manifold Convolution
variable {n : ℕ} {U M : Set (Space n)} {p : Space n} {f F G : Space n → ℂ}
  {r : Space n → ℝ}

-- Combine the C¹ representatives into a single C¹ function. Away
-- from the closed hypersurface take zero as the local representative.
lemma ambientTrace (closed : IsClosed M) (cr : OnceDifferentiableCR M f) :
    ∃ F, ContDiff ℝ 1 F ∧ EqOn F f M := by
  classical
  have near (x : Space n) : ∃ V : Set (Space n), ∃ g : Space n → ℂ, IsOpen V ∧ x ∈ V ∧
      ContDiffOn ℝ 1 g V ∧ EqOn g f (M ∩ V) := by
    by_cases hx : x ∈ M
    · obtain ⟨g,⟨⟨V,mem,op,d⟩,agree⟩,_⟩ := cr.2 x hx
      obtain ⟨W,sub,o,h⟩ := _root_.mem_nhds_iff.mp agree
      exact ⟨V ∩ W,g,op.inter o,⟨mem_of_mem_nhds mem,h⟩,d.mono inter_subset_left,
        fun y hy => sub hy.2.2 hy.1⟩
    exact ⟨Mᶜ,0,closed.isOpen_compl,hx,contDiffOn_const,fun y hy => (hy.2 hy.1).elim⟩
  choose V g op mem regular agree using near
  obtain ⟨ρ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Space n) isClosed_univ V op
    (fun x _ => mem_iUnion.mpr ⟨x,mem x⟩)
  refine ⟨fun x => ∑ᶠ i, ρ i x • g i x,contDiff_iff_contDiffAt.mpr (fun x => ?_),?_⟩
  · exact ρ.contDiffAt_finsum (g := g) fun i hi =>
      (regular i).contDiffAt ((op i).mem_nhds (sub i hi))
  intro x hx
  change (∑ᶠ i, ρ i x • g i x) = _
  rw [← ρ.sum_finsupport_smul_eq_finsum x g]
  calc
    _ = ∑ i ∈ ρ.finsupport x, ρ i x • f x := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [agree i (show x ∈ M ∩ V i from
        ⟨hx,sub i ((ρ.mem_fintsupport_iff x i).mp (ρ.finsupport_subset_fintsupport x hi))⟩)]
    _ = f x := by rw [← Finset.sum_smul,ρ.sum_finsupport x (mem_univ _),one_smul]

lemma crTangent (cr : OnceDifferentiableCR M f) (d : ContDiff ℝ 1 F) (e : EqOn F f M)
    (level : DefiningFunction ∞ M p r) (v : Space n) (hv : v ∈ ComplexTangent r p) :
    p111_l11 F p (v,I • v) = 0 := by
  obtain ⟨g,⟨⟨V,near,_,dg⟩,agree⟩,eq⟩ := cr.2 _ level.1
  rw [p111_l13 level (w := (v,I • v)) ⟨hv.1,hv.2⟩ (d.differentiable one_ne_zero _)
    ((dg.contDiffAt near).differentiableAt_one)
    (agree.mono fun _ h m => (e m).trans (h m).symm)]
  exact eq _ level v hv

-- Remove the two real normal components of a coordinate vector by
-- the normalization on p. 64. The CR equations kill the remainder.
lemma barredProportional (cr : OnceDifferentiableCR M f) (d : ContDiff ℝ 1 F) (e : EqOn F f M)
    (level : DefiningFunction ∞ M p r) :
    ∃ q : ℂ, ∀ i, B i F p = q * B i (ofRealCLM ∘ r) p := by
  obtain ⟨w,normal,rotated,_⟩ := (p064_l103 level).2.2.2
  refine ⟨p111_l11 F p (w,I • w),fun i => ?_⟩
  let v := axis i 1
  let a := fderiv ℝ r p v
  let b := fderiv ℝ r p (I • v)
  let y := v - a • w + b • (I • w)
  have iy : I • y = I • v - a • (I • w) - b • w := by
    simp [y,smul_add,smul_comm I a,smul_comm I b,J_sq,sub_eq_add_neg]
  have tangent : y ∈ ComplexTangent r p := by
    constructor
    · simp [y,normal,rotated,a]
    rw [iy]
    simp [normal,rotated,b]
  have eq := crTangent cr d e level y tangent
  unfold p111_l11 at eq
  simp only [iy, y,map_add,map_sub,map_smul,Complex.real_smul] at eq
  have iv : axis i I = I • v := by ext j; simp [axis_eq,v,Pi.single_apply]
  have dr := (local_data level).1.differentiableAt (by simp)
  simp only [B,p132_l37,barred,p111_l11,iv,fderiv_comp _ ofRealCLM.differentiableAt dr,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,ofRealCLM_apply]
  change (_ + I * fderiv ℝ F p (I • v)) / 2 = _ * (((a:ℂ) + I * (b:ℂ)) / 2)
  linear_combination eq/2 - I_sq * fderiv ℝ F p (I • w) * (b:ℂ) / 2

lemma compactProduct {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {A C : Space n → 𝕜} (a : Continuous A) (c : Continuous C) (k : HasCompactSupport C) :
    Integrable (fun x => A x * C x) :=
  (a.mul c).integrable_of_hasCompactSupport k.mul_left

lemma byParts {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {A C : Space n → 𝕜} (a : ContDiff ℝ 1 A) (c : ContDiff ℝ 1 C) (k : HasCompactSupport C)
    (v : Space n) :
    (∫ x, A x * fderiv ℝ C x v) = - ∫ x, fderiv ℝ A x v * C x := by
  have first := (a.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  have second := (c.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (compactProduct first c.continuous k) (compactProduct a.continuous second ?_)
    (compactProduct a.continuous c.continuous k)
    (fun _ _ => a.differentiable one_ne_zero _) (fun _ _ => c.differentiable one_ne_zero _)
  exact (k.fderiv ℝ).comp_left (g := fun T : Space n →L[ℝ] 𝕜 => T v) rfl

lemma continuousBar (d : ContDiff ℝ 1 F) (i : Fin n) : Continuous (B i F) := by
  have c := d.continuous_fderiv one_ne_zero
  unfold B p132_l37 barred
  fun_prop

lemma barCompact (k : HasCompactSupport F) (i : Fin n) : HasCompactSupport (B i F) :=
  (k.fderiv ℝ).comp_left (g := fun T : Space n →L[ℝ] ℂ => (T (axis i 1) + I * T (axis i I))/2) (by simp)

lemma barredParts (a : ContDiff ℝ 1 F) (c : ContDiff ℝ 1 G) (k : HasCompactSupport G) (i : Fin n) :
    (∫ x, F x * B i G x) = - ∫ x, B i F x * G x := by
  have first (v : Space n) : Integrable (fun x => fderiv ℝ F x v * G x) :=
    compactProduct ((a.continuous_fderiv one_ne_zero).clm_apply continuous_const) c.continuous k
  have second (v : Space n) : Integrable (fun x => F x * fderiv ℝ G x v) :=
    compactProduct a.continuous ((c.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((k.fderiv ℝ).comp_left (g := fun T : Space n →L[ℝ] ℂ => T v) rfl)
  unfold B p132_l37 barred
  simp_rw [← mul_div_assoc,div_mul_eq_mul_div,mul_add,add_mul,
    mul_left_comm (F _) I,mul_assoc I]
  rw [integral_div,integral_div,integral_add (second _) ((second _).const_mul I),
    integral_add (first _) ((first _).const_mul I),integral_const_mul,integral_const_mul,
    byParts a c k,byParts a c k]
  ring

lemma smoothBar (c : ContDiff ℝ ∞ G) (i : Fin n) : ContDiff ℝ ∞ (B i G) :=
  contDiffOn_univ.mp (smooth_bar isOpen_univ c.contDiffOn i)

-- Only the test function G is differentiated twice.
lemma swapBar (a : ContDiff ℝ 1 F) (c : ContDiff ℝ ∞ G) (k : HasCompactSupport G)
    (i j : Fin n) : (∫ x, B i F x * B j G x) = ∫ x, B j F x * B i G x := by
  have swap := barredParts a ((smoothBar c j).of_le (by simp)) (barCompact k j) i
  rw [show B i (B j G) = B j (B i G) from
    funext fun x => bar_commute (c.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) _ _,
    barredParts a ((smoothBar c i).of_le (by simp)) (barCompact k i) j] at swap
  exact (neg_injective swap).symm

lemma commutator {χ : Space n → ℂ} (a : ContDiff ℝ 1 F) (c : ContDiff ℝ ∞ G)
    (k : HasCompactSupport G) (h : ContDiff ℝ ∞ χ) (i j : Fin n) :
    (∫ x, χ x * (B i F x * B j G x - B j F x * B i G x)) =
      ∫ x, (B j F x * B i χ x - B i F x * B j χ x) * G x := by
  have eq := swapBar (G := χ*G) a (h.mul c) k.mul_left i j
  have left (i j : Fin n) : Integrable (fun x => χ x * (B i F x * B j G x)) :=
    compactProduct h.continuous ((continuousBar a i).mul (smoothBar c j).continuous)
      (barCompact k j).mul_left
  have right (i j : Fin n) : Integrable (fun x => B i F x * B j χ x * G x) :=
    compactProduct ((continuousBar a i).mul (smoothBar h j).continuous) c.continuous k
  have split (i j : Fin n) :
      (∫ x, B i F x * B j (χ*G) x) = (∫ x, χ x * (B i F x * B j G x)) +
        ∫ x, B i F x * B j χ x * G x := by
    rw [← integral_add (left i j) (right i j)]
    apply integral_congr_ae
    filter_upwards with x
    rw [show B j (χ*G) x = _ from bar_mul (h.differentiable (by simp) x)
      (c.differentiable (by simp) x) j]
    ring
  rw [split,split] at eq
  simp_rw [mul_sub,sub_mul]
  rw [integral_sub (left i j) (left j i),integral_sub (right j i) (right i j)]
  exact sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm _ _))

-- Replace the indicator of the domain by a smooth function. Its
-- differential is −density times the differential of the defining
-- function r. The density is nonnegative and lives in a thin collar.
def cutoff (r : Space n → ℝ) (m : ℕ) (x : Space n) :=
  Real.smoothTransition (- (m:ℝ) * r x)

def density (r : Space n → ℝ) (m : ℕ) (x : Space n) :=
  (m:ℝ) * deriv Real.smoothTransition (- (m:ℝ) * r x)

lemma density_nonneg (r : Space n → ℝ) (m : ℕ) (x : Space n) : 0 ≤ density r m x :=
  mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg

lemma cutoffSmooth (a : ContDiff ℝ ∞ r) (m : ℕ) : ContDiff ℝ ∞ (cutoff r m) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul a)

lemma densityContinuous (a : ContDiff ℝ ∞ r) (m : ℕ) : Continuous (density r m) :=
  continuous_const.mul ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv
    (by simp) |>.comp (continuous_const.mul a.continuous))

lemma cutoffSlope (a : ContDiff ℝ ∞ r) (m : ℕ) (x : Space n) :
    fderiv ℝ (cutoff r m) x = -density r m x • fderiv ℝ r x := by
  have e := (a.differentiable (by simp) x).hasFDerivAt.const_mul (-(m:ℝ))
  have t := ((Real.smoothTransition.contDiff (n := 1)).differentiable
    (by simp) (-(m:ℝ)*r x)).hasDerivAt
  rw [show fderiv ℝ (cutoff r m) x = _ from (t.comp_hasFDerivAt x e).fderiv,smul_smul]
  unfold density
  congr 1
  ring

lemma densityZero (r : Space n → ℝ) (m : ℕ) (x : Space n)
    (e : 1 < -(m:ℝ) * r x ∨ 0 < r x) : density r m x = 0 := by
  by_cases h : m = 0
  · simp [density,h]
  have d : deriv Real.smoothTransition (-(m:ℝ)*r x) = 0 := by
    rcases e with e | e
    · have E : Real.smoothTransition =ᶠ[𝓝 (-(m:ℝ)*r x)] fun _ => (1:ℝ) :=
        (lt_mem_nhds e).mono fun _ hi => Real.smoothTransition.one_of_one_le hi.le
      rw [E.deriv_eq,deriv_const]
    · have neg : -(m:ℝ)*r x < 0 := by rw [neg_mul]; exact neg_neg_of_pos (by positivity)
      have E : Real.smoothTransition =ᶠ[𝓝 (-(m:ℝ)*r x)] fun _ => (0:ℝ) :=
        (gt_mem_nhds neg).mono fun _ hi => Real.smoothTransition.zero_of_nonpos hi.le
      rw [E.deriv_eq,deriv_const]
  rw [density,d,mul_zero]

-- On the frontier at least one directional derivative is nonzero.
-- The sum of squares below also lets us integrate by parts separately
-- in each real coordinate without choosing a unit normal.
def weight (r : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i, (fderiv ℝ r x (Module.finBasis ℝ (Space n) i)) ^ 2

lemma weightContinuous (a : ContDiff ℝ ∞ r) : Continuous (weight r) := by
  have d := a.continuous_fderiv (by simp)
  unfold weight
  fun_prop

lemma weightPos (h : fderiv ℝ r p ≠ 0) : 0 < weight r p := by
  have ex : ∃ i, fderiv ℝ r p (Module.finBasis ℝ (Space n) i) ≠ 0 := by
    by_contra! e
    apply h
    apply ContinuousLinearMap.coe_injective
    exact (Module.finBasis ℝ (Space n)).ext e
  obtain ⟨i,hi⟩ := ex
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩

structure BoundaryData (U : Set (Space n)) (r : Space n → ℝ) : Prop where
  compact : IsCompact (closure U)
  reg : ContDiff ℝ ∞ r
  sign : ∀ x, (x ∈ U ↔ r x < 0) ∧ (x ∉ closure U ↔ 0 < r x) ∧ (x ∈ frontier U ↔ r x = 0)
  nonzero : ∀ x ∈ frontier U, fderiv ℝ r x ≠ 0

variable (d : BoundaryData U r)

include d
lemma cutOutside (m : ℕ) (x : Space n) (hx : x ∉ closure U) : cutoff r m x = 0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by simp)
    ((d.sign x).2.1.mp hx).le)

lemma densityCompact (m : ℕ) : HasCompactSupport (density r m) :=
  HasCompactSupport.intro d.compact fun x hx => densityZero r m x (.inr ((d.sign x).2.1.mp hx))

-- On the compact set where the desired estimate could fail, r has a
-- strictly negative maximum. Eventually the collar misses this set.
lemma smallNear (h : Continuous G) (e : ∀ x ∈ frontier U, G x = 0) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ m in atTop, ∀ x, density r m x ≠ 0 → ‖G x‖ ≤ ε * weight r x := by
  let bad := closure U ∩ {x | ε * weight r x ≤ ‖G x‖}
  have compact : IsCompact bad := d.compact.inter_right
    (isClosed_le (continuous_const.mul (weightContinuous d.reg)) h.norm)
  have interior : ∀ x ∈ bad, r x < 0 := by
    intro x hx
    apply lt_of_le_of_ne (not_lt.mp (fun hr => ((d.sign x).2.1.mpr hr) hx.1))
    intro eq
    have b := (d.sign x).2.2.mpr eq
    have ne := mul_pos pos (weightPos (d.nonzero x b))
    have fail : ε * weight r x ≤ ‖G x‖ := hx.2
    rw [e x b,norm_zero] at fail
    exact ne.not_ge fail
  have bd : ∀ᶠ m : ℕ in atTop, ∀ x ∈ bad, 1 < -(m:ℝ)*r x := by
    rcases bad.eq_empty_or_nonempty with empty | ne
    · simp [empty]
    obtain ⟨p,hp,max⟩ := compact.exists_isMaxOn ne d.reg.continuous.continuousOn
    have tends := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (neg_pos.mpr (interior p hp))
    filter_upwards [tends.eventually (eventually_gt_atTop 1)] with m hm x hx
    rw [neg_mul,← mul_neg]
    exact lt_of_lt_of_le hm (mul_le_mul_of_nonneg_left (neg_le_neg (max hx)) (by positivity))
  filter_upwards [bd] with m hm x hx
  by_contra! bad
  have c : x ∈ closure U := by
    by_contra out
    exact hx (densityZero r m x (.inr ((d.sign x).2.1.mp out)))
  exact hx (densityZero r m x (.inl (hm x ⟨c,bad.le⟩)))

def slope (r : Space n → ℝ) (v x : Space n) : ℝ := fderiv ℝ r x v

def second (r : Space n → ℝ) (v x : Space n) : ℝ := fderiv ℝ (slope r v) x v

-- Integrate one derivative of the cutoff against the corresponding
-- derivative of r. The second derivative of r is fixed as m varies.
lemma directionBound (v : Space n) (m : ℕ) :
    (∫ x, density r m x * (slope r v x)^2) ≤ ∫ x in closure U, ‖second r v x‖ := by
  have c : ContDiff ℝ 1 (slope r v) :=
    (d.reg.fderiv_right (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const
  have h : Continuous (second r v) := (c.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have k := HasCompactSupport.intro d.compact (cutOutside d m)
  have g := (cutoffSmooth d.reg m).of_le (m := 1) (by simp)
  have A : (∫ x, density r m x * (slope r v x)^2) = ∫ x, second r v x * cutoff r m x := by
    apply neg_injective
    rw [← integral_neg,show -(∫ x, second r v x * cutoff r m x) = _ from (byParts c g k v).symm]
    apply integral_congr_ae
    filter_upwards with x
    simp only [slope,cutoffSlope d.reg,smul_apply,smul_eq_mul]
    ring
  rw [A,← integral_indicator isClosed_closure.measurableSet]
  apply integral_mono (compactProduct h g.continuous k)
    ((integrable_indicator_iff isClosed_closure.measurableSet).mpr
      (h.norm.continuousOn.integrableOn_compact d.compact))
  intro x
  by_cases mem : x ∈ closure U
  · rw [indicator_of_mem mem]
    exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.smoothTransition.nonneg _))
      (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _))
  simp [mem,cutOutside d m x mem]

lemma massBound : ∃ C : ℝ, 0 < C ∧ ∀ m, (∫ x, density r m x * weight r x) ≤ C := by
  let v := Module.finBasis ℝ (Space n)
  let C := ∑ i, ∫ x in closure U, ‖second r (v i) x‖
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun m => ?_⟩
  apply le_trans _ (le_max_left C 1)
  unfold weight
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_le_sum fun i _ => directionBound d (v i) m
  intro i _
  have c := ((d.reg.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v i))).pow 2
  exact ((densityContinuous d.reg m).mul c).integrable_of_hasCompactSupport (densityCompact d m).mul_right

lemma boundaryLimit (h : Continuous G) (e : ∀ x ∈ frontier U, G x = 0) :
    Tendsto (fun m => ∫ x, (density r m x : ℂ) * G x) atTop (𝓝 0) := by
  obtain ⟨C,pos,bound⟩ := massBound d
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let α := ε / 2 / C
  have a : 0 < α := by unfold α; positivity
  filter_upwards [smallNear d h e a] with m hm
  rw [dist_zero_right]
  have int : Integrable (fun x => density r m x * weight r x) :=
    ((densityContinuous d.reg m).mul (weightContinuous d.reg)).integrable_of_hasCompactSupport
      (densityCompact d m).mul_right
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  calc
    _ ≤ ∫ x, α * (density r m x * weight r x) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) (int.const_mul α)
        (Eventually.of_forall fun x => ?_)
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_nonneg r m x)]
      rw [mul_left_comm α]
      by_cases nonzero : density r m x = 0
      · simp [nonzero]
      exact mul_le_mul_of_nonneg_left (hm x nonzero) (density_nonneg r m x)
    _ ≤ α * C := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (bound m) a.le
    _ < ε := by rw [show α * C = ε / 2 from div_mul_cancel₀ _ pos.ne']; linarith

lemma interiorLimit (x : Space n) :
    Tendsto (fun m => (cutoff r m x : ℂ)) atTop (𝓝 (U.indicator (fun _ => (1:ℂ)) x)) := by
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    have tends := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (neg_pos.mpr ((d.sign x).1.mp hx))
    apply tendsto_const_nhds.congr'
    filter_upwards [tends.eventually (eventually_ge_atTop 1)] with m hm
    rw [cutoff,neg_mul,← mul_neg,Real.smoothTransition.one_of_one_le hm,ofReal_one]
  rw [indicator_of_notMem hx]
  apply tendsto_const_nhds.congr'
  filter_upwards with m
  have e : 0 ≤ r x := not_lt.mp (fun hr => hx ((d.sign x).1.mpr hr))
  rw [cutoff,Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by simp) e),
    ofReal_zero]

lemma regular (hx : p ∈ frontier U) : DefiningFunction ∞ (frontier U) p r := by
  have op := isOpen_ne_fun (d.reg.continuous_fderiv (by simp)) (continuous_const (y := 0))
  exact ⟨hx,_,op.mem_nhds (d.nonzero _ hx),op,d.reg.contDiffOn,fun x h => ⟨h,(d.sign x).2.2⟩⟩

lemma cutoffBar (i : Fin n) (m : ℕ) (x : Space n) :
    B i (ofRealCLM ∘ cutoff r m) x = -(density r m x : ℂ) * B i (ofRealCLM ∘ r) x := by
  simp only [B,p132_l37,barred,
    fderiv_comp _ ofRealCLM.differentiableAt ((cutoffSmooth d.reg m).differentiable (by simp) x),
    fderiv_comp _ ofRealCLM.differentiableAt (d.reg.differentiable (by simp) x),
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,ofRealCLM_apply,cutoffSlope d.reg,
    smul_apply,smul_eq_mul,ofReal_mul,ofReal_neg]
  ring

lemma cutoffIntegral (h : Continuous G) (k : HasCompactSupport G) :
    Tendsto (fun m => ∫ x, (cutoff r m x : ℂ) * G x) atTop (𝓝 (∫ x, U.indicator G x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖G x‖)
    (fun m => ((ofRealCLM.continuous.comp (cutoffSmooth d.reg m).continuous).mul h).aestronglyMeasurable)
    (h.integrable_of_hasCompactSupport k).norm ?_ ?_
  · intro m
    filter_upwards with x
    rw [norm_mul,norm_real,Real.norm_eq_abs,cutoff,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  filter_upwards with x
  have a := (interiorLimit d x).mul_const (G x)
  by_cases hx : x ∈ U <;> simpa [hx] using a

omit d in
def barredData (U : Set (Space n)) (F : Space n → ℂ) (i : Fin n) :=
  U.indicator (B i F)

-- The commutator on the collar contains the alternating product of
-- ∂̄F and ∂̄r. It vanishes on the boundary by proportionality, so the
-- mass estimate forces the integrals of the commutator to tend to zero.
lemma weakClosed (cr : OnceDifferentiableCR (frontier U) f) (a : ContDiff ℝ 1 F)
    (e : EqOn F f (frontier U)) (h : ContDiff ℝ ∞ G) (k : HasCompactSupport G) (i j : Fin n) :
    (∫ x, barredData U F i x * B j G x - barredData U F j x * B i G x) = 0 := by
  let R := ofRealCLM ∘ r
  let H := fun x => (B i F x * B j R x - B j F x * B i R x) * G x
  let L := fun x => B i F x * B j G x - B j F x * B i G x
  have s : ContDiff ℝ ∞ R := ofRealCLM.contDiff.comp d.reg
  have b : Continuous H := (((continuousBar a i).mul (smoothBar s j).continuous).sub
    ((continuousBar a j).mul (smoothBar s i).continuous)).mul h.continuous
  have z : ∀ x ∈ frontier U, H x = 0 := by
    intro x hx
    obtain ⟨q,hq⟩ := barredProportional cr a e (regular d hx)
    unfold H R
    rw [hq i,hq j]
    ring
  have c : Continuous L := ((continuousBar a i).mul (smoothBar h j).continuous).sub
    ((continuousBar a j).mul (smoothBar h i).continuous)
  have support : HasCompactSupport L :=
    (HasCompactSupport.mul_left (f := B i F) (barCompact k j)).sub
      (HasCompactSupport.mul_left (f := B j F) (barCompact k i))
  have eq (m : ℕ) : (∫ x, (cutoff r m x : ℂ) * L x) = ∫ x, (density r m x : ℂ) * H x := by
    refine (commutator a h k (ofRealCLM.contDiff.comp (cutoffSmooth d.reg m)) i j).trans ?_
    apply integral_congr_ae
    filter_upwards with x
    unfold H R
    rw [cutoffBar d,cutoffBar d]
    ring
  have lim := tendsto_nhds_unique (cutoffIntegral d c support)
    ((boundaryLimit d b z).congr (fun m => (eq m).symm))
  refine Eq.trans (integral_congr_ae ?_) lim
  filter_upwards with x
  by_cases hx : x ∈ U <;> simp [hx,barredData,L]

omit d
open ContinuousLinearMap in
def smoothData (U : Set (Space n)) (F K : Space n → ℂ) (i : Fin n) :=
  barredData U F i ⋆[mul ℝ ℂ, volume] K

-- In the variable of integration the translated kernel G(x−y)
-- acquires a minus sign on differentiation.
lemma smoothBarred (h : ContDiff ℝ ∞ G) (k : HasCompactSupport G) (a : LocallyIntegrable F volume)
    (x : Space n) (i : Fin n) :
    B i (F ⋆[ContinuousLinearMap.mul ℝ ℂ,volume] G) x =
      -∫ y, F y * B i (fun t => G (x-t)) y := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  have h' : ContDiff ℝ 1 G := h.of_le (by simp)
  have b (v : Space n) : Integrable (fun y => F y * fderiv ℝ G (x-y) v) :=
    k.fderiv ℝ |>.comp_left (g := fun T : Space n →L[ℝ] ℂ => T v) rfl
      |>.convolutionExists_right L a ((h'.continuous_fderiv one_ne_zero).clm_apply continuous_const) x
      |>.integrable
  have der := k.hasFDerivAt_convolution_right L a h' x
  have int := (k.fderiv ℝ).convolutionExists_right (L.precompR (Space n)) a
    (h'.continuous_fderiv one_ne_zero) x
  have fact (v : Space n) :
      fderiv ℝ (F ⋆[L,volume] G) x v = ∫ y, F y * fderiv ℝ G (x-y) v := by
    rw [der.fderiv,convolution_def,ContinuousLinearMap.integral_apply int.integrable]
    rfl
  have aux (y : Space n) :
      B i (fun t => G (x-t)) y = -(B i G (x-y)) := by
    have e := (h'.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
    simp only [B,p132_l37,barred,show fderiv ℝ (fun t => G (x-t)) y = _ from e.fderiv,
      ContinuousLinearMap.comp_apply,neg_apply,ContinuousLinearMap.id_apply,
      map_neg]
    simp; ring
  change B i (F ⋆[L,volume] G) x = _
  simp_rw [aux,mul_neg,integral_neg,neg_neg]
  unfold B p132_l37 barred
  rw [fact,fact]
  simp_rw [← mul_div_assoc,mul_add,mul_left_comm (F _) I]
  rw [integral_div,integral_add (b _) ((b _).const_mul _),integral_const_mul]

include d
-- Testing with the translated kernel gives the exact pointwise
-- compatibility required by Theorem 4.2.1 for the convolved data.
lemma smoothSolve (cr : OnceDifferentiableCR (frontier U) f) (a : ContDiff ℝ 1 F)
    (e : EqOn F f (frontier U)) (h : ContDiff ℝ ∞ G) (k : HasCompactSupport G)
    (hn : 2 ≤ n) : ∃! ψ, Solves univ (smoothData U F G) ψ ∧ HasCompactSupport ψ := by
  have op : IsOpen U := by
    rw [show U = {x | r x < 0} from Set.ext fun x => (d.sign x).1]
    exact isOpen_lt d.reg.continuous continuous_const
  have int (i : Fin n) : Integrable (barredData U F i) :=
    (integrable_indicator_iff op.measurableSet).mpr
      (((continuousBar a i).continuousOn.integrableOn_compact d.compact).mono_set subset_closure)
  have c (i : Fin n) : HasCompactSupport (barredData U F i) :=
    HasCompactSupport.intro d.compact fun x hx => indicator_of_notMem (show x ∉ U from fun h => hx (subset_closure h)) _
  apply theorem_4_2_1 hn
  · exact fun i => k.contDiff_convolution_right _ (int i).locallyIntegrable h
  · exact fun i => (c i).convolution _ k
  intro i j x _
  let H := fun y => G (x-y)
  have hs : ContDiff ℝ ∞ H := h.comp (contDiff_const.sub contDiff_id)
  have ks : HasCompactSupport H := k.comp_homeomorph (Homeomorph.subLeft x)
  have b (i j : Fin n) : Integrable (fun y => barredData U F i y * B j H y) :=
    by
      rw [show (fun y => barredData U F i y * B j H y) =
        U.indicator (fun y => B i F y * B j H y) by
          funext y
          by_cases hy : y ∈ U <;> simp [barredData,hy]]
      exact (compactProduct (continuousBar a i) (smoothBar hs j).continuous
        (barCompact ks j)).indicator op.measurableSet
  have eq := weakClosed d cr a e hs ks j i
  rw [integral_sub (b j i) (b i j),sub_eq_zero] at eq
  unfold smoothData
  rw [smoothBarred h k (int j).locallyIntegrable,smoothBarred h k (int i).locallyIntegrable,eq]

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.HartogsBochner

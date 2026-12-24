import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.DiscTests
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Definers
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Data.Finset.Interval
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.UniformSpace.OfCompactT2
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Complex InnerProductSpace Metric Set Filter Chapter01
open scoped Topology ContDiff ComplexConjugate
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {U V : Set E} {f g : E → EReal}

def line (a b : E) (z : ℂ) := a + z • b

lemma line_diff (a b : E) : Differentiable ℂ (line a b) := by
  unfold line; fun_prop

def definition_2_4_8 (U : Set E) (u : E → ℝ) :=
  ContDiffOn ℝ 2 u U ∧ ∀ a b, HarmonicOnNhd (u ∘ line a b) (line a b ⁻¹' U)
abbrev Pluriharmonic := @definition_2_4_8

def p084_l03 (U : Set E) (f : E → EReal) :=
  (∀ z ∈ U, f z ≠ ⊤) ∧ UpperSemicontinuousOn f U ∧
    ∀ a b, p078_l30 (line a b ⁻¹' U) (f ∘ line a b)
abbrev Plurisubharmonic := @p084_l03

lemma p084_l03.mono (h : p084_l03 U f) (s : V ⊆ U) : p084_l03 V f :=
  ⟨fun z hz => h.1 z (s hz),h.2.1.mono s,fun a b =>
    (h.2.2 a b).mono (preimage_mono s)⟩

lemma p084_l03.sup (h : p084_l03 U f) (k : p084_l03 U g) :
    p084_l03 U (fun x => f x ⊔ g x) :=
  ⟨fun x hx => (sup_lt_iff.mpr ⟨(h.1 x hx).lt_top,(k.1 x hx).lt_top⟩).ne,
    h.2.1.sup k.2.1,fun a b => (h.2.2 a b).sup (k.2.2 a b)⟩

lemma p084_l03.linear {W : Set F} (hf : p084_l03 U f) (L : F →L[ℂ] E)
    (s : MapsTo L W U) : p084_l03 W (f ∘ L) := by
  refine ⟨fun x hx => hf.1 _ (s hx),hf.2.1.comp L.continuous.continuousOn s,fun a b => ?_⟩
  have eq : L ∘ line a b = line (L a) (L b) := by ext; simp [line]
  rw [Function.comp_assoc,eq]
  apply (hf.2.2 (L a) (L b)).mono
  rw [← eq]
  exact fun _ hz => s hz

theorem p083_l43 {F : E → ℂ} (o : IsOpen U) (d : DifferentiableOn ℂ F U) (a b : E) :
    HarmonicOnNhd (fun z => (F (line a b z)).re) (line a b ⁻¹' U) ∧
    HarmonicOnNhd (fun z => (F (line a b z)).im) (line a b ⁻¹' U) :=
  Chapter00.p010_l16 (o.preimage (line_diff a b).continuous)
    (d.comp (line_diff a b).differentiableOn (fun _ hz => hz))
abbrev HolomorphicLineParts := @p083_l43

theorem exercise_2_4_22 (o : IsOpen U) :
    p084_l03 U f ↔ ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ p084_l03 W f := by
  refine ⟨fun h x hx => ⟨U,o,hx,Subset.rfl,h⟩,fun l => ⟨?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨_,_,t,_,k⟩ := l x hx
    exact k.1 x t
  · intro x hx b hb
    obtain ⟨W,w,t,_,k⟩ := l x hx
    rw [o.nhdsWithin_eq hx,← w.nhdsWithin_eq t]
    exact k.2.1 x t b hb
  · intro a b
    apply (p082_l11 (o.preimage (line_diff a b).continuous)).mpr
    intro z hz
    obtain ⟨W,w,t,s,k⟩ := l (line a b z) hz
    exact ⟨_,w.preimage (line_diff a b).continuous,t,preimage_mono s,k.2.2 a b⟩
abbrev PlurisubharmonicLocal := @exercise_2_4_22

section ComplexHessianMatrix

open Matrix
open scoped ComplexOrder

variable {n : ℕ}

-- Fixing the first argument of the Hermitian form leaves a complex
-- linear functional. Verify real scaling and the quarter turn first.
private def hessianRow (u : Space n → ℝ) (p v : Space n) : Space n →ₗ[ℂ] ℂ := by
  let H := p066_l90 u p v
  have add (x y : Space n) : H (x+y) = H x + H y := by
    simp [H,p066_l90,p067_l08,p063_l03,smul_add]
    ring
  have scale (t : ℝ) (x : Space n) : H (t • x) = t • H x := by
    simp [H,p066_l90,p067_l08,p063_l03,smul_comm I t,Complex.real_smul]
    ring
  have rotate (x : Space n) : H (I • x) = I • H x := by
    simp [H,p066_l90,p067_l08,p063_l03,J_sq,smul_eq_mul]
    ring_nf
    simp [I_sq]
    ring
  refine ⟨⟨H,add⟩,?_⟩
  intro c x
  change H (c • x) = c • H x
  conv_lhs => rw [← re_add_im c,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
  rw [add,scale,scale,rotate,← Complex.coe_smul,← Complex.coe_smul,
    ← mul_smul,← add_smul,re_add_im]

def complexHessianMatrix (u : Space n → ℝ) (p : Space n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun k l => p066_l90 u p (Pi.single k 1) (Pi.single l 1)

lemma complexHessianMatrix_hermitian {u : Space n → ℝ} {p : Space n}
    (smooth : ContDiffAt ℝ 2 u p) : (complexHessianMatrix u p).IsHermitian :=
  Matrix.IsHermitian.ext fun i j =>
    (exercise_2_3_4 smooth).2 (Pi.single j 1) (Pi.single i 1)

lemma complexHessianMatrix_pair {u : Space n → ℝ} {p : Space n}
    (smooth : ContDiffAt ℝ 2 u p) (a v : Space n) :
    star a ⬝ᵥ (complexHessianMatrix u p *ᵥ v) = p066_l90 u p a v := by
  have expand (w v : Space n) :
      p066_l90 u p w v = ∑ i, v i * p066_l90 u p w (Pi.single i 1) := by
    have coordinates : (∑ i, v i • (Pi.single i 1 : Space n)) = v := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    change hessianRow u p w v = _
    conv_lhs => rw [← coordinates,map_sum]
    simp only [map_smul,smul_eq_mul]
    rfl
  have product (i : Fin n) :
      (complexHessianMatrix u p *ᵥ v) i = p066_l90 u p (Pi.single i 1) v := by
    rw [expand]
    simp only [Matrix.mulVec,dotProduct,complexHessianMatrix,Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have symmetry := (exercise_2_3_4 smooth).2
  conv_rhs => rw [← symmetry v a,expand,map_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [product,map_mul,symmetry]
  rfl

lemma complexHessianMatrix_eval {u : Space n → ℝ} {p : Space n}
    (smooth : ContDiffAt ℝ 2 u p) (v : Space n) :
    star v ⬝ᵥ (complexHessianMatrix u p *ᵥ v) = p066_l90 u p v v :=
  complexHessianMatrix_pair smooth v v

-- In the graph coordinates of Proposition 2.3.3 the last complex
-- coordinate is w. The upward side of the graph has negative definer.
def graphDefiner (φ : Space n × ℝ → ℝ) (p : Space n × ℂ) := φ (p.1,p.2.re) - p.2.im

theorem p069_l11 {U : Set (Space n × ℂ)} {φ : Space n × ℝ → ℝ}
    (boundary : p054_l25 U) (equation : oriented ∞ U 0 (graphDefiner φ))
    (smooth : ContDiffAt ℝ 2 φ 0) (flat : fderiv ℝ φ 0 = 0) :
    let r := graphDefiner φ
    let h := fun z => φ (z,0)
    p064_l110 r 0 = {v | v.2 = 0} ∧
      (∀ v w : Space n, p066_l90 r 0 (v,0) (w,0) = p066_l90 h 0 v w) ∧
      (∀ v : Space n, p066_l90 r 0 (v,0) (v,0) =
        star v ⬝ᵥ (complexHessianMatrix h 0 *ᵥ v)) ∧
      ((complexHessianMatrix h 0).PosSemidef → definition_2_3_5 false U 0) := by
  let r := graphDefiner φ
  let h := fun z => φ (z,0)
  let A := ContinuousLinearMap.inl ℝ (Space n) ℂ
  let B : Space n × ℂ →L[ℝ] Space n × ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).prod (reCLM.comp (ContinuousLinearMap.snd ℝ _ _))
  let height := imCLM.comp (ContinuousLinearMap.snd ℝ (Space n) ℂ)
  have phi : HasFDerivAt φ (0 : Space n × ℝ →L[ℝ] ℝ) (B 0) := by
    rw [map_zero]
    rw [← flat]
    exact (smooth.differentiableAt (by norm_num)).hasFDerivAt
  have derivative : HasFDerivAt r (-height) 0 := by
    have formula := (phi.comp 0 B.hasFDerivAt).sub height.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp,zero_sub] at formula
    exact formula
  have tangent : p064_l110 r 0 = {v | v.2 = 0} := by
    ext v
    rw [p064_l110,mem_setOf_eq,mem_setOf_eq,derivative.fderiv]
    change (-(v.2.im) = 0 ∧ -((I * v.2).im) = 0) ↔ v.2 = 0
    simp [mul_im,Complex.ext_iff,and_comm]
  -- Restricting r to (z,0) restricts both Hessian arguments by
  -- the same linear inclusion, including their quarter turns.
  obtain ⟨_,V,near,opened,regular,_⟩ := equation.1
  have rSmooth : ContDiffAt ℝ 2 r 0 :=
    (regular.contDiffAt near).of_le (WithTop.coe_le_coe.mpr le_top)
  have restriction : h = r ∘ A := by funext v; simp [r,h,graphDefiner,A]
  have derivativeOn : fderiv ℝ (r ∘ A) =ᶠ[𝓝 0] fun z => (fderiv ℝ r (A z)).comp A := by
    filter_upwards [A.continuous.continuousAt.preimage_mem_nhds
      (show V ∈ 𝓝 (A 0) by rwa [map_zero])] with z hz
    exact (((regular.contDiffAt (opened.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.comp z A.hasFDerivAt).fderiv
  have gradient : ContDiffAt ℝ 1 (fderiv ℝ r) (A 0) := by
    rw [map_zero]
    exact rSmooth.fderiv_right (by norm_num)
  have along := gradient.differentiableAt_one.hasFDerivAt.comp 0 A.hasFDerivAt
  have second (v w : Space n) :
      p058_l58 h 0 v w = p058_l58 r 0 (v,0) (w,0) := by
    unfold p058_l58
    rw [restriction]
    erw [derivativeOn.fderiv_eq,(along.clm_comp (hasFDerivAt_const A 0)).fderiv]
    simp [A]
    rfl
  have block (v w : Space n) :
      p066_l90 r 0 (v,0) (w,0) = p066_l90 h 0 v w := by
    have rotate (x : Space n) : -(I • ((x,0) : Space n × ℂ)) = (-(I • x),0) := by simp
    simp only [p066_l90,p067_l08,p063_l03,Bool.false_eq_true,if_false,rotate,second]
  have hSmooth : ContDiffAt ℝ 2 h 0 := by
    rw [restriction]
    exact (show ContDiffAt ℝ 2 r (A 0) by rwa [map_zero]).comp 0 A.contDiff.contDiffAt
  have quadratic (v : Space n) : p066_l90 r 0 (v,0) (v,0) =
      star v ⬝ᵥ (complexHessianMatrix h 0 *ᵥ v) := by
    rw [block,complexHessianMatrix_eval hSmooth]
  refine ⟨tangent,block,quadratic,fun positive => ⟨boundary,r,equation,?_⟩⟩
  rintro ⟨⟨v,w⟩,inside⟩ _
  rw [tangent] at inside
  change w = 0 at inside
  subst w
  change 0 ≤ (p066_l90 r 0 (v,0) (v,0)).re
  rw [quadratic]
  exact positive.re_dotProduct_nonneg v
abbrev HorizontalGraphLeviBlock := @p069_l11

-- In the coordinate along the affine line, its constant differential
-- sends 1 to v and i to iv. These supply the two terms of the trace.
lemma lineLaplacian {U : Set E} {u : E → ℝ} (opened : IsOpen U)
    (smooth : ContDiffOn ℝ 2 u U) (a v : E) {z : ℂ} (inside : line a v z ∈ U) :
    Laplacian.laplacian (u ∘ line a v) z = 4 * (p066_l90 u (line a v z) v v).re := by
  let A : ℂ →L[ℝ] E := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
  have derivative (w) : HasFDerivAt (line a v) A w := A.hasFDerivAt.const_add a
  have first : fderiv ℝ (u ∘ line a v) =ᶠ[𝓝 z]
      fun w => (fderiv ℝ u (line a v w)).comp A := by
    filter_upwards [(derivative z).continuousAt.preimage_mem_nhds (opened.mem_nhds inside)]
      with w hw
    exact (((smooth.contDiffAt (opened.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt.comp
      w (derivative w)).fderiv
  have gradient : ContDiffAt ℝ 1 (fderiv ℝ u) (line a v z) :=
    (smooth.contDiffAt (opened.mem_nhds inside)).fderiv_right (by norm_num)
  have along := gradient.differentiableAt_one.hasFDerivAt.comp z (derivative z)
  have second (w : ℂ) :
      p058_l58 (u ∘ line a v) z w w = p058_l58 u (line a v z) (w • v) (w • v) := by
    unfold p058_l58
    erw [first.fderiv_eq,(along.clm_comp (hasFDerivAt_const A z)).fderiv]
    simp [A]
  rw [planeLaplacianTrace,second,second,one_smul,p068_l03]
  ring

-- The vanishing trace in every direction gives the real part of a
-- mixed entry by polarization. Rotating the second vector gives the
-- imaginary part by the same calculation.
theorem exercise_2_4_18 {U : Set (Space n)} {u : Space n → ℝ} (opened : IsOpen U)
    (smooth : ContDiffOn ℝ 2 u U) :
    definition_2_4_8 U u ↔ ∀ p ∈ U, ∀ k l, complexHessianMatrix u p k l = 0 := by
  constructor
  · intro pluriharmonic p hp
    let H := hessianRow u p
    have symmetry (x y : Space n) : conj (H x y) = H y x :=
      (exercise_2_3_4 (smooth.contDiffAt (opened.mem_nhds hp))).2 x y
    have add (x y z : Space n) : H (x+y) z = H x z + H y z := by
      rw [← symmetry z (x+y),map_add,map_add,symmetry,symmetry]
    have diagonal (v : Space n) : (H v v).re = 0 := by
      have origin : line p v 0 = p := by simp [line]
      have inside : line p v 0 ∈ U := by rwa [origin]
      have zero := (pluriharmonic.2 p v 0 inside).2.self_of_nhds
      rw [lineLaplacian opened smooth p v inside,origin,Pi.zero_apply] at zero
      exact (mul_eq_zero.mp zero).resolve_left (by norm_num)
    have realPart (x y : Space n) : (H x y).re = 0 := by
      have zero := diagonal (x+y)
      rw [add,map_add,map_add,← symmetry x y] at zero
      simp only [add_re,conj_re,diagonal] at zero
      linarith
    have mixed (x y : Space n) : H x y = 0 := by
      apply Complex.ext
      · exact realPart x y
      · simpa [smul_eq_mul] using realPart x (I • y)
    exact fun k l => mixed (Pi.single k 1) (Pi.single l 1)
  · intro zero
    refine ⟨smooth,?_⟩
    intro a v z hz
    have domain := opened.preimage (line_diff a v).continuous
    have affine : ContDiff ℝ 2 (line a v) := by unfold line; fun_prop
    have regular : ContDiffOn ℝ 2 (u ∘ line a v) (line a v ⁻¹' U) :=
      smooth.comp affine.contDiffOn (fun _ h => h)
    refine ⟨regular.contDiffAt (domain.mem_nhds hz),?_⟩
    filter_upwards [domain.mem_nhds hz] with w hw
    have inside : line a v w ∈ U := hw
    have vanish : complexHessianMatrix u (line a v w) = 0 := Matrix.ext (zero _ inside)
    rw [lineLaplacian opened smooth a v inside,
      ← complexHessianMatrix_eval (smooth.contDiffAt (opened.mem_nhds inside)),vanish]
    simp
abbrev PluriharmonicIffMixedEntriesZero := @exercise_2_4_18

theorem proposition_2_4_9 {U : Set (Space n)} {u : Space n → ℝ} (opened : IsOpen U)
    (smooth : ContDiffOn ℝ 2 u U) :
    p084_l03 U (fun z => ↑(u z)) ↔ ∀ p ∈ U, (complexHessianMatrix u p).PosSemidef := by
  have test (a v : Space n) :
      p078_l30 (line a v ⁻¹' U) (fun z => ↑(u (line a v z))) ↔
        ∀ z ∈ line a v ⁻¹' U, 0 ≤ Laplacian.laplacian (u ∘ line a v) z := by
    have affine : ContDiff ℝ 2 (line a v) := by unfold line; fun_prop
    exact proposition_2_4_6 (opened.preimage affine.continuous)
      (smooth.comp affine.contDiffOn (fun _ h => h))
  constructor
  · intro subharmonic p hp
    have regular := smooth.contDiffAt (opened.mem_nhds hp)
    have hermitian := complexHessianMatrix_hermitian regular
    -- Use the eigenvector basis as the new coordinates. Testing the
    -- line through p in the ith direction tests the ith diagonal entry.
    apply hermitian.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    let v : Space n := ⇑(hermitian.eigenvectorBasis i)
    have origin : line p v 0 = p := by simp [line]
    have inside : line p v 0 ∈ U := by rwa [origin]
    have positive := (test p v).mp (subharmonic.2.2 p v) 0 inside
    rw [lineLaplacian opened smooth p v inside,origin] at positive
    change 0 ≤ hermitian.eigenvalues i
    rw [hermitian.eigenvalues_eq]
    change 0 ≤ (star v ⬝ᵥ (complexHessianMatrix u p *ᵥ v)).re
    rw [complexHessianMatrix_eval regular]
    linarith
  · intro semidefinite
    refine ⟨fun _ _ => EReal.coe_ne_top _,
      (continuous_coe_real_ereal.comp_continuousOn smooth.continuousOn).upperSemicontinuousOn,
      fun a v => (test a v).mpr ?_⟩
    intro z hz
    have regular := smooth.contDiffAt (opened.mem_nhds (show line a v z ∈ U from hz))
    have positive := (semidefinite _ hz).re_dotProduct_nonneg v
    rw [complexHessianMatrix_eval regular] at positive
    rw [lineLaplacian opened smooth a v hz]
    exact mul_nonneg (by norm_num) positive
abbrev PlurisubharmonicIffHessianPosSemidef := @proposition_2_4_9

end ComplexHessianMatrix

section ComplexCongruence

open Matrix
variable {n : ℕ}

private def diagonalValue (d : Fin n → ℝ) (v : Space n) :=
  ∑ i, d i * ‖v i‖^2

-- Sylvester's law for the mixed form. A vector supported on positive
-- coordinates has positive value unless it vanishes. Hence projection
-- onto the new positive coordinates is injective on this subspace.
private lemma positiveDimensionLe (d e : Fin n → ℝ) (T : Space n ≃ₗ[ℂ] Space n)
    (same : ∀ v, diagonalValue d v = diagonalValue e (T v)) :
    Fintype.card {i // 0 < d i} ≤ Fintype.card {i // 0 < e i} := by
  let includePos : ({i // 0 < d i} → ℂ) →ₗ[ℂ] Space n :=
    { toFun := fun v i => if h : 0 < d i then v ⟨i,h⟩ else 0
      map_add' := by intro v w; ext i; by_cases h : 0 < d i <;> simp [h]
      map_smul' := by intro t v; ext i; by_cases h : 0 < d i <;> simp [h] }
  let restrictPos : Space n →ₗ[ℂ] ({i // 0 < e i} → ℂ) :=
    { toFun := fun v i => v i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let projection := restrictPos.comp (T.toLinearMap.comp includePos)
  have injective : Function.Injective projection := by
    rw [injective_iff_map_eq_zero]
    intro v zero
    have nonpos : diagonalValue e (T (includePos v)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      by_cases pos : 0 < e i
      · have vanishes : T (includePos v) i = 0 := congrFun zero ⟨i,pos⟩
        simp [vanishes]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt pos) (sq_nonneg _)
    rw [← same] at nonpos
    have term (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) :
        0 ≤ d i * ‖includePos v i‖^2 := by
      by_cases pos : 0 < d i
      · exact mul_nonneg pos.le (sq_nonneg _)
      simp [includePos,pos]
    have allZero := (Finset.sum_eq_zero_iff_of_nonneg term).mp
      (le_antisymm nonpos (Finset.sum_nonneg term))
    funext i
    have h := (mul_eq_zero.mp (allZero i.val (Finset.mem_univ _))).resolve_left i.property.ne'
    simpa [includePos,i.property] using h
  simpa only [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective injective

private lemma diagonalCounts (d e : Fin n → ℝ) (T : Space n ≃ₗ[ℂ] Space n)
    (same : ∀ v, diagonalValue d v = diagonalValue e (T v)) :
    Fintype.card {i // 0 < d i} = Fintype.card {i // 0 < e i} ∧
    Fintype.card {i // d i < 0} = Fintype.card {i // e i < 0} ∧
    Fintype.card {i // d i = 0} = Fintype.card {i // e i = 0} := by
  have equalPos (a b : Fin n → ℝ) (h : ∀ v, diagonalValue a v = diagonalValue b (T v)) :=
    le_antisymm (positiveDimensionLe a b T h)
      (positiveDimensionLe b a T.symm (fun v => by simpa using (h (T.symm v)).symm))
  have pos := equalPos d e same
  have neg : Fintype.card {i // d i < 0} = Fintype.card {i // e i < 0} := by
    have opposite (a : Fin n → ℝ) (v : Space n) :
        diagonalValue (-a) v = -diagonalValue a v := by
      simp [diagonalValue,Finset.sum_neg_distrib]
    simpa using equalPos (-d) (-e) (fun v => by rw [opposite,opposite,same])
  have count (a : Fin n → ℝ) :
      Fintype.card {i // 0 < a i} + Fintype.card {i // a i < 0} +
        Fintype.card {i // a i = 0} = n := by
    simp only [Fintype.card_subtype,Finset.card_filter,← Finset.sum_add_distrib]
    have ones : ∑ _i : Fin n, (1 : ℕ) = n := by simp
    refine Eq.trans (Finset.sum_congr rfl ?_) ones
    intro i _
    rcases lt_trichotomy (a i) 0 with h|h|h
    · simp [h,h.not_gt,h.ne]
    · simp [h]
    · simp [h,h.not_gt,h.ne']
  exact ⟨pos,neg,by have hd := count d; have he := count e; omega⟩

private lemma eigenCoordinates {H : Matrix (Fin n) (Fin n) ℂ} (h : H.IsHermitian) :
    ∃ U : Space n ≃ₗ[ℂ] Space n, ∀ v,
      (star (U v) ⬝ᵥ H *ᵥ (U v)).re = diagonalValue h.eigenvalues v := by
  let P : Matrix (Fin n) (Fin n) ℂ := h.eigenvectorUnitary
  have unit : IsUnit P := Unitary.isUnit_coe
  have basis : Pᴴ * H * P = diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    have eq := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at eq
    exact eq
  refine ⟨P.toLinearEquiv' unit.invertible,fun v => ?_⟩
  change (star (P *ᵥ v) ⬝ᵥ H *ᵥ (P *ᵥ v)).re = _
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,basis]
  unfold dotProduct diagonalValue
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal,mul_left_comm]
  change ((h.eigenvalues i : ℂ) * (star (v i) * v i)).re = _
  simp [Complex.conj_mul',← Complex.ofReal_pow]

private lemma hermitianCounts {H K : Matrix (Fin n) (Fin n) ℂ}
    (h : H.IsHermitian) (k : K.IsHermitian) (A : Space n ≃ₗ[ℂ] Space n)
    (same : ∀ v, star v ⬝ᵥ H *ᵥ v = star (A v) ⬝ᵥ K *ᵥ (A v)) :
    Fintype.card {i // 0 < h.eigenvalues i} = Fintype.card {i // 0 < k.eigenvalues i} ∧
    Fintype.card {i // h.eigenvalues i < 0} = Fintype.card {i // k.eigenvalues i < 0} ∧
    Fintype.card {i // h.eigenvalues i = 0} = Fintype.card {i // k.eigenvalues i = 0} := by
  obtain ⟨U,first⟩ := eigenCoordinates h
  obtain ⟨V,second⟩ := eigenCoordinates k
  apply diagonalCounts _ _ ((U.trans A).trans V.symm)
  intro v
  rw [← first,← second,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    V.apply_symm_apply,same]

def typeCoordinates (z : Space n × Space n) :=
  wirtingerCoordinates n (fibreCoefficients n z)

private lemma typeCoordinates_eq (z : Space n × Space n) :
    typeCoordinates z = (z.1 + I • z.2,star (z.1 - I • z.2)) := by
  apply Prod.ext <;> funext j <;> apply Complex.ext <;>
    simp [typeCoordinates,wirtingerCoordinates,fibreCoefficients,p016_l27] <;> ring

-- In the two types one sees A and the entrywise conjugate of A.
-- In the full Hermitian form both arguments receive this substitution.
theorem p068_l14 (A : Matrix (Fin n) (Fin n) ℂ) {r : Space n → ℝ} {p : Space n}
    (smooth : ContDiffAt ℝ 2 r (A *ᵥ p)) :
    let F := A.mulVecLin.toContinuousLinearMap
    let u := r ∘ F
    (∀ z, typeCoordinates (p063_l60 F p z) =
      (A *ᵥ (typeCoordinates z).1,Aᴴᵀ *ᵥ (typeCoordinates z).2)) ∧
    (∀ v w, p067_l08 u p v w = p067_l08 r (F p) (p063_l60 F p v) (p063_l60 F p w)) ∧
    complexHessianMatrix u p = Aᴴ * complexHessianMatrix r (F p) * A ∧
    (IsUnit A → ∃ h : (complexHessianMatrix u p).IsHermitian,
      ∃ k : (complexHessianMatrix r (F p)).IsHermitian,
      Fintype.card {i // 0 < h.eigenvalues i} = Fintype.card {i // 0 < k.eigenvalues i} ∧
      Fintype.card {i // h.eigenvalues i < 0} = Fintype.card {i // k.eigenvalues i < 0} ∧
      Fintype.card {i // h.eigenvalues i = 0} = Fintype.card {i // k.eigenvalues i = 0}) := by
  intro F u
  change ContDiffAt ℝ 2 r (F p) at smooth
  have regular : ContDiffAt ℝ 2 u p :=
    smooth.comp p (F.contDiff.restrict_scalars ℝ).contDiffAt
  have derivative (z) : p063_l60 F p z = (F z.1,F z.2) := by
    simp [p063_l60,F.differentiableAt.fderiv_restrictScalars ℝ,F.fderiv]
  have matrix (v) : F v = A *ᵥ v := rfl
  have mixed (v w) : star v ⬝ᵥ (complexHessianMatrix u p *ᵥ w) =
      star (F v) ⬝ᵥ (complexHessianMatrix r (F p) *ᵥ (F w)) := by
    rw [complexHessianMatrix_pair regular,complexHessianMatrix_pair smooth]
    simpa only [F.fderiv] using mixedHessianChain (f := F)
      (F.contDiff.contDiffAt (x := p)) smooth v w
  refine ⟨fun z => ?_,fun v w => ?_,?_,fun unit => ?_⟩
  · rw [typeCoordinates_eq,typeCoordinates_eq,derivative]
    apply Prod.ext
    · change F z.1 + I • F z.2 = F (z.1 + I • z.2)
      rw [map_add,map_smul]
    · change star (F z.1 - I • F z.2) = Aᴴᵀ *ᵥ star (z.1 - I • z.2)
      rw [← map_smul,← map_sub,matrix,star_mulVec,mulVec_transpose]
  · have second (a b) : p058_l58 u p a b = p058_l58 r (F p) (F a) (F b) := by
      have chain := holomorphicHessianChain (f := F) (F.contDiff.contDiffAt (x := p))
        smooth a b
      have constant : fderiv ℂ F = fun _ => F := by funext x; exact F.fderiv
      simpa [constant] using chain
    simp only [p067_l08,derivative,second]
  · ext i j
    have value := mixed (Pi.single i 1) (Pi.single j 1)
    rw [matrix (Pi.single i 1),matrix (Pi.single j 1),star_mulVec,← dotProduct_mulVec,
      mulVec_mulVec,mulVec_mulVec] at value
    simpa using value
  · refine ⟨complexHessianMatrix_hermitian regular,complexHessianMatrix_hermitian smooth,?_⟩
    exact hermitianCounts _ _ (A.toLinearEquiv' unit.invertible) (fun v => mixed v v)

abbrev LinearHessianCongruence := @p068_l14

end ComplexCongruence

section AmbientHarmonicity

private def realQuarterTurn (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun x := I • x
  invFun x := (-I) • x
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  norm_map' _ := by simp [norm_smul]

-- A complex line pairs v with iv. Summing over a real orthonormal
-- frame therefore gives the trace plus the trace in the rotated frame.
lemma harmonicOfPluriharmonic {n : ℕ} {U : Set (EuclideanSpace ℂ (Fin n))}
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (opened : IsOpen U)
    (h : definition_2_4_8 U u) : HarmonicOnNhd u U := by
  intro x hx
  refine ⟨h.1.contDiffAt (opened.mem_nhds hx),?_⟩
  filter_upwards [opened.mem_nhds hx] with y hy
  have neg (v : EuclideanSpace ℂ (Fin n)) :
      p058_l58 u y (realQuarterTurn n v) (realQuarterTurn n v) = -p058_l58 u y v v := by
    have origin : line y v 0 = y := by simp [line]
    have inside : line y v 0 ∈ U := by rwa [origin]
    have zero := (h.2 y v 0 inside).2.self_of_nhds
    rw [lineLaplacian opened h.1 y v inside,origin,Pi.zero_apply,p068_l03] at zero
    change p058_l58 u y (I • v) (I • v) = _
    linarith
  let frame := stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin n))
  have trace := (p078_l48 frame u y).symm.trans (p078_l48 (frame.map (realQuarterTurn n)) u y)
  simp only [OrthonormalBasis.map_apply,neg,Finset.sum_neg_distrib] at trace
  rw [p078_l48 frame,Pi.zero_apply]
  linarith

private lemma laplacianRealSquare {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (e x : G) :
    Laplacian.laplacian (fun y => (inner ℝ e y)^2) x = 2 * ‖e‖^2 := by
  let L := innerSL ℝ e
  have first : fderiv ℝ (fun y => (inner ℝ e y)^2) = fun y => (2 * L y) • L := by
    funext y
    simpa [L] using ((L.hasFDerivAt (x := y)).pow 2).fderiv
  have quadratic (v : G) : p058_l58 (fun y => (inner ℝ e y)^2) x v v = 2 * (inner ℝ e v)^2 := by
    rw [p058_l58,first]
    have second := (((L.hasFDerivAt (x := x)).const_mul 2).smul_const L).fderiv
    erw [second]
    simp [L]
    ring
  let basis := stdOrthonormalBasis ℝ G
  rw [p078_l48 basis]
  simp_rw [quadratic]
  rw [← Finset.mul_sum,basis.sum_sq_inner_left]

theorem exercise_2_4_19 (n : ℕ) :
    (∀ {U : Set (EuclideanSpace ℂ (Fin n))} {u : EuclideanSpace ℂ (Fin n) → ℝ},
      IsOpen U → definition_2_4_8 U u → HarmonicOnNhd u U) ∧
    (2 ≤ n → ∃ u : EuclideanSpace ℂ (Fin n) → ℝ,
      HarmonicOnNhd u univ ∧ ¬ definition_2_4_8 univ u) := by
  refine ⟨fun opened h => harmonicOfPluriharmonic opened h,?_⟩
  intro dim
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have distinct : j ≠ i := by simp [i,j]
  let basis := EuclideanSpace.basisFun (Fin n) ℂ
  let square (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) := (inner ℝ (basis k) x)^2
  have smooth (k) : ContDiff ℝ 2 (square k) := (innerSL ℝ (basis k)).contDiff.pow 2
  refine ⟨square i - square j,?_,?_⟩
  · intro x _
    refine ⟨((smooth i).sub (smooth j)).contDiffAt,?_⟩
    filter_upwards with y
    rw [((smooth i).contDiffAt (x := y)).laplacian_sub (smooth j).contDiffAt,Pi.zero_apply]
    unfold square
    rw [laplacianRealSquare,laplacianRealSquare,basis.orthonormal.1 i,basis.orthonormal.1 j,sub_self]
  · intro pluriharmonic
    have harmonic : HarmonicOnNhd (fun z : ℂ => z.re^2) univ := by
      have coordinate (k) (x : EuclideanSpace ℂ (Fin n)) : inner ℝ (basis k) x = (x k).re := by
        rw [PiLp.inner_apply,Finset.sum_eq_single k]
        · simp [basis,real_inner_eq_re_inner ℂ]
        · intro l _ ne
          simp [basis,ne]
        · simp
      have restriction : (square i - square j) ∘ line 0 (basis i) = fun z : ℂ => z.re^2 := by
        funext z
        simp only [Function.comp_apply,Pi.sub_apply,square,coordinate]
        simp [line,basis,distinct]
      simpa only [restriction,preimage_univ] using pluriharmonic.2 0 (basis i)
    have minimum : IsGLB ((fun z : ℂ => z.re^2) '' univ) ((0 : ℂ).re^2) := by
      refine ⟨?_,fun _ lower => lower ⟨0,mem_univ _,rfl⟩⟩
      rintro _ ⟨z,_,rfl⟩
      simpa using sq_nonneg z.re
    have equal := Chapter00.theorem_0_1_3 ⟨isOpen_univ,isConnected_univ⟩ harmonic
      (mem_univ 0) (.inr minimum) 1 (mem_univ 1)
    norm_num at equal
abbrev PluriharmonicImpliesHarmonic := @exercise_2_4_19

end AmbientHarmonicity

section LocalHolomorphicParts

variable {n : ℕ} {U : Set (Space n)} {u : Space n → ℝ}

-- The (1,0) part of a real differential α takes v to
-- (α(v) − i α(iv))/2. Keep the real scalar structure for integration.
def holomorphicPart (n : ℕ) :
    (Space n →L[ℝ] ℝ) →L[ℝ] (Space n →L[ℝ] ℂ) :=
  let J := (I • ContinuousLinearMap.id ℂ (Space n)).restrictScalars ℝ
  let rotate := (ContinuousLinearMap.compL ℝ (Space n) (Space n) ℝ).flip J
  let includeReal := ContinuousLinearMap.compL ℝ (Space n) ℝ ℂ ofRealCLM
  (2 : ℂ)⁻¹ • (includeReal - I • includeReal.comp rotate)

lemma holomorphicPart_apply (α : Space n →L[ℝ] ℝ) (v : Space n) :
    holomorphicPart n α v = ((α v : ℂ) - I * (α (I • v) : ℂ)) / 2 := by
  simp [holomorphicPart,div_eq_inv_mul]

lemma holomorphicPart_rotate (α : Space n →L[ℝ] ℝ) (v : Space n) :
    holomorphicPart n α v + I * holomorphicPart n α (I • v) = 0 := by
  rw [holomorphicPart_apply,holomorphicPart_apply,J_sq,map_neg,ofReal_neg]
  linear_combination (α v : ℂ) * I_sq / 2

def complexDifferential (u : Space n → ℝ) (y : Space n) :=
  holomorphicPart n (fderiv ℝ u y)

-- Use the mixed derivatives of Exercise 2.4.18 to show that ∂u is
-- closed. Its derivative is then complex linear in either variable.
private lemma complexDifferential_closed (opened : IsOpen U) (h : definition_2_4_8 U u)
    {y : Space n} (hy : y ∈ U) (v w : Space n) :
    holomorphicPart n (p058_l58 u y v) w = holomorphicPart n (p058_l58 u y w) v := by
  have zero : complexHessianMatrix u y = 0 :=
    Matrix.ext ((exercise_2_4_18 opened h.1).mp h y hy)
  have smooth := h.1.contDiffAt (opened.mem_nhds hy)
  have trace (a : Space n) : p058_l58 u y a a + p058_l58 u y (I • a) (I • a) = 0 := by
    have diag := complexHessianMatrix_eval smooth a
    rw [zero] at diag
    have z : p066_l90 u y a a = 0 := by simpa using diag.symm
    have r := p068_l03 u y a
    rw [z,zero_re] at r
    linarith
  have sym : ∀ a b, p058_l58 u y a b = p058_l58 u y b a :=
    smooth.isSymmSndFDerivAt (by simp)
  have cross : p058_l58 u y v (I • w) = p058_l58 u y w (I • v) := by
    have mixed := trace (v + I • w)
    rw [smul_add,J_sq] at mixed
    simp only [map_add,map_neg,add_apply,neg_apply,
      sym (I • w) v,sym (I • v) w] at mixed
    linarith [trace v,trace w]
  rw [holomorphicPart_apply,holomorphicPart_apply,sym v w,cross]

-- Integrating a primitive's differential along a C¹ path depends
-- only on its endpoints. Apply the interval FTC to the composite.
lemma integralOfPrimitive {form : Space n → Space n →L[ℝ] ℂ} {F : Space n → ℂ}
    (continuous : ContinuousOn form U) (primitive : ∀ y ∈ U, HasFDerivAt F (form y) y)
    {a b : Space n} (γ : Path a b) (regular : ContDiffOn ℝ 1 γ.extend (Icc 0 1))
    (inside : ∀ t, γ t ∈ U) : curveIntegral form γ = F b - F a := by
  have maps : MapsTo γ.extend (Icc 0 1) U := fun _ _ => inside _
  have cont : ContinuousOn (F ∘ γ.extend) (Icc 0 1) :=
    (show ContinuousOn F U from fun y hy => (primitive y hy).continuousAt.continuousWithinAt).comp
      regular.continuousOn maps
  have along (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (F ∘ γ.extend) (curveIntegralFun form γ t) t := by
    have near := Icc_mem_nhds ht.1 ht.2
    rw [curveIntegralFun_def,derivWithin_of_mem_nhds near]
    exact (primitive _ (maps (mem_of_mem_nhds near))).comp_hasDerivAt t
      ((regular.contDiffAt near).differentiableAt_one.hasDerivAt)
  rw [curveIntegral_def,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cont along
    (continuous.curveIntegrable_of_contDiffOn regular inside)]
  simp

-- Integrate ∂u on a ball centred at p. Its coefficients are
-- holomorphic, and the primitive F satisfies F + conj F = u − u(p).
lemma pluriharmonicPrimitive (opened : IsOpen U) (h : definition_2_4_8 U u)
    {p : Space n} {r : ℝ} (positive : 0 < r) (subset : ball p r ⊆ U) :
    ∃ F : Space n → ℂ, DifferentiableOn ℂ F (ball p r) ∧
      (∀ v, DifferentiableOn ℂ (fun y => complexDifferential u y v) (ball p r)) ∧
      (∀ y ∈ ball p r, HasFDerivAt F (complexDifferential u y) y) ∧
      (∀ y (γ : Path p y), ContDiffOn ℝ 1 γ.extend (Icc 0 1) →
        (∀ t, γ t ∈ ball p r) → curveIntegral (complexDifferential u) γ = F y) ∧
      EqOn (fun y => 2 * (F y).re + u p) u (ball p r) := by
  let form := complexDifferential u
  let Dform (y : Space n) := (holomorphicPart n).comp (p058_l58 u y)
  have derivative (y) (hy : y ∈ ball p r) : HasFDerivAt form (Dform y) y :=
    (holomorphicPart n).hasFDerivAt.comp y
      (((h.1.contDiffAt (opened.mem_nhds (subset hy))).fderiv_right
        (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt)
  have closed (y) (hy : y ∈ ball p r) (v w : Space n) : Dform y v w = Dform y w v :=
    complexDifferential_closed opened h (subset hy) v w
  let F := fun y => curveIntegral form (Path.segment p y)
  have centre : p ∈ ball p r := mem_ball_self positive
  have zero : F p = 0 := by simp [F]
  have primitive (y) (hy : y ∈ ball p r) : HasFDerivAt F (form y) y :=
    ((convex_ball p r).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
      (fun a ha => (derivative a ha).hasFDerivWithinAt)
      (fun a ha v _ w _ => closed a ha v w) centre hy).hasFDerivAt (isOpen_ball.mem_nhds hy)
  refine ⟨F,?_,?_,primitive,?_,?_⟩
  · intro y hy
    apply DifferentiableAt.differentiableWithinAt
    apply (p063_l57 (primitive y hy).differentiableAt).mpr
    rw [(primitive y hy).fderiv]
    exact holomorphicPart_rotate _
  · intro v y hy
    have eval := (derivative y hy).clm_apply (hasFDerivAt_const v y)
    apply DifferentiableAt.differentiableWithinAt
    apply (p063_l57 eval.differentiableAt).mpr
    intro w
    rw [eval.fderiv]
    simp only [add_apply,ContinuousLinearMap.comp_apply,
      zero_apply,map_zero,zero_add]
    change Dform y w v + I * Dform y (I • w) v = 0
    rw [closed y hy w v,closed y hy (I • w) v]
    exact holomorphicPart_rotate _ _
  · intro y γ regular inside
    have cont : ContinuousOn form (ball p r) :=
      fun a ha => (derivative a ha).continuousAt.continuousWithinAt
    rw [integralOfPrimitive cont primitive γ regular inside,zero,sub_zero]
  · have normalized (y) (hy : y ∈ ball p r) :
        HasFDerivAt (fun z => 2 * (F z).re + u p) (fderiv ℝ u y) y := by
      have d := ((reCLM.hasFDerivAt.comp y (primitive y hy)).const_mul 2).add_const (u p)
      have recover : (2 : ℝ) • (reCLM.comp (form y)) = fderiv ℝ u y := by
        ext v
        simp [form,complexDifferential,holomorphicPart_apply]
        ring
      rw [← recover]
      exact d
    refine isOpen_ball.eqOn_of_fderiv_eq (convex_ball p r).isPreconnected
      (fun y hy => (normalized y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => ((h.1.contDiffAt (opened.mem_nhds (subset hy))).differentiableAt
        (by norm_num)).differentiableWithinAt) (fun y hy => (normalized y hy).fderiv)
      centre ?_
    simp [zero]

theorem exercise_2_4_20 (opened : IsOpen U) :
    definition_2_4_8 U u ↔ ∀ p ∈ U, ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ∃ F : Space n → ℂ, DifferentiableOn ℂ F V ∧
        (EqOn (fun y => (F y).re) u V ∨ EqOn (fun y => (F y).im) u V) := by
  constructor
  · intro h p hp
    obtain ⟨r,positive,subset⟩ := Metric.mem_nhds_iff.mp (opened.mem_nhds hp)
    obtain ⟨F,holo,_,_,_,realPart⟩ := pluriharmonicPrimitive opened h positive subset
    refine ⟨ball p r,isOpen_ball,mem_ball_self positive,subset,fun y => 2 * F y + ↑(u p),
      (holo.const_mul 2).add_const _,.inl ?_⟩
    intro y hy
    simpa using realPart hy
  · intro parts
    have realPart (p) (hp : p ∈ U) : ∃ V, IsOpen V ∧ p ∈ V ∧
        ∃ F : Space n → ℂ, DifferentiableOn ℂ F V ∧ EqOn (fun y => (F y).re) u V := by
      obtain ⟨V,openV,inside,_,F,holo,eq | eq⟩ := parts p hp
      · exact ⟨V,openV,inside,F,holo,eq⟩
      · refine ⟨V,openV,inside,fun y => -I * F y,holo.const_mul _,?_⟩
        intro y hy
        simpa using eq hy
    constructor
    · intro p hp
      obtain ⟨V,openV,inside,F,holo,eq⟩ := realPart p hp
      have smooth : ContDiffOn ℝ 2 F V :=
        contDiffOn_infty.mp (proposition_1_1_3 openV (of_joint openV holo)).1 2
      have localSmooth : ContDiffOn ℝ 2 u V :=
        (reCLM.contDiff.comp_contDiffOn smooth).congr eq.symm
      exact (localSmooth.contDiffAt (openV.mem_nhds inside)).contDiffWithinAt
    · intro a v z hz
      obtain ⟨V,openV,inside,F,holo,eq⟩ := realPart (line a v z) hz
      have localEq : (fun w => (F (line a v w)).re) =ᶠ[𝓝 z] u ∘ line a v := by
        filter_upwards [(openV.preimage (line_diff a v).continuous).mem_nhds
          (show z ∈ line a v ⁻¹' V from inside)] with w hw
        exact eq hw
      exact (harmonicAt_congr_nhds localEq).mp ((p083_l43 openV holo a v).1 z inside)
abbrev PluriharmonicIffLocalHolomorphicParts := @exercise_2_4_20

end LocalHolomorphicParts

section PositiveCombinations

private lemma positiveScale_lt {c : ℝ} (pos : 0 < c) (t : EReal) (b : ℝ) :
    ↑c * t < ↑b ↔ t < ↑(b / c) := by
  induction t with
  | bot => simp [EReal.coe_mul_bot_of_pos pos]
  | top => simp [EReal.coe_mul_top_of_pos pos]
  | coe t => rw [← EReal.coe_mul,EReal.coe_lt_coe_iff,EReal.coe_lt_coe_iff,
      lt_div_iff₀ pos,mul_comm]

private lemma positiveScale_le {c : ℝ} (pos : 0 < c) (t : EReal) (b : ℝ) :
    ↑c * t ≤ ↑b ↔ t ≤ ↑(b / c) := by
  induction t with
  | bot => simp [EReal.coe_mul_bot_of_pos pos]
  | top => simp [EReal.coe_mul_top_of_pos pos]
  | coe t => rw [← EReal.coe_mul,EReal.coe_le_coe_iff,EReal.coe_le_coe_iff,
      le_div_iff₀ pos,mul_comm]

private lemma positiveScale_upper {X : Type*} [TopologicalSpace X] {s : Set X} {u : X → EReal}
    {c : ℝ} (pos : 0 < c) (finite : ∀ x ∈ s, u x ≠ ⊤) (upper : UpperSemicontinuousOn u s) :
    (∀ x ∈ s, ↑c * u x ≠ ⊤) ∧ UpperSemicontinuousOn (fun x => ↑c * u x) s := by
  constructor
  · intro x hx
    obtain ⟨b,hb,_⟩ := EReal.exists_between_coe_real (finite x hx).lt_top
    have bound : ↑c * u x < ↑(b * c) :=
      (positiveScale_lt pos _ _).mpr (by rwa [mul_div_cancel_right₀ _ pos.ne'])
    exact bound.ne_top
  · intro x hx y hy
    obtain ⟨b,hb,by'⟩ := EReal.exists_between_coe_real hy
    exact (upper x hx _ ((positiveScale_lt pos _ _).mp hb)).mono
      fun z hz => ((positiveScale_lt pos _ _).mpr hz).trans by'

lemma p078_l30.positiveScale {s : Set ℂ} {u : ℂ → EReal} (h : p078_l30 s u)
    {c : ℝ} (pos : 0 < c) : p078_l30 s (fun x => ↑c * u x) := by
  obtain ⟨finite,upper⟩ := positiveScale_upper pos h.1 h.2.1
  refine ⟨finite,upper,?_⟩
  intro a r hr subset H continuous harmonic edge x hx
  have compare : HarmonicOnNhd (fun y => H y / c) (ball a r) := by
    simpa only [Pi.smul_def,smul_eq_mul,div_eq_inv_mul] using harmonic.const_smul (c := c⁻¹)
  exact (positiveScale_le pos _ _).mpr (h.2.2 a r hr subset _ (continuous.div_const c) compare
    (fun y hy => (positiveScale_le pos _ _).mp (edge y hy)) x hx)

-- A strict upper bound for u + v on a circle can be split into two
-- continuous upper bounds. Local constant choices form intervals.
private lemma splitBoundaryBound {s : Set ℂ} {u v : ℂ → EReal} {H : ℂ → ℝ}
    (compact : IsCompact s) (hu : UpperSemicontinuousOn u s) (hv : UpperSemicontinuousOn v s)
    (finite : ∀ x ∈ s, u x ≠ ⊤) (finiteV : ∀ x ∈ s, v x ≠ ⊤)
    (continuous : ContinuousOn H s)
    (strict : ∀ x ∈ s, u x + v x < ↑(H x)) :
    ∃ b : ℂ → ℝ, ContinuousOn b s ∧ ∀ x ∈ s, u x ≤ ↑(b x) ∧ v x ≤ ↑(H x - b x) := by
  classical
  letI : CompactSpace s := isCompact_iff_compactSpace.mp compact
  let choices (x : s) := {m : ℝ | u x ≤ ↑m ∧ v x ≤ ↑(H x - m)}
  have intervals (x : s) : Convex ℝ (choices x) := by
    rw [convex_iff_ordConnected]
    constructor
    intro a ha b hb m hm
    exact ⟨ha.1.trans (EReal.coe_le_coe hm.1),
      hb.2.trans (EReal.coe_le_coe (sub_le_sub_left hm.2 _))⟩
  have restrictUpper {w : ℂ → EReal} (hw : UpperSemicontinuousOn w s) :
      UpperSemicontinuous (fun x : s => w x) :=
    upperSemicontinuousOn_univ_iff.mp
      (hw.comp continuous_subtype_val.continuousOn (fun x _ => x.property))
  have nearby (x : s) : ∃ m, ∀ᶠ y in 𝓝 x, m ∈ choices y := by
    have bound : u x < ↑(H x) - v x :=
      (EReal.lt_sub_iff_add_lt (.inr (finite _ x.property))
        (.inl (finiteV _ x.property))).mpr (strict _ x.property)
    obtain ⟨m,left,right⟩ := EReal.exists_between_coe_real bound
    have below : v x < ↑(H x - m) := by
      rw [EReal.coe_sub,EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _)),add_comm]
      exact EReal.add_lt_of_lt_sub right
    obtain ⟨n,low,high⟩ := EReal.exists_between_coe_real below
    have cont : Continuous (fun y : s => H y - m) :=
      (continuousOn_iff_continuous_restrict.mp continuous).sub continuous_const
    refine ⟨m,?_⟩
    filter_upwards [restrictUpper hu x _ left,restrictUpper hv x _ low,
      cont.continuousAt (lt_mem_nhds (EReal.coe_lt_coe_iff.mp high))] with y hy hvy hy'
    exact ⟨hy.le,hvy.le.trans (EReal.coe_le_coe (le_of_lt hy'))⟩
  obtain ⟨b,hb⟩ := exists_continuous_forall_mem_convex_of_local_const intervals nearby
  let B (x : ℂ) := if h : x ∈ s then b ⟨x,h⟩ else 0
  refine ⟨B,continuousOn_iff_continuous_restrict.mpr ?_,?_⟩
  · have same : s.restrict B = b := by ext y; simp [B]
    rw [same]
    exact b.continuous
  · intro x hx
    simpa [choices,B,hx] using hb ⟨x,hx⟩

-- Replace the first boundary bound by its Poisson extension. The
-- difference from the harmonic majorant bounds the second summand.
lemma p078_l30.add {s : Set ℂ} {u v : ℂ → EReal} (hu : p078_l30 s u) (hv : p078_l30 s v) :
    p078_l30 s (fun x => u x + v x) := by
  refine ⟨fun x hx => EReal.add_ne_top (hu.1 _ hx) (hv.1 _ hx),
    hu.2.1.add' hv.2.1 (fun x hx =>
      EReal.continuousAt_add (.inl (hu.1 _ hx)) (.inr (hv.1 _ hx))),?_⟩
  intro a r hr subset H continuous harmonic edge x hx
  by_contra! above
  obtain ⟨k,larger,smaller⟩ := EReal.exists_between_coe_real above
  let δ := k - H x
  have positive : 0 < δ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp larger)
  let K := fun y => H y + δ
  have contK : ContinuousOn K (closedBall a r) := continuous.add continuousOn_const
  have harmK : HarmonicOnNhd K (ball a r) := harmonic.add (harmonicOnNhd_const δ)
  have circle : sphere a r ⊆ s := sphere_subset_closedBall.trans subset
  obtain ⟨b,contB,split⟩ := splitBoundaryBound (isCompact_sphere a r)
    (hu.2.1.mono circle) (hv.2.1.mono circle)
    (fun y hy => hu.1 y (circle hy)) (fun y hy => hv.1 y (circle hy))
    (contK.mono sphere_subset_closedBall)
    (fun y hy => (edge y hy).trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ positive)))
  obtain ⟨harmP,contP,trace⟩ := (exercise_2_4_6 hr contB).1
  rw [closure_ball _ hr.ne'] at contP
  rw [frontier_ball _ hr.ne'] at trace
  let P := discPoisson a r b
  have left : u x ≤ ↑(P x) := hu.2.2 a r hr subset P contP harmP
    (fun y hy => by rw [show P y = b y from trace hy]; exact (split y hy).1) x hx
  have right : v x ≤ ↑(K x - P x) := hv.2.2 a r hr subset (K - P) (contK.sub contP)
    (harmK.sub harmP) (fun y hy => by
      rw [Pi.sub_apply,show P y = b y from trace hy]
      exact (split y hy).2) x hx
  have bound := add_le_add left right
  have sum : P x + (K x - P x) = k := by unfold K δ; ring
  rw [← EReal.coe_add,sum] at bound
  exact smaller.not_ge bound

lemma p084_l03.positiveScale (h : p084_l03 U f) {c : ℝ} (pos : 0 < c) :
    p084_l03 U (fun x => ↑c * f x) := by
  obtain ⟨finite,upper⟩ := positiveScale_upper pos h.1 h.2.1
  exact ⟨finite,upper,fun a v => (h.2.2 a v).positiveScale pos⟩

lemma p084_l03.add (hf : p084_l03 U f) (hg : p084_l03 U g) :
    p084_l03 U (fun x => f x + g x) :=
  ⟨fun x hx => EReal.add_ne_top (hf.1 x hx) (hg.1 x hx),
    hf.2.1.add' hg.2.1 (fun x hx =>
      EReal.continuousAt_add (.inl (hf.1 x hx)) (.inr (hg.1 x hx))),
    fun a v => (hf.2.2 a v).add (hg.2.2 a v)⟩

theorem exercise_2_4_24 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : p084_l03 U f) (hg : p084_l03 U g) :
    p084_l03 U (fun x => ↑a * f x + ↑b * g x) :=
  (hf.positiveScale ha).add (hg.positiveScale hb)
abbrev PlurisubharmonicPositiveCombination := @exercise_2_4_24

end PositiveCombinations

section WeightedSeries

variable {D : Set ℂ}

-- For a decreasing family it suffices to compare one member with
-- each strict harmonic majorant. Compactness makes the choice uniform
-- over the boundary circle.
lemma p078_l30.decreasingInf {ι : Type*} [SemilatticeSup ι] [OrderBot ι]
    {w : ι → ℂ → EReal} (opened : IsOpen D)
    (sub : ∀ s, p078_l30 D (w s)) (decreases : ∀ z ∈ D, Antitone (fun s => w s z)) :
    p078_l30 D (fun z => ⨅ s, w s z) := by
  refine p082_l21 (fun z hz =>
      ((iInf_le (fun s => w s z) ⊥).trans_lt ((sub ⊥).1 _ hz).lt_top).ne)
    (upperSemicontinuousOn_iInf fun s => (sub s).2.1) ?_
  intro a r radius subset V openV across H harmonic edge x hx
  by_contra! above
  obtain ⟨k,larger,smaller⟩ := EReal.exists_between_coe_real above
  let δ := k - H x
  have positive : 0 < δ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp larger)
  let K := fun y => H y + δ
  have cont : ContinuousOn K V := harmonic.continuousOn.add continuousOn_const
  have harm : HarmonicOnNhd K V := harmonic.add (harmonicOnNhd_const δ)
  let patches (s : ι) := {z | z ∈ D ∧ z ∈ V ∧ w s z < ↑(K z)}
  have openPatch (s) : IsOpen (patches s) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz,inside,strict⟩
    obtain ⟨b,left,right⟩ := EReal.exists_between_coe_real strict
    have upper := (sub s).2.1 z hz _ left
    rw [opened.nhdsWithin_eq hz] at upper
    have lower := (cont.continuousAt (openV.mem_nhds inside)).eventually
      (lt_mem_nhds (EReal.coe_lt_coe_iff.mp right))
    filter_upwards [opened.mem_nhds hz,openV.mem_nhds inside,upper,lower]
      with y hy hv below greater
    exact ⟨hy,hv,below.trans (EReal.coe_lt_coe_iff.mpr greater)⟩
  have covers : sphere a r ⊆ ⋃ s, patches s := by
    intro z hz
    have gap := (edge z hz).trans_lt
      (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right (H z) positive))
    obtain ⟨s,hs⟩ := iInf_lt_iff.mp gap
    exact mem_iUnion.mpr ⟨s,subset (sphere_subset_closedBall hz),
      across (sphere_subset_closedBall hz),hs⟩
  have increasing : Monotone patches := by
    intro s t st z hz
    exact ⟨hz.1,hz.2.1,(decreases z hz.1 st).trans_lt hz.2.2⟩
  obtain ⟨s,hs⟩ := (isCompact_sphere a r).elim_directed_cover patches openPatch covers
    increasing.directed_le
  have bound := (sub s).2.2 a r radius subset K (cont.mono across)
    (harm.mono (ball_subset_closedBall.trans across)) (fun _ hz => (hs hz).2.2.le) x hx
  have equal : K x = k := by unfold K δ; ring
  rw [equal] at bound
  exact smaller.not_ge ((iInf_le (fun s => w s x) s).trans bound)

-- Add the upper bound for the omitted terms to each partial sum.
-- The corrected sums decrease, and the added real tail tends to zero.
private lemma weightedSeriesOnDisc {u : ℕ → ℂ → EReal} (opened : IsOpen D)
    (sub : ∀ i, p078_l30 D (u i)) {M : ℝ} (bound : ∀ i, ∀ z ∈ D, u i z ≤ ↑M)
    {c : ℕ → ℝ} (pos : ∀ i, 0 < c i) (finite : Summable c) :
    ∃ F : ℂ → EReal, p078_l30 D F ∧ ∀ z ∈ D, HasSum (fun i => ↑(c i) * u i z) (F z) := by
  let partialSum (s : Finset ℕ) (z : ℂ) := ∑ i ∈ s, ↑(c i) * u i z
  let tail (s : Finset ℕ) := ((∑' i, c i) - ∑ i ∈ s, c i) * M
  let w (s : Finset ℕ) (z : ℂ) := partialSum s z + ↑(tail s)
  have subsum (s : Finset ℕ) : p078_l30 D (partialSum s) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa [partialSum] using (subharmonic_of_harmonic (U := D) (harmonicOnNhd_const 0))
    | @insert i s hi ih =>
      have add := ((sub i).positiveScale (pos i)).add ih
      simpa only [partialSum,Finset.sum_insert hi] using add
  have corrected (s) : p078_l30 D (w s) :=
    (subsum s).add (subharmonic_of_harmonic (harmonicOnNhd_const (tail s)))
  have decreasing (z) (hz : z ∈ D) : Antitone (fun s => w s z) := by
    rw [Finset.antitone_iff_forall_insert_le]
    intro s i hi
    have term : ↑(c i) * u i z ≤ ↑(c i * M) := by
      rw [positiveScale_le (pos i),mul_div_cancel_left₀ _ (pos i).ne']
      exact bound i z hz
    have adjust : c i * M + tail (insert i s) = tail s := by
      unfold tail
      rw [Finset.sum_insert hi]
      ring
    unfold w partialSum
    rw [Finset.sum_insert hi,add_comm (↑(c i) * u i z),add_assoc]
    exact add_le_add le_rfl ((add_le_add term le_rfl).trans (by
      rw [← EReal.coe_add,adjust]))
  let F (z) := ⨅ s, w s z
  refine ⟨F,p078_l30.decreasingInf opened corrected decreasing,?_⟩
  intro z hz
  have converge : Tendsto (fun s => w s z) atTop (𝓝 (F z)) :=
    tendsto_atTop_iInf (decreasing z hz)
  have vanish : Tendsto tail atTop (𝓝 0) := by
    have series : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, c i) atTop (𝓝 (∑' i, c i)) :=
      finite.hasSum
    have total : Tendsto (fun _ : Finset ℕ => ∑' i, c i) atTop (𝓝 (∑' i, c i)) :=
      tendsto_const_nhds
    simpa [tail] using (total.sub series).mul_const M
  have small : Tendsto (fun s => (↑(tail s) : EReal)) atTop (𝓝 0) := by
    simpa using EReal.tendsto_coe.mpr vanish
  have cont := EReal.continuousAt_add (p := (F z,0)) (.inr (by simp)) (.inr (by simp))
  have negSmall := small.neg
  rw [neg_zero] at negSmall
  have limit : Tendsto (fun s => w s z + -↑(tail s)) atTop (𝓝 (F z + 0)) :=
    cont.tendsto.comp (converge.prodMk_nhds negSmall)
  rw [add_zero] at limit
  refine limit.congr fun s => ?_
  unfold w partialSum
  rw [add_assoc,← EReal.coe_neg,← EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero]

theorem exercise_2_4_16 {u : ℕ → ℂ → EReal} (opened : IsOpen D)
    (sub : ∀ i, p078_l30 D (u i))
    (bounded : ∀ K, IsCompact K → K ⊆ D → ∃ M : ℝ, ∀ i, ∀ z ∈ K, u i z ≤ ↑M)
    {c : ℕ → ℝ} (pos : ∀ i, 0 < c i) (finite : Summable c) :
    (∀ z ∈ D, Summable (fun i => ↑(c i) * u i z)) ∧
    p078_l30 D (fun z => ∑' i, ↑(c i) * u i z) := by
  have around (z) (hz : z ∈ D) : ∃ r : ℝ, 0 < r ∧ ball z r ⊆ D ∧
      ∃ F : ℂ → EReal, p078_l30 (ball z r) F ∧
        ∀ y ∈ ball z r, HasSum (fun i => ↑(c i) * u i y) (F y) := by
    obtain ⟨r,hr,subset⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds hz)
    obtain ⟨M,bound⟩ := bounded _ (isCompact_closedBall z r) subset
    have inside := ball_subset_closedBall.trans subset
    exact ⟨r,hr,inside,weightedSeriesOnDisc isOpen_ball (fun i => (sub i).mono inside)
      (fun i _ hy => bound i _ (ball_subset_closedBall hy)) pos finite⟩
  constructor
  · intro z hz
    obtain ⟨_,hr,_,_,_,series⟩ := around z hz
    exact (series z (mem_ball_self hr)).summable
  · apply (p082_l11 opened).mpr
    intro z hz
    obtain ⟨r,hr,subset,F,localSub,series⟩ := around z hz
    refine ⟨ball z r,isOpen_ball,mem_ball_self hr,subset,?_⟩
    refine ⟨fun y hy => (series y hy).tsum_eq.trans_ne (localSub.1 _ hy),?_,?_⟩
    · intro y hy b hb
      simp only [(series y hy).tsum_eq] at hb
      filter_upwards [self_mem_nhdsWithin,localSub.2.1 y hy b hb] with w hw below
      simpa only [(series w hw).tsum_eq] using below
    · intro a ρ hρ inside H cont harm edge y hy
      simp only [(series y (inside (ball_subset_closedBall hy))).tsum_eq]
      refine localSub.2.2 a ρ hρ inside H cont harm (fun w hw => ?_) y hy
      rw [← (series w (inside (sphere_subset_closedBall hw))).tsum_eq]
      exact edge w hw
abbrev SummablePositiveSubharmonicSeries := @exercise_2_4_16

end WeightedSeries

lemma support_psh {u : E → ℝ} (o : IsOpen U) (c : ContinuousOn u U)
    (h : ∀ p ∈ U, ∃ F : E → ℂ, DifferentiableOn ℂ F U ∧ (F p).re = u p ∧
      ∀ z ∈ U, (F z).re ≤ u z) : p084_l03 U (fun z => u z) := by
  have co := (continuous_coe_real_ereal.comp_continuousOn c).upperSemicontinuousOn
  refine ⟨fun _ _ => EReal.coe_ne_top _,co,fun a b =>
    ⟨fun _ _ => EReal.coe_ne_top _,co.comp (line_diff a b).continuous.continuousOn
      (fun _ hz => hz),?_⟩⟩
  intro x r hr s v cv hv e y hy
  obtain ⟨F,d,eq,bd⟩ := h (line a b y) (s (ball_subset_closedBall hy))
  have k := (p083_l43 o d a b).1
  have q := disc_comparison hr (k.continuousOn.mono s) cv
    (k.mono (ball_subset_closedBall.trans s)) hv (fun z hz =>
      (bd _ (s (sphere_subset_closedBall hz))).trans (EReal.coe_le_coe_iff.mp (e z hz))) y hy
  exact EReal.coe_le_coe (eq ▸ q)

theorem p086_l63 (o : IsOpen U) (hf : p084_l03 U f) (a : ℝ) :
    p084_l03 U (fun x => f x ⊔ (a : EReal)) :=
  hf.sup (support_psh o continuousOn_const
    (fun _ _ => ⟨fun _ => ↑a,differentiableOn_const _,rfl,fun _ _ => le_rfl⟩))
abbrev LowerTruncation := @p086_l63

def logValue (z : ℂ) : EReal := if z = 0 then ⊥ else ↑(Real.log ‖z‖)

lemma logValue_lt (z : ℂ) (b : ℝ) : logValue z < b ↔ ‖z‖ < Real.exp b := by
  by_cases hz : z = 0
  · simp [hz,logValue,Real.exp_pos]
  rw [logValue,if_neg hz,EReal.coe_lt_coe_iff,Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz)]

lemma log_usc {F : E → ℂ} (h : ContinuousOn F U) :
    UpperSemicontinuousOn (logValue ∘ F) U := by
  intro z hz y hy
  obtain ⟨b,hb,be⟩ := EReal.exists_between_coe_real hy
  exact ((h z hz).norm.eventually (gt_mem_nhds ((logValue_lt _ _).mp hb))).mono
    fun w hw => ((logValue_lt _ _).mpr hw).trans be

lemma log_modulus_psh {F : E → ℂ} (o : IsOpen U) (d : DifferentiableOn ℂ F U) :
    p084_l03 U (logValue ∘ F) := by
  have nt (z : E) (_ : z ∈ U) : logValue (F z) ≠ ⊤ := by unfold logValue; split <;> simp
  refine ⟨nt,log_usc d.continuousOn,fun a b => ?_⟩
  let W := line a b ⁻¹' U
  let H := F ∘ line a b
  have w : IsOpen W := o.preimage (line_diff a b).continuous
  have dh : DifferentiableOn ℂ H W :=
    d.comp (line_diff a b).differentiableOn (fun _ hz => hz)
  apply local_subharmonic (fun _ hz => nt _ hz) (log_usc dh.continuousOn)
  intro x hx hn
  have ne : H x ≠ 0 := fun e => hn (show logValue (H x) = ⊥ by simp [logValue,e])
  have wo : IsOpen {z ∈ W | H z ≠ 0} := by
    simpa only [mem_compl_iff,mem_singleton_iff] using!
      dh.continuousOn.isOpen_inter_preimage w (isClosed_singleton (x := (0:ℂ))).isOpen_compl
  refine ⟨_,wo,⟨hx,ne⟩,sep_subset _ _,?_⟩
  have k := Chapter00.p010_l17 w dh
  have s := subharmonic_of_harmonic k
  refine ⟨fun z hz => nt _ hz.1,(log_usc dh.continuousOn).mono (sep_subset _ _),?_⟩
  intro c r hr t g cg hg e z hz
  change logValue (H z) ≤ g z
  rw [logValue,if_neg (t (ball_subset_closedBall hz)).2]
  apply s.2.2 c r hr t g cg hg _ z hz
  intro y hy
  have q : logValue (H y) ≤ g y := e y hy
  rwa [logValue,if_neg (t (sphere_subset_closedBall hy)).2] at q

theorem exercise_2_4_23_a {n : ℕ} {U : Set (Space n)} {F : Space n → ℂ} (o : IsOpen U)
    (d : DifferentiableOn ℂ F U) :
    definition_2_4_8 {z ∈ U | F z ≠ 0} (fun z => Real.log ‖F z‖) ∧
      p084_l03 U (logValue ∘ F) := by
  refine ⟨⟨?_,fun a b => ?_⟩,log_modulus_psh o d⟩
  · intro x hx
    have da : ContDiffAt ℝ 2 F x :=
      ((proposition_1_1_3 o (of_joint o d)).1.contDiffAt (o.mem_nhds hx.1)).of_le (WithTop.coe_le_coe.mpr le_top)
    exact ((da.norm ℂ hx.2).log (norm_ne_zero_iff.mpr hx.2)).contDiffWithinAt
  · exact Chapter00.p010_l17 (o.preimage (line_diff a b).continuous)
      (d.comp (line_diff a b).differentiableOn (fun _ hz => hz))
abbrev LogModulusPotential := @exercise_2_4_23_a

section LogarithmicSeries

-- Index n in Lean corresponds to n+1 in the book.
def dyadicWeight (n : ℕ) := ((2 : ℝ)⁻¹)^(n+1)

def logarithmicPotential (p : ℕ → ℂ) (z : ℂ) : EReal :=
  ∑' n, ↑(dyadicWeight n) * logValue (z - p n)

lemma dyadicWeight_pos (n : ℕ) : 0 < dyadicWeight n := by
  unfold dyadicWeight
  positivity

lemma dyadicWeight_summable : Summable dyadicWeight := by
  have geometric := summable_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  unfold dyadicWeight
  simp_rw [pow_succ]
  exact geometric.mul_right 2⁻¹

-- The local bound only needs boundedness of the poles. In particular
-- a pole may lie on the boundary, as in part (b).
lemma boundedPolesPotential {p : ℕ → ℂ} (bounded : Bornology.IsBounded (range p)) :
    (∀ z : ℂ, Summable (fun n => ↑(dyadicWeight n) * logValue (z - p n))) ∧
    p078_l30 univ (logarithmicPotential p) := by
  let u (i : ℕ) (z : ℂ) := logValue (z - p i)
  have sub (i) : p078_l30 univ (u i) := by
    have translate : DifferentiableOn ℂ (fun z => z - p i) univ := by fun_prop
    simpa [line,Function.comp_def,u] using (log_modulus_psh isOpen_univ translate).2.2 0 1
  have upper (K : Set ℂ) (compact : IsCompact K) (_ : K ⊆ univ) :
      ∃ M : ℝ, ∀ i, ∀ z ∈ K, u i z ≤ ↑M := by
    obtain ⟨A,ha⟩ := compact.isBounded.exists_norm_le
    obtain ⟨B,hb⟩ := bounded.exists_norm_le
    refine ⟨A + B + 1,?_⟩
    intro i z hz
    apply le_of_lt
    unfold u
    rw [logValue_lt]
    have norm := (norm_sub_le z (p i)).trans (add_le_add (ha z hz) (hb _ (mem_range_self i)))
    linarith [Real.add_one_le_exp (A + B + 1)]
  obtain ⟨series,harm⟩ := exercise_2_4_16 isOpen_univ sub upper dyadicWeight_pos dyadicWeight_summable
  exact ⟨fun z => series z (mem_univ _),harm⟩

theorem exercise_2_4_17_a {D : Set ℂ} (bounded : Bornology.IsBounded D)
    {p : ℕ → ℂ} (inside : ∀ i, p i ∈ D) : p078_l30 D (logarithmicPotential p) :=
  (boundedPolesPotential (bounded.subset (range_subset_iff.mpr inside))).2.mono (subset_univ D)
abbrev DyadicLogarithmicPotential := @exercise_2_4_17_a

-- A pole forces every later partial sum to be minus infinity. This
-- argument also works for repeated poles.
lemma logarithmicPotential_at_pole (p : ℕ → ℂ) (n : ℕ) :
    logarithmicPotential p (p n) = ⊥ := by
  let term (i : ℕ) := ↑(dyadicWeight i) * logValue (p n - p i)
  have pole : term n = ⊥ := by
    simp [term,logValue,EReal.coe_mul_bot_of_pos (dyadicWeight_pos n)]
  have series : HasSum term ⊥ := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({n} : Finset ℕ)] with s hs
    have inside : n ∈ s := hs (Finset.mem_singleton_self n)
    change (⊥ : EReal) = ∑ i ∈ s, term i
    rw [← Finset.add_sum_erase s term inside,pole,EReal.bot_add]
  exact series.tsum_eq

-- Off the poles an absolutely summable real series gives the same
-- value in the extended reals. Use finite sums before passing to the limit.
lemma logarithmicPotential_finite {p : ℕ → ℂ} {z : ℂ} (away : ∀ i, z ≠ p i)
    (series : Summable (fun i => dyadicWeight i * Real.log ‖z - p i‖)) :
    logarithmicPotential p z ≠ ⊥ := by
  let term (i) := dyadicWeight i * Real.log ‖z - p i‖
  have cast (s : Finset ℕ) :
      (↑(∑ i ∈ s, term i) : EReal) = ∑ i ∈ s, ↑(dyadicWeight i) * logValue (z - p i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,EReal.coe_add,ih]
      simp [term,logValue,sub_ne_zero.mpr (away i)]
  have finite : HasSum (fun i => ↑(dyadicWeight i) * logValue (z - p i))
      (↑(∑' i, term i) : EReal) := by
    have realSum : HasSum term (∑' i, term i) := series.hasSum
    exact (EReal.tendsto_coe.mpr realSum).congr cast
  exact finite.tsum_eq.trans_ne (EReal.coe_ne_bot _)

def reciprocalPole (i : ℕ) : ℂ := ↑((1 : ℝ) / (i + 1 : ℝ))

theorem exercise_2_4_17_b :
    ¬ ContinuousWithinAt (logarithmicPotential reciprocalPole) (ball (0 : ℂ) 1) 0 := by
  have geometric : Summable (fun i : ℕ => (i : ℝ) * dyadicWeight i) := by
    have s := summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(2 : ℝ)⁻¹‖ < 1)
    simpa [dyadicWeight,pow_succ,mul_assoc] using s.mul_right (2 : ℝ)⁻¹
  have away (i) : (0 : ℂ) ≠ reciprocalPole i := by
    unfold reciprocalPole
    exact Ne.symm (ofReal_ne_zero.mpr (by positivity))
  have finite : logarithmicPotential reciprocalPole 0 ≠ ⊥ := by
    apply logarithmicPotential_finite away
    apply Summable.of_norm_bounded geometric
    intro i
    have positive : 0 < (i : ℝ) + 1 := by positivity
    have lower : 0 ≤ Real.log (i + 1 : ℝ) := Real.log_nonneg (by simp)
    have upper : Real.log (i + 1 : ℝ) ≤ i := by
      simpa using Real.log_le_sub_one_of_pos positive
    simp only [zero_sub,norm_neg,reciprocalPole,Complex.norm_real,Real.norm_eq_abs,
      one_div,abs_of_pos (inv_pos.mpr positive),Real.log_inv,abs_mul,abs_neg,
      abs_of_pos (dyadicWeight_pos i),abs_of_nonneg lower]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right upper (dyadicWeight_pos i).le
  have limit : Tendsto reciprocalPole atTop (𝓝 (0 : ℂ)) := by
    unfold reciprocalPole
    simpa only [Function.comp_def,ofReal_zero] using
      (continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  intro continuous
  have along := (continuous.continuousAt (ball_mem_nhds _ one_pos)).tendsto.comp limit
  have poles : Tendsto (logarithmicPotential reciprocalPole ∘ reciprocalPole) atTop (𝓝 ⊥) :=
    tendsto_const_nhds.congr (fun i => (logarithmicPotential_at_pole _ i).symm)
  exact finite (tendsto_nhds_unique along poles)
abbrev ReciprocalPoleDiscontinuity := exercise_2_4_17_b

open MeasureTheory in
-- In polar coordinates the factor r from area measure cancels the
-- singularity in log r. One fixed disc contains every translated point.
lemma logarithmicPotential_finite_ae {D : Set ℂ} (bounded : Bornology.IsBounded D)
    {p : ℕ → ℂ} (inside : ∀ i, p i ∈ D) :
    ∀ᵐ z ∂volume, z ∈ D → logarithmicPotential p z ≠ ⊥ := by
  obtain ⟨A,bound⟩ := bounded.exists_norm_le
  let R := A + A + 1
  let kernel := (ball (0 : ℂ) R).indicator (fun w => Real.log ‖w‖)
  have integral : Integrable kernel volume := by
    unfold kernel
    apply (integrable_indicator_iff measurableSet_ball).mpr
    rw [integrableOn_fun_norm_addHaar volume (f := Real.log)]
    simpa [finrank_real_complex,smul_eq_mul] using
      (Real.continuous_mul_log.integrableOn_Icc (a := 0) (b := R) (μ := volume)).mono_set Ioo_subset_Icc_self
  let terms (i : ℕ) := dyadicWeight i • (kernel ∘ (· - p i))
  have measurable (i) : AEStronglyMeasurable (terms i) volume :=
    (integral.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_sub_right volume (p i))).const_smul _
  have mass (i) : eLpNorm (terms i) 1 volume =
      ‖dyadicWeight i‖ₑ * eLpNorm kernel 1 volume := by
    unfold terms
    rw [eLpNorm_const_smul,eLpNorm_comp_measurePreserving integral.aestronglyMeasurable
      (measurePreserving_sub_right volume (p i))]
  have total : ∑' i, eLpNorm (terms i) 1 volume ≠ ⊤ := by
    simp_rw [mass]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top
      (tsum_enorm_ne_top_iff_summable_norm.mpr dyadicWeight_summable.norm)
      (memLp_one_iff_integrable.mpr integral).2.ne
  have outside : ∀ᵐ z ∂volume, z ∉ range p := by
    rw [ae_iff]
    simp only [not_not,setOf_mem_eq]
    exact (countable_range p).measure_zero volume
  filter_upwards [outside,summable_norm_of_tsum_eLpNorm_ne_top le_rfl measurable total]
    with z away series
  intro hz
  apply logarithmicPotential_finite (fun i eq => away ⟨i,eq.symm⟩)
  refine series.of_norm.congr (fun i => ?_)
  have within : z - p i ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add (bound z hz) (bound _ (inside i))))
      (lt_add_of_pos_right _ one_pos)
  simp only [terms,Pi.smul_apply,Function.comp_apply,kernel,indicator_of_mem within,smul_eq_mul]

theorem exercise_2_4_17_c {D : Set ℂ} (opened : IsOpen D) (bounded : Bornology.IsBounded D)
    {p : ℕ → ℂ} (inside : ∀ i, p i ∈ D) (dense : D ⊆ closure (range p)) :
    D ⊆ closure {z ∈ D | ¬ ContinuousWithinAt (logarithmicPotential p) D z} := by
  have finite := MeasureTheory.Measure.dense_of_ae (logarithmicPotential_finite_ae bounded inside)
  intro x hx
  apply mem_closure_iff_nhds.mpr
  intro V near
  obtain ⟨z,⟨hz,hD⟩,good⟩ := mem_closure_iff_nhds.mp (finite x) _
    (inter_mem near (opened.mem_nhds hx))
  refine ⟨z,hz,hD,?_⟩
  intro cont
  have value : logarithmicPotential p z ≠ ⊥ := good hD
  have above := (cont.continuousAt (opened.mem_nhds hD)).eventually (lt_mem_nhds value.bot_lt)
  obtain ⟨_,strict,i,rfl⟩ := mem_closure_iff_nhds.mp (dense hD) _ above
  exact strict.ne (logarithmicPotential_at_pole p i).symm
abbrev DensePoleDiscontinuities := @exercise_2_4_17_c

end LogarithmicSeries

theorem exercise_2_4_23_b {F : E → ℂ} (o : IsOpen U) (d : DifferentiableOn ℂ F U)
    {η : ℝ} (e : 0 < η) : p084_l03 U (fun z => ↑(‖F z‖ ^ η)) := by
  have c := (continuous_coe_real_ereal.comp_continuousOn
    (d.continuousOn.norm.rpow_const (p := η) (fun _ _ => Or.inr e.le))).upperSemicontinuousOn
  refine ⟨fun _ _ => EReal.coe_ne_top _,c,fun a b =>
    ⟨fun _ _ => EReal.coe_ne_top _,c.comp (line_diff a b).continuous.continuousOn
      (fun _ hz => hz),?_⟩⟩
  intro x r hr s g cg hg edge z hz
  let f := F ∘ line a b
  have m (y) (hy : y ∈ sphere x r) : ‖f y‖ ^ η ≤ g y := EReal.coe_le_coe_iff.mp (edge y hy)
  apply EReal.coe_le_coe
  change ‖f z‖ ^ η ≤ g z
  by_cases nz : f z = 0
  · rw [nz,norm_zero,Real.zero_rpow e.ne']
    exact disc_comparison hr continuousOn_const cg (harmonicOnNhd_const 0) hg
      (fun y hy => (Real.rpow_nonneg (norm_nonneg _) η).trans (m y hy)) z hz
  let A := ‖f z‖ ^ η
  have p := norm_pos_iff.mpr nz
  have hA : 0 < A := Real.rpow_pos_of_pos p η
  let h (y : ℂ) := Real.log ‖f z‖ + η⁻¹ * (A⁻¹ * g y - 1)
  have ch : ContinuousOn h (closedBall x r) := by unfold h; fun_prop
  have hh : HarmonicOnNhd h (ball x r) :=
    (harmonicOnNhd_const _).add (((hg.const_smul (c := A⁻¹)).sub
      (harmonicOnNhd_const 1)).const_smul (c := η⁻¹))
  have bd (y) (hy : y ∈ sphere x r) : logValue (f y) ≤ h y := by
    by_cases n : f y = 0
    · simp [logValue,n]
    unfold h; rw [logValue,if_neg n,EReal.coe_le_coe_iff,← sub_le_iff_le_add',le_inv_mul_iff₀ e]
    have t := Real.log_le_sub_one_of_pos
      (div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr n) η) hA)
    unfold A at t
    rw [Real.log_div (Real.rpow_pos_of_pos (norm_pos_iff.mpr n) _).ne' hA.ne',
      Real.log_rpow (norm_pos_iff.mpr n),Real.log_rpow p,div_eq_inv_mul] at t
    rw [mul_sub]
    exact t.trans (sub_le_sub (mul_le_mul_of_nonneg_left (m y hy) (inv_pos.mpr hA).le) le_rfl)
  have t : logValue (f z) ≤ h z :=
    ((log_modulus_psh o d).2.2 a b).2.2 x r hr s h ch hh bd z hz
  unfold h at t; rw [logValue,if_neg nz,EReal.coe_le_coe_iff] at t
  have q : 0 ≤ η⁻¹ * (A⁻¹ * g z - 1) := by linarith
  have b := sub_nonneg.mp (nonneg_of_mul_nonneg_right q (inv_pos.mpr e))
  simpa using (le_inv_mul_iff₀ hA).mp b
abbrev PositiveModulusPower := @exercise_2_4_23_b

theorem exercise_2_4_7 :
    ¬ ∃ u : ℂ → ℝ, HarmonicOnNhd u (ball 0 1 \ {0}) ∧
      ContinuousOn u (closedBall 0 1) ∧ u 0 = 1 ∧ ∀ z ∈ sphere (0:ℂ) 1, u z = 0 := by
  rintro ⟨u,hu,cu,e,b⟩
  have c0 := cu.continuousAt (closedBall_mem_nhds _ one_pos)
  obtain ⟨x,hx,hp,ne⟩ := ((show ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ ball 0 1 from
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 one_pos)).and
    (((c0.eventually (lt_mem_nhds (show 0 < u 0 by rw [e]; norm_num))).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  let t := (1 - Real.log ‖x‖) / u x
  let f (z : ℂ) := logValue z + (↑(t * u z) : EReal)
  have lc : UpperSemicontinuousOn f (closure (ball 0 1)) := by
    rw [closure_ball _ one_ne_zero]
    exact usc_translate (log_usc continuous_id.continuousOn) (continuousOn_const.mul cu)
  have h : f x ≤ 0 := by
    refine local_maximum isOpen_ball isBounded_ball lc ?_ ?_ x hx
    · intro z hz pos
      have nz : z ≠ 0 := by rintro rfl; simp [f,logValue] at pos
      let V := ball (0:ℂ) 1 \ {0}
      have hlog : p078_l30 V logValue := by
        have sh := log_modulus_psh (U := ball (0:ℂ) 1) (F := id) isOpen_ball
          differentiableOn_id
        have l := sh.2.2 0 1
        simp [line,Function.comp_def] at l
        exact l.mono (fun y hy => by simpa [line] using hy.1)
      exact ⟨V,isOpen_ball.sdiff isClosed_singleton,⟨hz,nz⟩,sdiff_subset,
        translate hlog (hu.const_smul (c := t))⟩
    · rw [frontier_ball _ one_ne_zero]
      intro z hz
      have a : ‖z‖ = 1 := by simpa using mem_sphere.mp hz
      simp [f,logValue,b z hz,a,norm_ne_zero_iff.mp (a.trans_ne one_ne_zero)]
  have nx : x ≠ 0 := ne
  have q : t * u x = 1 - Real.log ‖x‖ := div_mul_cancel₀ _ hp.ne'
  unfold f at h; rw [logValue,if_neg nx,q,← EReal.coe_add,
    show Real.log ‖x‖ + (1 - Real.log ‖x‖) = 1 by ring] at h
  norm_num at h
  exact not_le_of_gt zero_lt_one h
abbrev PuncturedDirichletFailure := exercise_2_4_7

section Smoothing
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def p086_l04 (C : ℝ) (x : G) := C * expNegInvGlue (1 - ‖x‖^2)
abbrev RadialBump := @p086_l04

def p086_l11 [FiniteDimensional ℂ G] (C ε : ℝ) (x : G) :=
  (ε ^ (2 * Module.finrank ℂ G))⁻¹ * p086_l04 C (ε⁻¹ • x)
abbrev ScaledBump := @p086_l11

theorem exercise_2_4_25 (C : ℝ) : ContDiff ℝ ∞ (p086_l04 (G := G) C) :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℂ)))
abbrev SmoothBump := @exercise_2_4_25

theorem p086_l14 [FiniteDimensional ℂ G] {C ε : ℝ} (c : 0 < C) (e : 0 < ε) :
    ContDiff ℝ ∞ (p086_l11 (G := G) C ε) ∧
    (∀ x : G, 0 ≤ p086_l11 C ε x) ∧
    Function.support (p086_l11 (G := G) C ε) = ball 0 ε ∧
    HasCompactSupport (p086_l11 (G := G) C ε) := by
  have s : Function.support (p086_l11 (G := G) C ε) = ball 0 ε := by
    ext x
    have q : ‖ε⁻¹ • x‖^2 < 1 ↔ ‖x‖ < ε := by
      rw [sq_lt_one_iff_abs_lt_one,abs_norm,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr e),inv_mul_lt_iff₀ e,mul_one]
    simp only [sq_lt_one_iff_abs_lt_one,abs_norm] at q
    simp [Function.mem_support,p086_l11,p086_l04,e.ne',c.ne',sub_nonpos,q]
  refine ⟨contDiff_const.mul ((exercise_2_4_25 C).comp (by fun_prop)),fun x =>
    mul_nonneg (by positivity) (mul_nonneg c.le (expNegInvGlue.nonneg _)),s,?_⟩
  rw [HasCompactSupport,tsupport,s,closure_ball _ e.ne']
  exact isCompact_closedBall _ _

abbrev BumpSupport := @p086_l14

open MeasureTheory in
theorem p086_l16 [FiniteDimensional ℂ G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsAddHaarMeasure μ] :
    ∃ C : ℝ, 0 < C ∧ (∫ x, p086_l04 C x ∂μ) = 1 ∧
      ∀ ε : ℝ, 0 < ε → (∫ x, p086_l11 C ε x ∂μ) = 1 := by
  -- The unnormalized bump is positive at the origin. Compact support
  -- makes its integral finite, so its reciprocal is the desired C.
  let g := p086_l04 (G := G) 1
  have cont : Continuous g := (exercise_2_4_25 1).continuous
  have support : Function.support g = ball 0 1 ∧ HasCompactSupport g := by
    have unscaled : p086_l11 (G := G) 1 1 = g := by
      funext x
      simp [p086_l11,g]
    rw [← unscaled]
    exact (p086_l14 one_pos one_pos).2.2
  have nonneg : 0 ≤ g := fun x => mul_nonneg zero_le_one (expNegInvGlue.nonneg _)
  have origin : g 0 ≠ 0 := by
    change (0 : G) ∈ Function.support g
    rw [support.1]
    exact mem_ball_self one_pos
  have mass : 0 < ∫ x, g x ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero cont (cont.integrable_of_hasCompactSupport
      support.2) nonneg origin
  let C := (∫ x, g x ∂μ)⁻¹
  have unit : (∫ x, p086_l04 C x ∂μ) = 1 := by
    have scale : p086_l04 (G := G) C = fun x => C * g x := by
      funext x
      simp [g,p086_l04]
    rw [scale,integral_const_mul]
    exact inv_mul_cancel₀ mass.ne'
  refine ⟨C,inv_pos.mpr mass,unit,?_⟩
  intro ε positive
  -- The dilation acts in real dimension 2n.
  unfold p086_l11
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg μ _ positive.le,unit,
    ← Module.finrank_mul_finrank ℝ ℂ,finrank_real_complex,smul_eq_mul,mul_one]
  exact inv_mul_cancel₀ (pow_ne_zero _ positive.ne')
abbrev UnitMassRadialBump := @p086_l16

section Mollification

open MeasureTheory

variable [FiniteDimensional ℂ G] [MeasurableSpace G] [BorelSpace G]

def truncatedData (f : G → EReal) (ε : ℝ) (z : G) :=
  (f z ⊔ ↑(-1 / ε)).toReal

-- Strict distance greater than ε means that a slightly larger closed
-- ball is still contained in U. This formulation also works for U = univ.
def innerRegion (U : Set G) (ε : ℝ) := {z | ∃ r : ℝ, ε < r ∧ closedBall z r ⊆ U}

def mollified (μ : Measure G) (f : G → EReal) (C ε : ℝ) (z : G) :=
  ∫ w, truncatedData f ε w * p086_l11 C ε (z - w) ∂μ

-- The same bound applies after pullback to a circle or a product
-- of an interval with a ball, with the corresponding measure.
lemma truncatedData_integrable {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {U : Set X} {f : X → EReal} (finite : ∀ z ∈ U, f z ≠ ⊤)
    (upper : UpperSemicontinuousOn f U) (ε : ℝ)
    {K : Set X} (compact : IsCompact K) (nonempty : K.Nonempty) (subset : K ⊆ U) :
    IntegrableOn (truncatedData f ε) K μ := by
  let data (z) := f z ⊔ (↑(-1 / ε) : EReal)
  have upperK : UpperSemicontinuousOn data K :=
    (upper.mono subset).sup continuousOn_const.upperSemicontinuousOn
  have measurable : Measurable (fun z : K => truncatedData f ε z) := by
    have restricted : UpperSemicontinuous (fun z : K => data z) :=
      upperSemicontinuousOn_univ_iff.mp
        (upperK.comp continuous_subtype_val.continuousOn (fun z _ => z.property))
    exact measurable_ereal_toReal.comp restricted.measurable
  obtain ⟨a,ha,maximal⟩ := exercise_2_4_1 compact nonempty upperK
  have above (z) (hz : z ∈ K) : data z ≠ ⊤ :=
    (sup_lt_iff.mpr ⟨(finite z (subset hz)).lt_top,(EReal.coe_ne_top _).lt_top⟩).ne
  have below (z) : data z ≠ ⊥ :=
    ((EReal.coe_ne_bot (-1 / ε)).bot_lt.trans_le le_sup_right).ne'
  refine IntegrableOn.of_bound compact.measure_lt_top
    (aemeasurable_restrict_of_measurable_subtype compact.measurableSet
      measurable).aestronglyMeasurable (|(-1 / ε)| + |(data a).toReal|) ?_
  filter_upwards [ae_restrict_mem compact.measurableSet] with z hz
  have left : -1 / ε ≤ (data z).toReal := by
    simpa using EReal.toReal_le_toReal le_sup_right (EReal.coe_ne_bot (-1 / ε)) (above z hz)
  have right := EReal.toReal_le_toReal (maximal hz) (below z) (above a ha)
  change ‖(data z).toReal‖ ≤ _
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · linarith [neg_abs_le (-1 / ε),abs_nonneg (data a).toReal]
  · linarith [le_abs_self (data a).toReal,abs_nonneg (-1 / ε)]

theorem p086_l71 (μ : Measure G) [Measure.IsAddHaarMeasure μ]
    {U : Set G} {f : G → EReal} (finite : ∀ z ∈ U, f z ≠ ⊤)
    (upper : UpperSemicontinuousOn f U) {C ε : ℝ} (pos : 0 < C) (radius : 0 < ε)
    {z : G} (inside : z ∈ innerRegion U ε) :
    Integrable (fun w => truncatedData f ε w * p086_l11 C ε (z - w)) μ ∧
    Integrable (fun w => truncatedData f ε (z - w) * p086_l11 C ε w) μ ∧
    mollified μ f C ε z = (∫ w, truncatedData f ε (z - w) * p086_l11 C ε w ∂μ) ∧
    ContDiffAt ℝ ∞ (mollified μ f C ε) z := by
  classical
  obtain ⟨r,larger,subset⟩ := inside
  let K := closedBall z r
  let data := K.indicator (truncatedData f ε)
  let kernel := p086_l11 (G := G) C ε
  let multiply := ContinuousLinearMap.mul ℝ ℝ
  have integrable : Integrable data μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (truncatedData_integrable μ finite upper ε (isCompact_closedBall z r)
        ⟨z,mem_closedBall_self (radius.trans larger).le⟩ subset)
  obtain ⟨smooth,_,support,compact⟩ := p086_l14 (G := G) pos radius
  -- On this neighborhood the integrand only samples data in K,
  -- so extending the restriction by zero does not change the integral.
  have agree (x) (hx : x ∈ ball z (r - ε)) :
      (fun w => truncatedData f ε w * kernel (x - w)) =
      (fun w => data w * kernel (x - w)) := by
    funext w
    by_cases h : kernel (x - w) = 0
    · simp [h]
    have near : x - w ∈ Function.support kernel := h
    rw [show Function.support kernel = _ from support,mem_ball_zero_iff,← dist_eq_norm] at near
    have hw : w ∈ K := by
      rw [show K = closedBall z r from rfl,mem_closedBall]
      linarith [dist_triangle w x z,dist_comm w x,mem_ball.mp hx]
    rw [show data w = _ from indicator_of_mem hw (truncatedData f ε)]
  have existsAt : ConvolutionExistsAt (truncatedData f ε) kernel z multiply μ := by
    change Integrable (fun w => truncatedData f ε w * kernel (z - w)) μ
    rw [agree z (mem_ball_self (sub_pos.mpr larger))]
    exact compact.convolutionExists_right multiply integrable.locallyIntegrable smooth.continuous z
  refine ⟨existsAt,existsAt.integrable_swap,convolution_mul_swap,?_⟩
  have regular : ContDiff ℝ ∞ (convolution data kernel multiply μ) :=
    compact.contDiff_convolution_right multiply integrable.locallyIntegrable smooth
  apply regular.contDiffAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds z (sub_pos.mpr larger)] with x hx
  exact congrArg (fun g : G → ℝ => ∫ w, g w ∂μ) (agree x hx)
abbrev SmoothInteriorConvolution := @p086_l71

omit [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] [MeasurableSpace G] [BorelSpace G] in
lemma innerRegion_open (U : Set G) (ε : ℝ) : IsOpen (innerRegion U ε) := by
  apply Metric.isOpen_iff.mpr
  rintro x ⟨r,larger,subset⟩
  obtain ⟨s,left,right⟩ := exists_between larger
  refine ⟨r - s,sub_pos.mpr right,?_⟩
  intro y hy
  exact ⟨s,left,(closedBall_subset_closedBall'
    (show s + dist y x ≤ r by linarith [mem_ball.mp hy])).trans subset⟩

omit [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] [MeasurableSpace G] [BorelSpace G] in
lemma innerRegion_sub {U : Set G} {ε : ℝ} {z w : G} (inside : z ∈ innerRegion U ε)
    (small : w ∈ closedBall (0 : G) ε) : z - w ∈ U := by
  obtain ⟨r,larger,subset⟩ := inside
  apply subset
  simpa [mem_closedBall,dist_eq_norm] using (mem_closedBall_zero_iff.mp small).trans larger.le

-- Fubini applies on this cylinder. The pullback of the truncated
-- data is integrable on its closure and the smooth kernel is bounded.
lemma kernelProductIntegrable (μ : Measure G) [Measure.IsAddHaarMeasure μ]
    {U : Set G} {f : G → EReal} (h : p084_l03 U f)
    {C ε : ℝ} (pos : 0 < C) (radius : 0 < ε) (cutoff : ℝ)
    {q : ℝ × G → G} (cont : Continuous q)
    (maps : ∀ θ w, w ∈ closedBall (0 : G) ε → q (θ,w) ∈ U) :
    Integrable (fun p => truncatedData f cutoff (q p) * p086_l11 C ε p.2)
      ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (μ.restrict (closedBall 0 ε))) := by
  let K := Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : G) ε
  have compact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have nonempty : K.Nonempty :=
    ⟨(0,0),left_mem_Icc.mpr (by positivity),mem_closedBall_self radius.le⟩
  have inside : MapsTo q K U := fun p hp => maps p.1 p.2 hp.2
  have integrable := truncatedData_integrable (volume.prod μ) (f := f ∘ q)
    (fun p hp => h.1 _ (inside hp)) (h.2.1.comp cont.continuousOn inside)
    cutoff compact nonempty (Subset.refl _)
  have kernel : Continuous (fun p : ℝ × G => p086_l11 C ε p.2) :=
    (p086_l14 pos radius).1.continuous.comp continuous_snd
  obtain ⟨M,bound⟩ := compact.exists_bound_of_continuousOn kernel.continuousOn
  have product : IntegrableOn (fun p => truncatedData f cutoff (q p) * p086_l11 C ε p.2)
      K (volume.prod μ) := by
    apply Integrable.mul_bdd (c := M) integrable kernel.aestronglyMeasurable
    exact (ae_restrict_mem compact.measurableSet).mono fun p hp => bound p hp
  rw [Measure.prod_restrict]
  exact product.mono_set (prod_mono Ioc_subset_Icc_self (Subset.refl _))

omit [FiniteDimensional ℂ G] [MeasurableSpace G] [BorelSpace G] in
lemma truncatedLineIntegrable {U : Set G} {f : G → EReal}
    (h : p084_l03 U f) (ε : ℝ) {a b : G} {c : ℂ} {r : ℝ} (radius : 0 < r)
    (disc : MapsTo (line a b) (closedBall c r) U) :
    CircleIntegrable (truncatedData f ε ∘ line a b) c r := by
  have length : 0 < 2 * Real.pi := by positivity
  rw [circleIntegrable_def,intervalIntegrable_iff_integrableOn_Ioc_of_le length.le]
  let q := line a b ∘ circleMap c r
  have cont := (line_diff a b).continuous.comp (continuous_circleMap c r)
  have maps : MapsTo q (Icc 0 (2 * Real.pi)) U := fun θ _ =>
    disc (sphere_subset_closedBall (circleMap_mem_sphere c radius.le θ))
  exact (truncatedData_integrable volume (f := f ∘ q)
    (fun θ hθ => h.1 _ (maps hθ)) (h.2.1.comp cont.continuousOn maps)
    ε isCompact_Icc ⟨0,left_mem_Icc.mpr length.le⟩ (Subset.refl _)).mono_set Ioc_subset_Icc_self

-- The truncation is finite, so taking its actual deficit from a
-- constant majorant recovers the ordinary real circle inequality.
omit [FiniteDimensional ℂ G] [MeasurableSpace G] [BorelSpace G] in
lemma truncatedLineMeanBound {U : Set G} {f : G → EReal} (opened : IsOpen U)
    (h : p084_l03 U f) (ε : ℝ) {a b : G} {c : ℂ} {r : ℝ} (radius : 0 < r)
    (disc : MapsTo (line a b) (closedBall c r) U) {value : EReal}
    (givenMean : circleMeanAtLeast ((fun z => f z ⊔ (↑(-1 / ε) : EReal)) ∘ line a b)
      c r value) :
    value ≤ ↑(Real.circleAverage (truncatedData f ε ∘ line a b) c r) := by
  let u := truncatedData f ε ∘ line a b
  let v := (fun z => f z ⊔ (↑(-1 / ε) : EReal)) ∘ line a b
  have sub : p078_l30 (line a b ⁻¹' U) v := (p086_l63 opened h (-1 / ε)).2.2 a b
  have cast (z) (hz : z ∈ closedBall c r) : (↑(u z) : EReal) = v z :=
    EReal.coe_toReal (sub.1 z (disc hz))
      ((EReal.coe_ne_bot (-1 / ε)).bot_lt.trans_le le_sup_right).ne'
  obtain ⟨y,hy,maximum⟩ := exercise_2_4_1 (isCompact_closedBall c r)
    ⟨c,mem_closedBall_self radius.le⟩ (sub.2.1.mono disc)
  let majorant : ℂ → ℝ := fun _ => u y
  have edge (z) (hz : z ∈ sphere c r) : v z ≤ ↑(majorant z) := by
    change v z ≤ ↑(u y)
    rw [cast y hy]
    exact maximum (sphere_subset_closedBall hz)
  have length : 0 < 2 * Real.pi := by positivity
  have integrable := truncatedLineIntegrable h ε radius disc
  have constant : ContinuousOn majorant (sphere c r) := continuousOn_const
  have first := constant.circleIntegrable radius.le
  let deficit (θ : ℝ) := (majorant - u) (circleMap c r θ)
  have integral : IntegrableOn deficit (Ioc 0 (2 * Real.pi)) := (first.sub integrable).1
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] deficit := by
    refine Eventually.of_forall fun θ => sub_nonneg.mpr (EReal.coe_le_coe_iff.mp ?_)
    have hz := circleMap_mem_sphere c radius.le θ
    rw [cast _ (sphere_subset_closedBall hz)]
    exact edge _ hz
  change circleMeanAtLeast v c r value at givenMean
  have means := givenMean majorant constant edge
    (∫ θ in Ioc 0 (2 * Real.pi), deficit θ) (by
      rw [ofReal_integral_eq_lintegral_ofReal integral nonneg]
      apply le_of_eq
      refine lintegral_congr fun θ => ?_
      rw [← cast _ (sphere_subset_closedBall (circleMap_mem_sphere c radius.le θ))]
      rfl)
  have average : (∫ θ in Ioc 0 (2 * Real.pi), deficit θ) / (2 * Real.pi) =
      Real.circleAverage majorant c r - Real.circleAverage u c r := by
    rw [← Real.circleAverage_sub first integrable,Real.circleAverage_def,smul_eq_mul,
      intervalIntegral.integral_of_le length.le,div_eq_inv_mul]
  rw [average,sub_sub_cancel] at means
  exact means

omit [FiniteDimensional ℂ G] [MeasurableSpace G] [BorelSpace G] in
lemma truncatedLineSubmean {U : Set G} {f : G → EReal} (opened : IsOpen U)
    (h : p084_l03 U f) (ε : ℝ) {a b : G} {c : ℂ} {r : ℝ} (radius : 0 < r)
    (disc : MapsTo (line a b) (closedBall c r) U) :
    truncatedData f ε (line a b c) ≤ Real.circleAverage (truncatedData f ε ∘ line a b) c r := by
  have sub := (p086_l63 opened h (-1 / ε)).2.2 a b
  have cast : (↑(truncatedData f ε (line a b c)) : EReal) =
      f (line a b c) ⊔ (↑(-1 / ε) : EReal) :=
    EReal.coe_toReal (sub.1 c (disc (mem_closedBall_self radius.le)))
      ((EReal.coe_ne_bot (-1 / ε)).bot_lt.trans_le le_sup_right).ne'
  apply EReal.coe_le_coe_iff.mp
  rw [cast]
  exact truncatedLineMeanBound opened h ε radius disc (subharmonicCircleSubmean sub radius disc)

-- Increasing the radius raises both the circle mean and the lower
-- cutoff. Apply the circle comparison to the larger truncation.
omit [FiniteDimensional ℂ G] [MeasurableSpace G] [BorelSpace G] in
lemma truncatedLineMeanMonotone {U : Set G} {f : G → EReal} (opened : IsOpen U)
    (h : p084_l03 U f) {a b : G} {c : ℂ} {r R : ℝ} (radius : 0 < r) (le : r ≤ R)
    (disc : MapsTo (line a b) (closedBall c R) U) :
    Real.circleAverage (truncatedData f r ∘ line a b) c r ≤
      Real.circleAverage (truncatedData f R ∘ line a b) c R := by
  have sub := (p086_l63 opened h (-1 / R)).2.2 a b
  have small : MapsTo (line a b) (closedBall c r) U :=
    fun _ hz => disc (closedBall_subset_closedBall le hz)
  have cut : -1 / r ≤ -1 / R := by
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact one_div_le_one_div_of_le radius le
  apply EReal.coe_le_coe_iff.mp
  apply truncatedLineMeanBound opened h R (radius.trans_le le) disc
  apply exercise_2_4_26_a sub radius.le le disc
  apply circleMeanAtLeast_of_majorants radius
    (sub.2.1.mono (sphere_subset_closedBall.trans small))
  intro v cont edge
  apply EReal.coe_le_coe
  apply Real.circleAverage_mono (truncatedLineIntegrable h r radius small)
    (cont.circleIntegrable radius.le)
  rw [abs_of_pos radius]
  intro z hz
  have lower : f (line a b z) ⊔ (↑(-1 / r) : EReal) ≤ ↑(v z) :=
    (sup_le_sup_left (EReal.coe_le_coe cut) _).trans (edge z hz)
  apply EReal.coe_le_coe_iff.mp
  exact (EReal.coe_toReal_le ((EReal.coe_ne_bot (-1 / r)).bot_lt.trans_le
    le_sup_right).ne').trans lower

-- Integrate the submean inequalities for a continuously varying
-- family of lines. In Lebl's convolution the translation is a − w.
def kernelMean (μ : Measure G) (f : G → EReal) (C ε : ℝ) (q : G → G) :=
  ∫ w in closedBall (0 : G) ε, truncatedData f ε (q w) * p086_l11 C ε w ∂μ

lemma kernelMeanSubmean (μ : Measure G) [Measure.IsAddHaarMeasure μ]
    {U : Set G} {f : G → EReal} (opened : IsOpen U) (h : p084_l03 U f)
    {C ε : ℝ} (pos : 0 < C) (radius : 0 < ε) {a b : G → G}
    (ca : Continuous a) (cb : Continuous b) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (discs : ∀ w ∈ closedBall (0 : G) ε, MapsTo (line (a w) (b w)) (closedBall c r) U) :
    kernelMean μ f C ε (fun w => line (a w) (b w) c) ≤
      Real.circleAverage (fun z => kernelMean μ f C ε (fun w => line (a w) (b w) z)) c r := by
  let B := closedBall (0 : G) ε
  let I := Ioc 0 (2 * Real.pi)
  let q (z : ℂ) (w : G) := line (a w) (b w) z
  let weighted (z : ℂ) (w : G) := truncatedData f ε (q z w) * p086_l11 C ε w
  have centre : IntegrableOn (weighted c) B μ := by
    have cont : Continuous (q c) := ca.add (continuous_const.smul cb)
    have maps : MapsTo (q c) B U := fun w hw => discs w hw (mem_closedBall_self hr.le)
    have compact : IsCompact B := isCompact_closedBall _ _
    have integrable := truncatedData_integrable μ (f := f ∘ q c)
      (fun w hw => h.1 _ (maps hw)) (h.2.1.comp cont.continuousOn maps)
      ε compact ⟨0,mem_closedBall_self radius.le⟩ (Subset.refl _)
    have kernel := (p086_l14 (G := G) pos radius).1.continuous
    obtain ⟨M,bound⟩ := compact.exists_bound_of_continuousOn kernel.continuousOn
    apply Integrable.mul_bdd (c := M) integrable kernel.aestronglyMeasurable
    exact (ae_restrict_mem compact.measurableSet).mono fun p hp => bound p hp
  let edge (θ : ℝ) := weighted (circleMap c r θ)
  have joint : Integrable (Function.uncurry edge) ((volume.restrict I).prod (μ.restrict B)) := by
    apply kernelProductIntegrable μ h pos radius ε (q := fun p => q (circleMap c r p.1) p.2)
    · exact (ca.comp continuous_snd).add
        (((continuous_circleMap c r).comp continuous_fst).smul (cb.comp continuous_snd))
    · exact fun θ w hw => discs w hw (sphere_subset_closedBall (circleMap_mem_sphere c hr.le θ))
  have length : 0 < 2 * Real.pi := by positivity
  rw [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le length.le]
  change (∫ w in B, weighted c w ∂μ) ≤
    (2 * Real.pi)⁻¹ * ∫ θ in I, ∫ w in B, edge θ w ∂μ
  rw [integral_integral_swap joint,← integral_const_mul]
  apply setIntegral_mono_on centre (joint.integral_prod_right.const_mul _) measurableSet_closedBall
  intro w hw
  have estimate := truncatedLineSubmean opened h ε hr (discs w hw)
  rw [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le length.le] at estimate
  change weighted c w ≤ (2 * Real.pi)⁻¹ *
    ∫ θ in I, truncatedData f ε (q (circleMap c r θ) w) * p086_l11 C ε w
  rw [integral_mul_const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right estimate ((p086_l14 pos radius).2.1 w)

lemma kernelMeanTranslation (μ : Measure G) [Measure.IsAddHaarMeasure μ]
    {U : Set G} {f : G → EReal} (h : p084_l03 U f)
    {C ε : ℝ} (pos : 0 < C) (radius : 0 < ε) {z : G} (inside : z ∈ innerRegion U ε) :
    kernelMean μ f C ε (fun w => z - w) = mollified μ f C ε z := by
  rw [(p086_l71 μ h.1 h.2.1 pos radius inside).2.2.1]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro w outside
  have zero : p086_l11 C ε w = 0 := by
    by_contra nonzero
    apply outside
    apply ball_subset_closedBall
    rw [← (p086_l14 (G := G) pos radius).2.2.1]
    exact nonzero
  rw [zero,mul_zero]

theorem p087_l03 (μ : Measure G) [Measure.IsAddHaarMeasure μ]
    {U : Set G} {f : G → EReal} (opened : IsOpen U) (h : p084_l03 U f)
    {C ε : ℝ} (pos : 0 < C) (radius : 0 < ε) :
    p084_l03 (innerRegion U ε) (fun z => ↑(mollified μ f C ε z)) := by
  have cont : ContinuousOn (mollified μ f C ε) (innerRegion U ε) := fun z hz =>
    (p086_l71 μ h.1 h.2.1 pos radius hz).2.2.2.continuousAt.continuousWithinAt
  refine ⟨fun _ _ => EReal.coe_ne_top _,
    (continuous_coe_real_ereal.comp_continuousOn cont).upperSemicontinuousOn,?_⟩
  intro a b
  have cl := (line_diff a b).continuous
  apply realSubharmonicOfSubmeans ((innerRegion_open U ε).preimage cl)
    (cont.comp cl.continuousOn (mapsTo_preimage _ _))
  intro c r hr disc
  have translate (z : ℂ) (w : G) : line (a - w) b z = line a b z - w := by
    unfold line
    abel
  have inside (w) (hw : w ∈ closedBall (0 : G) ε) :
      MapsTo (line (a - w) b) (closedBall c r) U := by
    intro z hz
    rw [translate]
    exact innerRegion_sub (disc hz) hw
  have identity (z) (hz : z ∈ closedBall c r) :
      kernelMean μ f C ε (fun w => line (a - w) b z) = mollified μ f C ε (line a b z) := by
    simp only [translate]
    exact kernelMeanTranslation μ h pos radius (disc hz)
  have estimate := kernelMeanSubmean μ opened h pos radius
    (a := fun w => a - w) (b := fun _ => b)
    (continuous_const.sub continuous_id) continuous_const hr inside
  rw [identity c (mem_closedBall_self hr.le)] at estimate
  refine estimate.trans_eq (Real.circleAverage_congr_sphere ?_)
  rw [abs_of_pos hr]
  exact fun z hz => identity z (sphere_subset_closedBall hz)
abbrev PlurisubharmonicMollification := @p087_l03

section CoordinateMeans

variable {n : ℕ}

-- Weighting the separate coordinates lets us remove one angle at
-- a time in the polar integral. Unit weights preserve Euclidean volume.
private def coordinateWeights (u : Fin n → ℂ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun w := WithLp.toLp 2 (fun j => u j * w j)
  map_add' x y := by ext j; exact mul_add _ _ _
  map_smul' z w := by ext j; exact mul_left_comm _ _ _

private lemma coordinateWeights_apply (u : Fin n → ℂ) (w : EuclideanSpace ℂ (Fin n)) (j) :
    coordinateWeights u w j = u j * w j := rfl

private lemma coordinateWeights_bound {u : Fin n → ℂ} (bounded : ∀ j, ‖u j‖ ≤ 1)
    (w : EuclideanSpace ℂ (Fin n)) : ‖coordinateWeights u w‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  rw [coordinateWeights_apply,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (bounded j)) _

private def coordinateRotation {u : Fin n → ℂ} (unit : ∀ j, ‖u j‖ = 1) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
  let rotation : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
    { toLinearMap := (coordinateWeights u).restrictScalars ℝ
      norm_map' := fun w => by
        change ‖coordinateWeights u w‖ = ‖w‖
        rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
        simp only [coordinateWeights_apply,norm_mul,unit,one_mul] }
  rotation.toLinearIsometryEquiv rfl

-- Changing an angular variable leaves the radial integral unchanged.
-- Its Jacobian is one, the support ball maps to itself and the
-- mollifier depends only on the Euclidean norm.
private lemma radialIntegralRotation {u : Fin n → ℂ} (unit : ∀ j, ‖u j‖ = 1)
    (v : EuclideanSpace ℂ (Fin n) → ℝ) (C ε : ℝ) :
    (∫ w in closedBall (0 : EuclideanSpace ℂ (Fin n)) ε,
      v (coordinateWeights u w) * p086_l11 C ε w) =
    ∫ w in closedBall (0 : EuclideanSpace ℂ (Fin n)) ε, v w * p086_l11 C ε w := by
  let T := coordinateRotation unit
  have preserve := T.measurePreserving
  have embedding : MeasurableEmbedding T := T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  let B := closedBall (0 : EuclideanSpace ℂ (Fin n)) ε
  have invariant : T ⁻¹' B = B := by ext w; simp [B]
  have change := preserve.setIntegral_preimage_emb embedding
    (fun w => v w * p086_l11 C ε w) B
  rw [invariant] at change
  refine Eq.trans ?_ change
  apply setIntegral_congr_fun measurableSet_closedBall
  intro w _
  have kernel : p086_l11 C ε (T w) = p086_l11 C ε w := by
    simp only [p086_l11,p086_l04,norm_smul,T.norm_map]
  exact congrArg (fun t => v (T w) * t) kernel.symm

private lemma kernelMeanRotation {u : Fin n → ℂ} (unit : ∀ j, ‖u j‖ = 1)
    (f : EuclideanSpace ℂ (Fin n) → EReal) (C ε : ℝ)
    (q : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) :
    kernelMean volume f C ε (q ∘ coordinateWeights u) = kernelMean volume f C ε q :=
  radialIntegralRotation unit (truncatedData f ε ∘ q) C ε

private def keepCoordinates (s : Finset (Fin n)) :=
  coordinateWeights (fun j => if j ∈ s then 1 else 0)

private def rotateCoordinate (i : Fin n) (z : ℂ) :=
  coordinateWeights (fun j => if j = i then z else 1)

private lemma rotatedCoordinateLine {s : Finset (Fin n)} {i : Fin n} (outside : i ∉ s)
    (x w : EuclideanSpace ℂ (Fin n)) (z : ℂ) :
    line (x - keepCoordinates s w) (-keepCoordinates {i} w) z =
      x - keepCoordinates (insert i s) (rotateCoordinate i z w) := by
  ext j
  by_cases same : j = i
  · subst j
    simp [line,keepCoordinates,rotateCoordinate,coordinateWeights_apply,outside,sub_eq_add_neg]
  · simp [line,keepCoordinates,rotateCoordinate,coordinateWeights_apply,same]

private lemma partialKernelMean_le {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → EReal} (opened : IsOpen U) (h : p084_l03 U f)
    {C ε : ℝ} (pos : 0 < C) (radius : 0 < ε)
    {x : EuclideanSpace ℂ (Fin n)} (inside : x ∈ innerRegion U ε)
    {s : Finset (Fin n)} {i : Fin n} (outside : i ∉ s) :
    kernelMean volume f C ε (fun w => x - keepCoordinates s w) ≤
      kernelMean volume f C ε (fun w => x - keepCoordinates (insert i s) w) := by
  let a (w) := x - keepCoordinates s w
  let b (w) := -keepCoordinates {i} w
  have ca : Continuous a := continuous_const.sub (keepCoordinates s).continuous_of_finiteDimensional
  have cb : Continuous b := (keepCoordinates {i}).continuous_of_finiteDimensional.neg
  have discs (w) (hw : w ∈ closedBall 0 ε) : MapsTo (line (a w) (b w)) (closedBall 0 1) U := by
    intro z hz
    change line (x - keepCoordinates s w) (-keepCoordinates {i} w) z ∈ U
    rw [rotatedCoordinateLine outside]
    apply innerRegion_sub inside
    rw [mem_closedBall_zero_iff]
    unfold keepCoordinates rotateCoordinate
    refine (coordinateWeights_bound (fun j => ?_) _).trans
      ((coordinateWeights_bound (fun j => ?_) w).trans (mem_closedBall_zero_iff.mp hw))
    · split <;> simp
    · split
      · exact mem_closedBall_zero_iff.mp hz
      · simp
  have estimate := kernelMeanSubmean volume opened h pos radius ca cb zero_lt_one discs
  have centre : (fun w => line (a w) (b w) 0) = a := by funext w; simp [line]
  rw [centre] at estimate
  refine estimate.trans_eq (Real.circleAverage_const_on_circle ?_)
  intro z hz
  have norm : ‖z‖ = 1 := by simpa using hz
  have unit (j : Fin n) : ‖if j = i then z else (1 : ℂ)‖ = 1 := by split <;> simp [norm]
  refine Eq.trans ?_ (kernelMeanRotation unit _ _ _ _)
  congr 1
  funext w
  exact rotatedCoordinateLine outside x w z

theorem p087_l37 {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → EReal} (opened : IsOpen U) (h : p084_l03 U f)
    {C ε : ℝ} (pos : 0 < C) (radius : 0 < ε)
    (mass : (∫ w : EuclideanSpace ℂ (Fin n), p086_l11 C ε w) = 1)
    {x : EuclideanSpace ℂ (Fin n)} (inside : x ∈ innerRegion U ε) :
    f x ≤ ↑(mollified volume f C ε x) := by
  have finite := h.1 x (by
    obtain ⟨r,larger,subset⟩ := inside
    exact subset (mem_closedBall_self (radius.trans larger).le))
  have cutoff : f x ≤ ↑(truncatedData f ε x) := by
    unfold truncatedData
    rw [EReal.coe_toReal
      (sup_lt_iff.mpr ⟨finite.lt_top,(EReal.coe_ne_top _).lt_top⟩).ne
      ((EReal.coe_ne_bot (-1 / ε)).bot_lt.trans_le le_sup_right).ne']
    exact le_sup_left
  refine cutoff.trans (EReal.coe_le_coe ?_)
  have successive (s : Finset (Fin n)) : truncatedData f ε x ≤
      kernelMean volume f C ε (fun w => x - keepCoordinates s w) := by
    induction s using Finset.induction_on with
    | empty =>
      have empty (w : EuclideanSpace ℂ (Fin n)) : keepCoordinates ∅ w = 0 := by
        ext j
        simp [keepCoordinates,coordinateWeights_apply]
      have supported : (∫ w in closedBall (0 : EuclideanSpace ℂ (Fin n)) ε, p086_l11 C ε w) =
          ∫ w : EuclideanSpace ℂ (Fin n), p086_l11 C ε w := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro w outside
        by_contra nonzero
        apply outside
        apply ball_subset_closedBall
        rw [← (p086_l14 (G := EuclideanSpace ℂ (Fin n)) pos radius).2.2.1]
        exact nonzero
      unfold kernelMean
      simp only [empty,sub_zero,integral_const_mul,supported,mass,mul_one,le_refl]
    | @insert i s outside lower =>
      exact lower.trans (partialKernelMean_le opened h pos radius inside outside)
  have all (w : EuclideanSpace ℂ (Fin n)) : keepCoordinates Finset.univ w = w := by
    ext j
    simp [keepCoordinates,coordinateWeights_apply]
  have result := successive Finset.univ
  simp only [all] at result
  exact result.trans_eq (kernelMeanTranslation volume h pos radius inside)
abbrev MollificationMajorizes := @p087_l37

end CoordinateMeans

-- Shrinking support controls every sample even as the center moves.
omit [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] [MeasurableSpace G] [BorelSpace G] in
private lemma controlSamples {x : G} {U : Set G} (near : U ∈ 𝓝 x)
    {P : G → Prop} (holds : ∀ᶠ z in 𝓝 x, P z) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x, 0 < u.1 ∧ u.2 ∈ innerRegion U u.1 ∧
      ∀ w ∈ ball (0 : G) u.1, P (u.2 - w) := by
  obtain ⟨r,positive,contained⟩ := Metric.mem_nhds_iff.mp (inter_mem near holds)
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < r / 3 := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by positivity : 0 < r / 3))] with ε pos lt
    exact ⟨pos,lt⟩
  filter_upwards [tendsto_fst.eventually small,
    tendsto_snd.eventually (ball_mem_nhds x (by positivity : 0 < r / 3))] with u hu close
  have around : closedBall u.2 (r / 3) ⊆ ball x r := by
    intro y hy
    apply mem_ball.mpr
    linarith [mem_closedBall.mp hy,dist_triangle y u.2 x]
  refine ⟨hu.1,⟨r / 3,hu.2,around.trans (contained.trans inter_subset_left)⟩,?_⟩
  intro w hw
  refine (contained (around (show u.2 - w ∈ closedBall u.2 (r / 3) from ?_))).2
  simpa [mem_closedBall,dist_eq_norm] using (mem_ball_zero_iff.mp hw).le.trans hu.2.le

-- Upper semicontinuity controls the entire support. The moving
-- truncation also falls below any fixed real upper bound eventually.
private lemma mollificationEventuallyBelow (μ : Measure G) [Measure.IsAddHaarMeasure μ]
    {U : Set G} {f : G → EReal} (opened : IsOpen U) (finite : ∀ z ∈ U, f z ≠ ⊤)
    (usc : UpperSemicontinuousOn f U) {C : ℝ} (pos : 0 < C)
    (unit : ∀ ε : ℝ, 0 < ε → (∫ w, p086_l11 C ε w ∂μ) = 1)
    {x : G} (inside : x ∈ U) (a : EReal) (above : f x < a) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x, (↑(mollified μ f C u.1 u.2) : EReal) < a := by
  have near := opened.mem_nhds inside
  obtain ⟨b,xb,ba⟩ := EReal.exists_between_coe_real above
  have below : ∀ᶠ z in 𝓝 x, f z < ↑b := by
    rw [← nhdsWithin_eq_nhds.mpr near]
    exact usc x inside _ xb
  have samples := controlSamples near below
  have cutoff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -1 / ε ≤ b := by
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (-b))] with ε hε
    rw [neg_div,one_div]
    exact neg_le.mpr hε
  filter_upwards [samples,tendsto_fst.eventually cutoff] with u hu cut
  obtain ⟨radius,inner,upper⟩ := hu
  have support := p086_l14 (G := G) pos radius
  obtain ⟨_,integrable,swap,_⟩ := p086_l71 μ finite usc pos radius inner
  refine lt_of_le_of_lt (EReal.coe_le_coe ?_) ba
  rw [swap]
  calc
    _ ≤ ∫ w, b * p086_l11 C u.1 w ∂μ := by
      apply integral_mono integrable ((support.1.continuous.integrable_of_hasCompactSupport
        support.2.2.2).const_mul b)
      intro w
      by_cases zero : p086_l11 C u.1 w = 0
      · simp [zero]
      have hw : w ∈ ball (0 : G) u.1 := by rw [← support.2.2.1]; exact zero
      apply mul_le_mul_of_nonneg_right _ (support.2.1 w)
      apply EReal.coe_le_coe_iff.mp
      exact (EReal.coe_toReal_le ((EReal.coe_ne_bot (-1 / u.1)).bot_lt.trans_le
        le_sup_right).ne').trans (sup_le (upper w hw).le (EReal.coe_le_coe cut))
    _ = b := by rw [integral_const_mul,unit _ radius,mul_one]

theorem p087_l82 {n : ℕ} {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → EReal} (opened : IsOpen U) (h : p084_l03 U f)
    {C : ℝ} (pos : 0 < C)
    (unit : ∀ ε : ℝ, 0 < ε → (∫ w : EuclideanSpace ℂ (Fin n), p086_l11 C ε w) = 1)
    {x : EuclideanSpace ℂ (Fin n)} (inside : x ∈ U) :
    Tendsto (fun ε => (↑(mollified volume f C ε x) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  rw [tendsto_order]
  constructor
  · intro a below
    obtain ⟨r,positive,subset⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds inside)
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds positive)] with ε radius small
    exact below.trans_le (p087_l37 opened h pos radius (unit ε radius) ⟨r,small,subset⟩)
  · intro a above
    have fixed : Tendsto (fun ε => (ε,x)) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) :=
      tendsto_id.prodMk tendsto_const_nhds
    exact fixed.eventually (mollificationEventuallyBelow volume opened h.1 h.2.1 pos unit
      inside a above)
abbrev PointwiseMollificationLimit := @p087_l82

-- The same normalization works for all positive radii. For any
-- point of U, the inner regions eventually contain it as the radius shrinks.
theorem theorem_2_4_10 {n : ℕ} {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → EReal} (opened : IsOpen U) (h : p084_l03 U f) :
    ∃ F : ℝ → EuclideanSpace ℂ (Fin n) → ℝ,
      (∀ ε : ℝ, 0 < ε →
        ContDiffOn ℝ ∞ (F ε) (innerRegion U ε) ∧
        p084_l03 (innerRegion U ε) (fun x => ↑(F ε x)) ∧
        ∀ x ∈ innerRegion U ε, f x ≤ ↑(F ε x)) ∧
      ∀ x ∈ U, (∀ᶠ ε in 𝓝[>] (0 : ℝ), x ∈ innerRegion U ε) ∧
        Tendsto (fun ε => (↑(F ε x) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  obtain ⟨C,pos,_,unit⟩ := p086_l16 (G := EuclideanSpace ℂ (Fin n)) volume
  refine ⟨mollified volume f C,?_,?_⟩
  · intro ε radius
    exact ⟨fun _ inside =>
      (p086_l71 volume h.1 h.2.1 pos radius inside).2.2.2.contDiffWithinAt,
      p087_l03 volume opened h pos radius,
      fun _ inside => p087_l37 opened h pos radius (unit ε radius) inside⟩
  · intro x hx
    refine ⟨?_,p087_l82 opened h pos unit hx⟩
    obtain ⟨r,positive,subset⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds hx)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds positive)] with ε small
    exact ⟨r,small,subset⟩
abbrev SmoothPlurisubharmonicMajorants := @theorem_2_4_10

-- On the unit ball the kernel is independent of ε. Dilation by ε
-- cancels its normalizing power in real dimension 2n.
lemma scaledMollification (μ : Measure G) [Measure.IsAddHaarMeasure μ]
    {U : Set G} {f : G → EReal} (h : p084_l03 U f)
    {C ε : ℝ} (pos : 0 < C) (radius : 0 < ε) {x : G} (inside : x ∈ innerRegion U ε) :
    mollified μ f C ε x =
      ∫ w in closedBall (0 : G) 1,
        truncatedData f ε (x - ε • w) * p086_l11 C 1 w ∂μ := by
  let v (w : G) := truncatedData f ε (x - ε • w) * p086_l11 C 1 w
  have supported : (∫ w in closedBall (0 : G) 1, v w ∂μ) = ∫ w, v w ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w outside
    have zero : p086_l11 C 1 w = 0 := by
      by_contra nonzero
      apply outside
      apply ball_subset_closedBall
      rw [← (p086_l14 (G := G) pos one_pos).2.2.1]
      exact nonzero
    simp [v,zero]
  have scaled (w : G) : truncatedData f ε (x - w) * p086_l11 C ε w =
      (ε ^ (2 * Module.finrank ℂ G))⁻¹ * v (ε⁻¹ • w) := by
    simp only [v,p086_l11,smul_inv_smul₀ radius.ne',one_pow,inv_one,one_smul,one_mul]
    rw [mul_left_comm]
  rw [(p086_l71 μ h.1 h.2.1 pos radius inside).2.2.1,supported]
  simp_rw [scaled]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg μ v radius.le,
    ← Module.finrank_mul_finrank ℝ ℂ,finrank_real_complex,smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero _ radius.ne')]

section RadialMeans

variable {n : ℕ} {D : Set (EuclideanSpace ℂ (Fin n))}
  {u : EuclideanSpace ℂ (Fin n) → EReal}

private lemma radialDisc {ε : ℝ} {x w : EuclideanSpace ℂ (Fin n)}
    (inside : x ∈ innerRegion D ε) (bound : w ∈ closedBall 0 1) :
    MapsTo (line x (-w)) (closedBall 0 ε) D := by
  intro z hz
  rw [line,smul_neg,← sub_eq_add_neg]
  apply innerRegion_sub inside
  rw [mem_closedBall_zero_iff,norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg z) (mem_closedBall_zero_iff.mp bound)).trans
    (mem_closedBall_zero_iff.mp hz)

private def angularMean (u : EuclideanSpace ℂ (Fin n) → EReal) (C ε : ℝ)
    (x w : EuclideanSpace ℂ (Fin n)) :=
  Real.circleAverage (truncatedData u ε ∘ line x (-w)) 0 ε * p086_l11 C 1 w

-- The radial kernel is invariant under a common change of phase
-- in all coordinates. Average that phase first by Fubini.
private lemma mollificationAsAngularMeans (h : p084_l03 D u)
    {C ε : ℝ} (pos : 0 < C) (radius : 0 < ε)
    {x : EuclideanSpace ℂ (Fin n)} (inside : x ∈ innerRegion D ε) :
    IntegrableOn (angularMean u C ε x) (closedBall 0 1) ∧
    mollified volume u C ε x = ∫ w in closedBall 0 1, angularMean u C ε x w := by
  let B := closedBall (0 : EuclideanSpace ℂ (Fin n)) 1
  let I := Ioc 0 (2 * Real.pi)
  let q (z : ℂ) (w) := line x (-w) z
  let weighted (z : ℂ) (w) := truncatedData u ε (q z w) * p086_l11 C 1 w
  let edge (θ : ℝ) := weighted (circleMap 0 ε θ)
  have joint : Integrable (Function.uncurry edge) ((volume.restrict I).prod (volume.restrict B)) := by
    apply kernelProductIntegrable volume h pos one_pos ε
      (q := fun p => q (circleMap 0 ε p.1) p.2)
    · exact continuous_const.add
        (((continuous_circleMap 0 ε).comp continuous_fst).smul continuous_snd.neg)
    · exact fun θ w hw => radialDisc inside hw
        (sphere_subset_closedBall (circleMap_mem_sphere 0 radius.le θ))
  have length : 0 < 2 * Real.pi := by positivity
  have formula : angularMean u C ε x =
      fun w => (2 * Real.pi)⁻¹ * ∫ θ in I, edge θ w := by
    funext w
    change Real.circleAverage (truncatedData u ε ∘ line x (-w)) 0 ε * p086_l11 C 1 w =
      (2 * Real.pi)⁻¹ * ∫ θ in I, truncatedData u ε (q (circleMap 0 ε θ) w) * p086_l11 C 1 w
    rw [Real.circleAverage_def,intervalIntegral.integral_of_le length.le,smul_eq_mul,
      integral_mul_const,mul_assoc]
    rfl
  rw [formula]
  refine ⟨joint.integral_prod_right.const_mul _,?_⟩
  have average : Real.circleAverage (fun z => ∫ w in B, weighted z w) 0 ε =
      mollified volume u C ε x := by
    apply Real.circleAverage_const_on_circle
    intro z hz
    have norm : ‖z‖ = ε := by simpa [abs_of_pos radius] using hz
    let phase := z / (ε : ℂ)
    have unit (j : Fin n) : ‖phase‖ = 1 := by
      unfold phase
      rw [norm_div,norm,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos radius,div_self radius.ne']
    have rotate (w : EuclideanSpace ℂ (Fin n)) :
        x - ε • (coordinateWeights (fun _ => phase) w) = q z w := by
      have coords : coordinateWeights (fun _ : Fin n => phase) w = phase • w := by
        ext j
        rfl
      have phaseScale : (ε : ℂ) * phase = z := mul_div_cancel₀ _ (ofReal_ne_zero.mpr radius.ne')
      rw [coords,← Complex.coe_smul,smul_smul,phaseScale]
      simp [q,line,sub_eq_add_neg]
    rw [scaledMollification volume h pos radius inside]
    refine Eq.trans ?_ (radialIntegralRotation unit
      (fun w => truncatedData u ε (x - ε • w)) C 1)
    apply setIntegral_congr_fun measurableSet_closedBall
    intro w _
    simp only [rotate,weighted]
  rw [← average,Real.circleAverage_def,intervalIntegral.integral_of_le length.le,smul_eq_mul,
    integral_const_mul,← integral_integral_swap joint]

theorem exercise_2_4_26_b (opened : IsOpen D) (h : p084_l03 D u)
    {C r R : ℝ} (pos : 0 < C) (radius : 0 < r) (le : r ≤ R)
    {x : EuclideanSpace ℂ (Fin n)} (inside : x ∈ innerRegion D R) :
    mollified volume u C r x ≤ mollified volume u C R x := by
  have small : x ∈ innerRegion D r := by
    obtain ⟨s,larger,subset⟩ := inside
    exact ⟨s,le.trans_lt larger,subset⟩
  obtain ⟨first,smallMean⟩ := mollificationAsAngularMeans h pos radius small
  obtain ⟨second,largeMean⟩ := mollificationAsAngularMeans h pos (radius.trans_le le) inside
  rw [smallMean,largeMean]
  apply setIntegral_mono_on first second measurableSet_closedBall
  intro w hw
  exact mul_le_mul_of_nonneg_right
    (truncatedLineMeanMonotone opened h radius le (radialDisc inside hw))
    ((p086_l14 pos one_pos).2.1 w)
abbrev MollificationsIncreaseWithRadius := @exercise_2_4_26_b

end RadialMeans

section HolomorphicPullback

-- In the second derivative of a composition the two acceleration
-- terms sum to zero, since a holomorphic curve is harmonic. The
-- remaining trace is precisely the trace on its complex tangent line.
lemma smoothCurveSubharmonic [CompleteSpace F] {D : Set ℂ} {W : Set F}
    {g : ℂ → F} {u : F → ℝ} (source : IsOpen D) (target : IsOpen W)
    (hol : DifferentiableOn ℂ g D) (maps : MapsTo g D W) (smooth : ContDiffOn ℝ 2 u W)
    (sub : p084_l03 W (fun y => ↑(u y))) :
    p078_l30 D (fun z => ↑(u (g z))) := by
  have harmonic : HarmonicOnNhd g D := fun z hz => (hol.analyticAt (source.mem_nhds hz)).harmonicAt
  have regular : ContDiffOn ℝ 2 g D := fun z hz => (harmonic z hz).1.contDiffWithinAt
  apply (proposition_2_4_6 source (smooth.comp regular maps)).mpr
  intro z hz
  have inside := maps hz
  let v := fderiv ℝ g z 1
  have differential := hol.differentiableAt (source.mem_nhds hz)
  have complexLinear : fderiv ℝ g z I = I • v := by
    unfold v
    rw [differential.fderiv_restrictScalars ℝ]
    change fderiv ℂ g z I = I • fderiv ℂ g z 1
    rw [← map_smul,smul_eq_mul,mul_one]
  have first : fderiv ℝ (u ∘ g) =ᶠ[𝓝 z] fun w => (fderiv ℝ u (g w)).comp (fderiv ℝ g w) := by
    filter_upwards [source.mem_nhds hz] with w hw
    have data := (smooth.contDiffAt (target.mem_nhds (maps hw))).differentiableAt (by norm_num)
    exact (data.hasFDerivAt.comp w
      ((hol.differentiableAt (source.mem_nhds hw)).restrictScalars ℝ).hasFDerivAt).fderiv
  have gradient : ContDiffAt ℝ 1 (fderiv ℝ u) (g z) :=
    (smooth.contDiffAt (target.mem_nhds inside)).fderiv_right (by norm_num)
  have tangent : ContDiffAt ℝ 1 (fderiv ℝ g) z :=
    (harmonic z hz).1.fderiv_right (by norm_num)
  have along := gradient.differentiableAt_one.hasFDerivAt.comp z
    (differential.restrictScalars ℝ).hasFDerivAt
  have second (w : ℂ) : p058_l58 (u ∘ g) z w w =
      fderiv ℝ u (g z) (fderiv ℝ (fderiv ℝ g) z w w) +
      p058_l58 u (g z) (fderiv ℝ g z w) (fderiv ℝ g z w) := by
    unfold p058_l58
    erw [first.fderiv_eq,(along.clm_comp tangent.differentiableAt_one.hasFDerivAt).fderiv]
    rfl
  have trace : fderiv ℝ (fderiv ℝ g) z 1 1 + fderiv ℝ (fderiv ℝ g) z I I = 0 := by
    have zero := (harmonic z hz).2.self_of_nhds
    simpa [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply] using zero
  have affine : ContDiff ℝ 2 (line (g z) v) := by unfold line; fun_prop
  have origin : line (g z) v 0 = g z := by simp [line]
  have fits : line (g z) v 0 ∈ W := by rwa [origin]
  have positive := (proposition_2_4_6 (target.preimage affine.continuous)
    (smooth.comp affine.contDiffOn (mapsTo_preimage _ _))).mp (sub.2.2 (g z) v) 0 fits
  rw [lineLaplacian target smooth (g z) v fits,origin,p068_l03] at positive
  rw [planeLaplacianTrace,second,second,complexLinear]
  have cancel := congrArg (fderiv ℝ u (g z)) trace
  rw [map_add,map_zero] at cancel
  unfold v at *
  linarith

-- Around any point of the curve, fix an inner region containing its
-- image. All smaller radii work there. The smooth pullbacks decrease
-- to the desired function, so comparison passes to the limit.
lemma subharmonicOnHolomorphicCurve {n : ℕ} {D : Set ℂ} {W : Set (EuclideanSpace ℂ (Fin n))}
    {g : ℂ → EuclideanSpace ℂ (Fin n)} {u : EuclideanSpace ℂ (Fin n) → EReal}
    (source : IsOpen D) (target : IsOpen W) (hol : DifferentiableOn ℂ g D)
    (maps : MapsTo g D W) (sub : p084_l03 W u) : p078_l30 D (u ∘ g) := by
  apply (p082_l11 source).mpr
  intro p hp
  obtain ⟨R,positive,subset⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (target.mem_nhds (maps hp))
  let r := R / 2
  have posR : 0 < r := by unfold r; positivity
  let A := D ∩ g ⁻¹' innerRegion W r
  have opened : IsOpen A := hol.continuousOn.isOpen_inter_preimage source (innerRegion_open W r)
  have localMap : MapsTo g A W := fun _ hz => maps hz.1
  refine ⟨A,opened,⟨hp,R,half_lt_self positive,subset⟩,inter_subset_left,?_⟩
  let ε (k : ℕ) := r * (1 / ((k : ℝ) + 1))
  have radius (k) : 0 < ε k := by unfold ε; positivity
  have decreases : Antitone ε := by
    intro j k le
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity) (by gcongr)) posR.le
  have inner (k) : MapsTo g A (innerRegion W (ε k)) := by
    intro z hz
    obtain ⟨s,larger,fit⟩ := hz.2
    have small : ε k ≤ r := by simpa [ε] using decreases (Nat.zero_le k)
    exact ⟨s,small.trans_lt larger,fit⟩
  obtain ⟨C,pos,_,unit⟩ := p086_l16 (G := EuclideanSpace ℂ (Fin n)) volume
  let v (k : ℕ) (z : ℂ) := (↑(mollified volume u C (ε k) (g z)) : EReal)
  have approximations (k) : p078_l30 A (v k) := by
    apply smoothCurveSubharmonic opened (innerRegion_open W (ε k)) (hol.mono inter_subset_left)
      (inner k) _ (p087_l03 volume target sub pos (radius k))
    intro x hx
    exact ((p086_l71 volume sub.1 sub.2.1 pos (radius k) hx).2.2.2.of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  have decreasing (z) (hz : z ∈ A) : Antitone (fun k => v k z) :=
    fun j k le => EReal.coe_le_coe
      (exercise_2_4_26_b target sub pos (radius k) (decreases le) (inner j hz))
  have limit : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall radius⟩
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
  have equal (z) (hz : z ∈ A) : (⨅ k, v k z) = u (g z) :=
    tendsto_nhds_unique (tendsto_atTop_iInf (decreasing z hz))
      ((p087_l82 target sub pos unit (localMap hz)).comp limit)
  have comparison := p078_l30.decreasingInf opened approximations decreasing
  refine ⟨fun _ hz => sub.1 _ (localMap hz),
    sub.2.1.comp (hol.continuousOn.mono inter_subset_left) localMap,?_⟩
  intro a ρ hr disc H cont harmonic edge z hz
  rw [Function.comp_apply,← equal z (disc (ball_subset_closedBall hz))]
  exact comparison.2.2 a ρ hr disc H cont harmonic (fun w hw => by
    exact (equal w (disc (sphere_subset_closedBall hw))).le.trans (edge w hw)) z hz

theorem exercise_2_4_27 {m n : ℕ} {D : Set (Space m)} {W : Set (Space n)}
    {g : Space m → Space n} {u : Space n → EReal} (source : IsOpen D) (target : IsOpen W)
    (hol : DifferentiableOn ℂ g D) (maps : MapsTo g D W) (sub : p084_l03 W u) :
    p084_l03 D (u ∘ g) := by
  refine ⟨fun _ hz => sub.1 _ (maps hz),sub.2.1.comp hol.continuousOn maps,?_⟩
  intro a b
  -- Equip the target coordinates with the Euclidean norm for smoothing.
  let T : EuclideanSpace ℂ (Fin n) ≃L[ℂ] Space n :=
    PiLp.continuousLinearEquiv 2 ℂ (fun _ => ℂ)
  have pulled : p084_l03 (T ⁻¹' W) (u ∘ T) :=
    sub.linear T.toContinuousLinearMap (fun _ hy => hy)
  have curve := hol.comp (line_diff a b).differentiableOn (mapsTo_preimage _ D)
  have fit : MapsTo (T.symm ∘ g ∘ line a b) (line a b ⁻¹' D) (T ⁻¹' W) := by
    intro z hz
    change T (T.symm (g (line a b z))) ∈ W
    rw [T.apply_symm_apply]
    exact maps hz
  have result := subharmonicOnHolomorphicCurve (source.preimage (line_diff a b).continuous)
    (target.preimage T.continuous) (T.symm.differentiable.comp_differentiableOn curve) fit pulled
  simpa only [Function.comp_def,T.apply_symm_apply] using result
abbrev PlurisubharmonicPullbackBySmoothing := @exercise_2_4_27

end HolomorphicPullback

section PluriharmonicSmoothing

variable {n : ℕ} {D : Set (EuclideanSpace ℂ (Fin n))}
  {u : EuclideanSpace ℂ (Fin n) → ℝ}

private lemma shiftedPluriharmonic (h : definition_2_4_8 D u) (M : ℝ) :
    p084_l03 D (fun z => ↑(u z + M)) := by
  have cont : ContinuousOn (fun z => u z + M) D := h.1.continuousOn.add continuousOn_const
  exact ⟨fun _ _ => EReal.coe_ne_top _,
    (continuous_coe_real_ereal.comp_continuousOn cont).upperSemicontinuousOn,
    fun a b => subharmonic_of_harmonic ((h.2 a b).add (harmonicOnNhd_const M))⟩

-- A pluriharmonic function needs no lower cutoff. A constant shift
-- on the whole support makes the cutoff inactive. The shift passes
-- through convolution unchanged since the kernel has mass one.
private lemma shiftedMollification (h : definition_2_4_8 D u)
    {C ε : ℝ} (pos : 0 < C) (radius : 0 < ε)
    (mass : (∫ w : EuclideanSpace ℂ (Fin n), p086_l11 C ε w) = 1)
    {x : EuclideanSpace ℂ (Fin n)} (inside : x ∈ innerRegion D ε)
    {M : ℝ} (lower : ∀ y ∈ closedBall x ε, -1 / ε ≤ u y + M) :
    mollified volume (fun z => ↑(u z + M)) C ε x =
      (∫ w, u (x - w) * p086_l11 C ε w) + M := by
  let v (z) := (↑(u z + M) : EReal)
  let kernel := p086_l11 (G := EuclideanSpace ℂ (Fin n)) C ε
  have sub := shiftedPluriharmonic h M
  obtain ⟨_,integrable,swap,_⟩ := p086_l71 volume sub.1 sub.2.1 pos radius inside
  obtain ⟨smooth,_,support,compact⟩ := p086_l14 (G := EuclideanSpace ℂ (Fin n)) pos radius
  have separate : (fun w => truncatedData v ε (x - w) * kernel w) =
      (fun w => u (x - w) * kernel w + M * kernel w) := by
    funext w
    by_cases zero : kernel w = 0
    · simp [zero]
    have hw : w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) ε := by rw [← support]; exact zero
    have sample : x - w ∈ closedBall x ε := by
      simpa [mem_closedBall,dist_eq_norm] using (mem_ball_zero_iff.mp hw).le
    have value : truncatedData v ε (x - w) = u (x - w) + M := by
      unfold truncatedData v
      rw [sup_eq_left.mpr (EReal.coe_le_coe (lower _ sample)),EReal.toReal_coe]
    rw [value,add_mul]
  have constant : Integrable (fun w => M * kernel w) :=
    (smooth.continuous.integrable_of_hasCompactSupport compact).const_mul M
  change Integrable (fun w => truncatedData v ε (x - w) * kernel w) at integrable
  rw [separate] at integrable
  have data : Integrable (fun w => u (x - w) * kernel w) := by
    exact (integrable.sub constant).congr (Eventually.of_forall fun w => add_sub_cancel_right _ _)
  rw [swap]
  change (∫ w, truncatedData v ε (x - w) * kernel w) = _
  rw [separate,integral_add data constant,integral_const_mul,show (∫ w, kernel w) = 1 from mass,
    mul_one]

private lemma pluriharmonicRadialLower (opened : IsOpen D) (h : definition_2_4_8 D u)
    {C ε : ℝ} (pos : 0 < C) (radius : 0 < ε)
    (mass : (∫ w : EuclideanSpace ℂ (Fin n), p086_l11 C ε w) = 1)
    {x : EuclideanSpace ℂ (Fin n)} (inside : x ∈ innerRegion D ε) :
    u x ≤ ∫ w, u (x - w) * p086_l11 C ε w := by
  have subset : closedBall x ε ⊆ D := by
    obtain ⟨r,larger,subset⟩ := inside
    exact (closedBall_subset_closedBall larger.le).trans subset
  obtain ⟨M,bound⟩ := (isCompact_closedBall x ε).exists_bound_of_continuousOn
    (h.1.continuousOn.mono subset)
  have lower (y) (hy : y ∈ closedBall x ε) : -1 / ε ≤ u y + M := by
    have left := (abs_le.mp (show |u y| ≤ M from bound y hy)).1
    rw [neg_div]
    linarith [one_div_pos.mpr radius]
  have estimate := EReal.coe_le_coe_iff.mp (p087_l37 opened (shiftedPluriharmonic h M)
    pos radius mass inside)
  rw [shiftedMollification h pos radius mass inside lower] at estimate
  exact le_of_add_le_add_right estimate

private lemma pluriharmonicRadialIdentity (opened : IsOpen D) (h : definition_2_4_8 D u)
    {C ε : ℝ} (pos : 0 < C) (radius : 0 < ε)
    (mass : (∫ w : EuclideanSpace ℂ (Fin n), p086_l11 C ε w) = 1)
    {x : EuclideanSpace ℂ (Fin n)} (inside : x ∈ innerRegion D ε) :
    (∫ w, u (x - w) * p086_l11 C ε w) = u x := by
  have negative : definition_2_4_8 D (-u) := ⟨h.1.neg,fun a b => (h.2 a b).neg⟩
  have other := pluriharmonicRadialLower opened negative pos radius mass inside
  simp only [Pi.neg_apply,neg_mul,integral_neg,neg_le_neg_iff] at other
  exact le_antisymm other (pluriharmonicRadialLower opened h pos radius mass inside)

theorem exercise_2_4_28 (opened : IsOpen D) (h : definition_2_4_8 D u) :
    (∀ C ε : ℝ, 0 < C → 0 < ε →
      (∫ w : EuclideanSpace ℂ (Fin n), p086_l11 C ε w) = 1 →
      ∀ x ∈ innerRegion D ε, (∫ w, u (x - w) * p086_l11 C ε w) = u x) ∧
    ContDiffOn ℝ ∞ u D := by
  refine ⟨fun _ _ pos radius mass _ inside =>
    pluriharmonicRadialIdentity opened h pos radius mass inside,?_⟩
  intro x hx
  obtain ⟨C,pos,_,unit⟩ := p086_l16 (G := EuclideanSpace ℂ (Fin n)) volume
  obtain ⟨r,positive,subset⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds hx)
  -- Use a single shift for all centers near x.
  obtain ⟨M,bound⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (h.1.continuousOn.mono subset)
  let ε := r / 3
  have radius : 0 < ε := by unfold ε; positivity
  have inside : x ∈ innerRegion D ε := ⟨r,by unfold ε; linarith,subset⟩
  have sub := shiftedPluriharmonic h M
  have smooth := (p086_l71 volume sub.1 sub.2.1 pos radius inside).2.2.2
  apply ContDiffAt.contDiffWithinAt
  apply (smooth.sub (contDiffAt_const (c := M))).congr_of_eventuallyEq
  filter_upwards [(innerRegion_open D ε).mem_nhds inside,ball_mem_nhds x radius] with y hy near
  have lower (z) (hz : z ∈ closedBall y ε) : -1 / ε ≤ u z + M := by
    have small : z ∈ closedBall x r := by
      apply mem_closedBall.mpr
      have close := mem_ball.mp near
      have sample := mem_closedBall.mp hz
      unfold ε at close sample
      linarith [dist_triangle z y x]
    have left := (abs_le.mp (show |u z| ≤ M from bound z small)).1
    rw [neg_div]
    linarith [one_div_pos.mpr radius]
  rw [shiftedMollification h pos radius (unit ε radius) hy lower,
    pluriharmonicRadialIdentity opened h pos radius (unit ε radius) hy,add_sub_cancel_right]
abbrev PluriharmonicRadialSmoothing := @exercise_2_4_28

end PluriharmonicSmoothing

-- Local bounds on the data pass to the integral. At a point with
-- value −∞ only the upper bound is needed, including for the cutoff.
lemma continuousMollificationLimit (μ : Measure G) [Measure.IsAddHaarMeasure μ]
    {U : Set G} {f : G → EReal} (opened : IsOpen U) (finite : ∀ z ∈ U, f z ≠ ⊤)
    (cont : ContinuousOn f U) {C : ℝ} (pos : 0 < C)
    (unit : ∀ ε : ℝ, 0 < ε → (∫ w, p086_l11 C ε w ∂μ) = 1)
    {x : G} (inside : x ∈ U) :
    Tendsto (fun u : ℝ × G => (↑(mollified μ f C u.1 u.2) : EReal))
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (f x)) := by
  have near := opened.mem_nhds inside
  have continuous := cont.continuousAt near
  rw [tendsto_order]
  constructor
  · intro a below
    obtain ⟨b,ab,bx⟩ := EReal.exists_between_coe_real below
    have samples := controlSamples near (continuous.eventually (lt_mem_nhds bx))
    filter_upwards [samples] with u hu
    obtain ⟨radius,inner,lower⟩ := hu
    have support := p086_l14 (G := G) pos radius
    obtain ⟨_,integrable,swap,_⟩ := p086_l71 μ finite cont.upperSemicontinuousOn pos radius inner
    refine ab.trans_le (EReal.coe_le_coe ?_)
    rw [swap]
    calc
      b = ∫ w, b * p086_l11 C u.1 w ∂μ := by rw [integral_const_mul,unit _ radius,mul_one]
      _ ≤ _ := by
        apply integral_mono ((support.1.continuous.integrable_of_hasCompactSupport
          support.2.2.2).const_mul b) integrable
        intro w
        by_cases zero : p086_l11 C u.1 w = 0
        · simp [zero]
        have hw : w ∈ ball (0 : G) u.1 := by rw [← support.2.2.1]; exact zero
        apply mul_le_mul_of_nonneg_right _ (support.2.1 w)
        have top : (f (u.2 - w) ⊔ (↑(-1 / u.1) : EReal)) ≠ ⊤ := by
          obtain ⟨r,larger,subset⟩ := inner
          have member : u.2 - w ∈ closedBall u.2 r := by
            simpa [mem_closedBall,dist_eq_norm] using (mem_ball_zero_iff.mp hw).le.trans larger.le
          exact (sup_lt_iff.mpr ⟨(finite _ (subset member)).lt_top,(EReal.coe_ne_top _).lt_top⟩).ne
        exact EReal.coe_le_coe_iff.mp (((lower w hw).le.trans le_sup_left).trans
          (EReal.le_coe_toReal top))
  · exact mollificationEventuallyBelow μ opened finite cont.upperSemicontinuousOn pos unit inside

local instance : UniformSpace EReal := uniformSpaceOfCompactR1

theorem exercise_2_4_29 (μ : Measure G) [Measure.IsAddHaarMeasure μ]
    {U K : Set G} {f : G → EReal} (opened : IsOpen U) (h : p084_l03 U f)
    (cont : ContinuousOn f U) (compact : IsCompact (closure K)) (subset : closure K ⊆ U)
    {C : ℝ} (pos : 0 < C) (unit : ∀ ε : ℝ, 0 < ε → (∫ w, p086_l11 C ε w ∂μ) = 1) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), K ⊆ innerRegion U ε) ∧
    TendstoUniformlyOn (fun ε z => (↑(mollified μ f C ε z) : EReal)) f (𝓝[>] (0 : ℝ)) K := by
  constructor
  · obtain ⟨r,positive,around⟩ := compact.exists_cthickening_subset_open opened subset
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds positive)] with ε small
    exact fun x hx => ⟨r,small,(closedBall_subset_cthickening (subset_closure hx) r).trans around⟩
  · apply TendstoUniformlyOn.mono _ (subset_closure (s := K))
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact compact).mp
    apply TendstoLocallyUniformlyOn.mono _ subset
    rw [opened.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x hx
    have limit := continuousMollificationLimit μ opened h.1 cont pos unit hx
    exact (((cont.continuousAt (opened.mem_nhds hx)).tendsto.comp tendsto_snd).prodMk_nhds
      limit).mono_right (nhds_le_uniformity _)
abbrev UniformConvergenceOfMollifications := @exercise_2_4_29

-- For real-valued continuous data this is uniform convergence in the
-- usual real norm, independently of the extended-real uniformity.
lemma realMollificationsConverge (μ : Measure G) [Measure.IsAddHaarMeasure μ]
    {U K : Set G} {f : G → ℝ} (opened : IsOpen U) (cont : ContinuousOn f U)
    (compact : IsCompact (closure K)) (subset : closure K ⊆ U)
    {C : ℝ} (pos : 0 < C) (unit : ∀ ε : ℝ, 0 < ε → (∫ w, p086_l11 C ε w ∂μ) = 1) :
    TendstoUniformlyOn (fun ε => mollified μ (fun z => ↑(f z)) C ε) f (𝓝[>] (0 : ℝ)) K := by
  apply TendstoUniformlyOn.mono _ (subset_closure (s := K))
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact compact).mp
  apply TendstoLocallyUniformlyOn.mono _ subset
  rw [opened.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have limit := continuousMollificationLimit μ opened (fun _ _ => EReal.coe_ne_top _)
    (continuous_coe_real_ereal.comp_continuousOn cont) pos unit hx
  exact (((cont.continuousAt (opened.mem_nhds hx)).tendsto.comp tendsto_snd).prodMk_nhds
    (EReal.tendsto_coe.mp limit)).mono_right (nhds_le_uniformity _)

end Mollification

section DerivativeConvergence

open MeasureTheory

variable {X : Type} {Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [FiniteDimensional ℂ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

-- On an interior patch the cutoff is inactive. Use the ordinary
-- convolution for the function and its successive derivatives.
private def average (μ : Measure X) (C ε : ℝ) (F : X → Y) : X → Y :=
  convolution (p086_l11 C ε) F (ContinuousLinearMap.lsmul ℝ ℝ) μ

private lemma averageLimit (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {C : ℝ} (pos : 0 < C) (unit : ∀ ε : ℝ, 0 < ε → (∫ w, p086_l11 C ε w ∂μ) = 1)
    {F : X → Y} (cont : Continuous F) (compact : HasCompactSupport F) (x : X) :
    Tendsto (fun p : ℝ × X => average μ C p.1 F p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (F x)) := by
  rw [Metric.tendsto_nhds]
  intro δ positive
  have samples := controlSamples (U := univ) (x := x) univ_mem
    (cont.continuousAt.eventually (ball_mem_nhds (F x) (half_pos positive)))
  filter_upwards [samples] with p hp
  obtain ⟨radius,_,close⟩ := hp
  let kernel := p086_l11 (G := X) C p.1
  obtain ⟨smooth,nonnegative,support,finite⟩ := p086_l14 (G := X) pos radius
  have mass : (∫ w, kernel w ∂μ) = 1 := unit _ radius
  have integrable : Integrable kernel μ := smooth.continuous.integrable_of_hasCompactSupport finite
  have product : Integrable (fun w => kernel w • F (p.2 - w)) μ :=
    compact.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      integrable.locallyIntegrable cont p.2
  have error : average μ C p.1 F p.2 - F x =
      ∫ w, kernel w • (F (p.2 - w) - F x) ∂μ := by
    simp_rw [smul_sub]
    rw [integral_sub product (integrable.smul_const (F x)),integral_smul_const,mass,one_smul]
    rfl
  rw [dist_eq_norm,error]
  refine lt_of_le_of_lt ?_ (half_lt_self positive)
  calc
    _ ≤ ∫ w, kernel w * (δ / 2) ∂μ := by
      apply norm_integral_le_of_norm_le (integrable.mul_const _)
      filter_upwards with w
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (nonnegative w)]
      by_cases zero : p086_l11 C p.1 w = 0
      · simp [kernel,zero]
      have within : w ∈ ball (0 : X) p.1 := by rw [← support]; exact zero
      apply mul_le_mul_of_nonneg_left _ (nonnegative w)
      simpa [dist_eq_norm] using (mem_ball.mp (close w within)).le
    _ = δ / 2 := by rw [integral_mul_const,mass,one_mul]

-- Differentiating the translated data gives the convolution of the
-- derivative. Currying identifies its next derivative isometrically.
private lemma averageDerivativeLimit (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {C : ℝ} (pos : 0 < C) (unit : ∀ ε : ℝ, 0 < ε → (∫ w, p086_l11 C ε w ∂μ) = 1)
    (x : X) (j : ℕ) {F : X → Y} (smooth : ContDiff ℝ j F) (compact : HasCompactSupport F) :
    Tendsto (fun p : ℝ × X => iteratedFDeriv ℝ j (average μ C p.1 F) p.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 x) (𝓝 (iteratedFDeriv ℝ j F x)) := by
  induction j generalizing Y with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ X Y).symm.continuous.continuousAt.tendsto.comp
      (averageLimit μ pos unit smooth.continuous compact x)
  | succ j ih =>
    have derivative (ε : ℝ) (radius : 0 < ε) :
        fderiv ℝ (average μ C ε F) = average μ C ε (fderiv ℝ F) := by
      obtain ⟨regular,_,_,finite⟩ := p086_l14 (G := X) pos radius
      have first : ContDiff ℝ 1 F := smooth.of_le (by simp)
      funext y
      exact (compact.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (μ := μ) ((regular.continuous.integrable_of_hasCompactSupport finite).locallyIntegrable)
        first y).fderiv
    have next : ContDiff ℝ j (fderiv ℝ F) := smooth.fderiv_right (by simp)
    have limit := ih next (compact.fderiv ℝ)
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    apply ((continuousMultilinearCurryRightEquiv' ℝ j X Y).symm.continuous.continuousAt.tendsto.comp
      limit).congr'
    filter_upwards [tendsto_fst.eventually (show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from
      self_mem_nhdsWithin)] with p hp
    simp only [Function.comp_apply,iteratedFDeriv_succ_eq_comp_right,derivative p.1 hp]

-- Work near x with a compactly supported C^k extension. Both the
-- spatial cutoff and Lebl's lower truncation disappear in this patch.
private lemma localAverageAgreement (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {f F : X → ℝ} {x : X} (cont : ContinuousAt f x) (same : F =ᶠ[𝓝 x] f)
    {C : ℝ} (pos : 0 < C) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 x,
      mollified μ (fun z => ↑(f z)) C p.1 =ᶠ[𝓝 p.2] average μ C p.1 F := by
  let W := {z | F z = f z ∧ f x - 1 < f z}
  have near : W ∈ 𝓝 x :=
    inter_mem same (cont.preimage_mem_nhds (lt_mem_nhds (sub_one_lt (f x))))
  have samples := controlSamples near (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have cutoff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -1 / ε ≤ f x - 1 := by
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (-(f x - 1)))]
      with ε hε
    rw [neg_div,one_div]
    exact neg_le.mpr hε
  filter_upwards [samples,tendsto_fst.eventually cutoff] with p hp cut
  obtain ⟨radius,⟨r,larger,subset⟩,_⟩ := hp
  have support := (p086_l14 (G := X) pos radius).2.2.1
  filter_upwards [ball_mem_nhds p.2 (sub_pos.mpr larger)] with y hy
  have swap : mollified μ (fun z => ↑(f z)) C p.1 y =
      ∫ w, truncatedData (fun z => ↑(f z)) p.1 (y - w) * p086_l11 C p.1 w ∂μ :=
    convolution_mul_swap
  rw [swap]
  unfold average convolution
  apply integral_congr_ae
  filter_upwards with w
  change truncatedData _ _ _ * _ = p086_l11 C p.1 w * F (y - w)
  by_cases zero : p086_l11 C p.1 w = 0
  · simp [zero]
  have hw : w ∈ ball (0 : X) p.1 := by rw [← support]; exact zero
  have small : dist (y - w) y < p.1 := by
    simpa [dist_eq_norm] using mem_ball_zero_iff.mp hw
  have inside : y - w ∈ closedBall p.2 r := by
    apply mem_closedBall.mpr
    linarith [mem_ball.mp hy,dist_triangle (y - w) y p.2]
  obtain ⟨agree,lower⟩ := subset inside
  unfold truncatedData
  rw [agree,sup_eq_left.mpr (EReal.coe_le_coe (cut.trans lower.le)),EReal.toReal_coe,mul_comm]

theorem exercise_2_4_30 (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    {U K : Set X} {f : X → ℝ} (opened : IsOpen U) {k : ℕ} (smooth : ContDiffOn ℝ k f U)
    (compact : IsCompact (closure K)) (subset : closure K ⊆ U)
    {C : ℝ} (pos : 0 < C) (unit : ∀ ε : ℝ, 0 < ε → (∫ w, p086_l11 C ε w ∂μ) = 1)
    (j : ℕ) (order : j ≤ k) :
    TendstoUniformlyOn (fun ε => iteratedFDeriv ℝ j (mollified μ (fun z => ↑(f z)) C ε))
      (iteratedFDeriv ℝ j f) (𝓝[>] (0 : ℝ)) K := by
  apply TendstoUniformlyOn.mono _ (subset_closure (s := K))
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact compact).mp
  apply TendstoLocallyUniformlyOn.mono _ subset
  rw [opened.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have near := opened.mem_nhds hx
  obtain ⟨r,positive,contains⟩ := Metric.nhds_basis_closedBall.mem_iff.mp near
  let bump : ContDiffBump x := ⟨r / 2,r,half_pos positive,half_lt_self positive⟩
  let F := (bump : X → ℝ) * f
  have finite : HasCompactSupport F := bump.hasCompactSupport.mul_right
  have regular : ContDiff ℝ k F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact bump.contDiff.contDiffAt.mul (smooth.contDiffAt (opened.mem_nhds hy))
    have outside : r < dist y x := lt_of_not_ge fun le => hy (contains (mem_closedBall.mpr le))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds outside)] with z hz
    have vanish : bump z = 0 := bump.zero_of_le_dist (le_of_lt hz)
    simp [F,vanish]
  have same : F =ᶠ[𝓝 x] f := by
    filter_upwards [ball_mem_nhds x bump.rIn_pos] with z hz
    simp [F,bump.one_of_mem_closedBall (ball_subset_closedBall hz)]
  have bound : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast order
  have continuity := (smooth.contDiffAt near).continuousAt_iteratedFDeriv bound
  have limit := averageDerivativeLimit μ pos unit x j (regular.of_le bound) finite
  rw [(same.iteratedFDeriv ℝ j).self_of_nhds] at limit
  refine ((continuity.tendsto.comp tendsto_snd).prodMk_nhds ?_).mono_right (nhds_le_uniformity _)
  apply limit.congr'
  filter_upwards [localAverageAgreement μ (smooth.contDiffAt near).continuousAt same pos] with p hp
  exact (hp.iteratedFDeriv ℝ j).self_of_nhds.symm
abbrev UniformConvergenceOfMollifiedDerivatives := @exercise_2_4_30

end DerivativeConvergence

end Smoothing

section Rado

variable {a : ℂ} {r : ℝ} {f : ℂ → ℂ} {u : ℂ → ℝ}

private lemma nonzeroDiscOpen (cont : ContinuousOn f (closedBall a r)) :
    IsOpen {z ∈ ball a r | f z ≠ 0} := by
  simpa only [mem_compl_iff,mem_singleton_iff] using!
    (cont.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
      (isClosed_singleton (x := (0 : ℂ))).isOpen_compl

-- The comparison error is harmonic off the zeros. At a zero the
-- logarithm is minus infinity, so local comparison there is automatic.
private lemma radoLogComparison (radius : 0 < r) (cont : ContinuousOn f (closedBall a r))
    (hol : DifferentiableOn ℂ f {z ∈ ball a r | f z ≠ 0})
    (small : ∀ z ∈ closedBall a r, ‖f z‖ < 1) (regular : ContinuousOn u (closedBall a r))
    (harmonic : HarmonicOnNhd u {z ∈ ball a r | f z ≠ 0})
    (edge : ∀ z ∈ sphere a r, u z = 0) {t : ℝ} (pos : 0 < t) :
    ∀ z ∈ closedBall a r, ↑t * logValue (f z) ≤ (↑(u z) : EReal) := by
  let D := {z ∈ ball a r | f z ≠ 0}
  have opened : IsOpen D := nonzeroDiscOpen cont
  let L := logValue ∘ f
  have negative (z) (hz : z ∈ closedBall a r) : L z < (↑(0 : ℝ) : EReal) :=
    (logValue_lt _ _).mpr (by simpa using small z hz)
  have logSub : p078_l30 D L := by
    have restriction := (log_modulus_psh opened hol).2.2 0 1
    have identity : line (0 : ℂ) 1 = id := by funext z; simp [line]
    simpa [identity,L] using restriction
  let v (z) := ↑t * L z + (↑(-u z) : EReal)
  obtain ⟨finite,upper⟩ := positiveScale_upper pos (fun z hz => (negative z hz).ne_top)
    (log_usc cont)
  have usc : UpperSemicontinuousOn v (closedBall a r) := usc_translate upper regular.neg
  have sub : p078_l30 (ball a r) v := by
    apply local_subharmonic _ (usc.mono ball_subset_closedBall)
    · intro z hz finiteValue
      have nz : f z ≠ 0 := by
        intro zero
        simp [v,L,logValue,zero,EReal.coe_mul_bot_of_pos pos] at finiteValue
      exact ⟨D,opened,⟨hz,nz⟩,sep_subset _ _,translate (logSub.positiveScale pos) harmonic.neg⟩
    · intro z hz
      exact (EReal.add_lt_add_right_coe (finite z (ball_subset_closedBall hz)).lt_top
        (-u z)).ne_top
  have test (z) : v z ≤ (↑(0 : ℝ) : EReal) ↔ ↑t * L z ≤ (↑(u z) : EReal) := by
    unfold v
    rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot (-u z)))
      (.inl (EReal.coe_ne_top (-u z)))]
    simp
  have boundary (z) (hz : z ∈ sphere a r) : v z ≤ (↑(0 : ℝ) : EReal) := by
    rw [test,edge z hz,positiveScale_le pos,zero_div]
    exact (negative z (sphere_subset_closedBall hz)).le
  intro z hz
  apply (test z).mp
  rcases (mem_closedBall.mp hz).lt_or_eq with inside | rim
  · apply exercise_2_4_12 isOpen_ball isBounded_ball _ sub continuousOn_const
      (harmonicOnNhd_const (0 : ℝ)) _ z (mem_ball.mpr inside)
    · rwa [closure_ball _ radius.ne']
    · rwa [frontier_ball _ radius.ne']
  exact boundary z (mem_sphere.mpr rim)

theorem p089_l44 (radius : 0 < r) (cont : ContinuousOn f (closedBall a r))
    (hol : DifferentiableOn ℂ f {z ∈ ball a r | f z ≠ 0})
    (regular : ContinuousOn u (closedBall a r))
    (harmonic : HarmonicOnNhd u {z ∈ ball a r | f z ≠ 0}) :
    p079_l27 (ball a r) u (discPoisson a r u) ∧
    ∃ M : ℝ, 0 < M ∧ (∀ z ∈ closedBall a r, ‖f z / M‖ < 1) ∧
      ∀ t : ℝ, 0 < t → ∀ z ∈ closedBall a r,
        ↑t * logValue (f z / M) ≤ (↑(discPoisson a r u z - u z) : EReal) ∧
        (↑(discPoisson a r u z - u z) : EReal) ≤ -(↑t * logValue (f z / M)) := by
  have replacement := (exercise_2_4_6 radius (regular.mono sphere_subset_closedBall)).1
  refine ⟨replacement,?_⟩
  obtain ⟨harm,continuous,trace⟩ := replacement
  rw [closure_ball _ radius.ne'] at continuous
  rw [frontier_ball _ radius.ne'] at trace
  obtain ⟨B,bound⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn cont
  let M := |B| + 1
  have pos : 0 < M := by unfold M; positivity
  let g (z) := f z / (M : ℂ)
  have small (z) (hz : z ∈ closedBall a r) : ‖g z‖ < 1 := by
    unfold g
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,
      div_lt_one pos]
    unfold M
    linarith [bound z hz,le_abs_self B]
  have nonzero := ofReal_ne_zero.mpr pos.ne'
  have same : {z ∈ ball a r | g z ≠ 0} = {z ∈ ball a r | f z ≠ 0} := by
    ext z
    simp [g,div_eq_zero_iff,nonzero]
  have smooth : DifferentiableOn ℂ g {z ∈ ball a r | g z ≠ 0} := by
    rw [same]
    exact hol.div_const _
  let error := discPoisson a r u - u
  have off : HarmonicOnNhd error {z ∈ ball a r | g z ≠ 0} := by
    rw [same]
    exact (harm.mono (sep_subset _ _)).sub harmonic
  have vanish (z) (hz : z ∈ sphere a r) : error z = 0 := sub_eq_zero.mpr (trace hz)
  have cg : ContinuousOn g (closedBall a r) := cont.div_const _
  refine ⟨M,pos,small,?_⟩
  intro t ht z hz
  refine ⟨radoLogComparison radius cg smooth small (continuous.sub regular) off vanish ht z hz,?_⟩
  have opposite := radoLogComparison radius cg smooth small (continuous.sub regular).neg
    off.neg (fun y hy => neg_eq_zero.mpr (vanish y hy)) ht z hz
  rw [Pi.neg_apply,EReal.coe_neg] at opposite
  exact EReal.le_neg.mp opposite
abbrev RadoPoissonComparison := @p089_l44

-- Let the coefficient of the logarithm tend to zero. Any remaining
-- disagreement is open and contained in the interior of the zero set.
private lemma radoHarmonicComponent (radius : 0 < r) (cont : ContinuousOn f (closedBall a r))
    (hol : DifferentiableOn ℂ f {z ∈ ball a r | f z ≠ 0})
    (regular : ContinuousOn u (closedBall a r))
    (harmonic : HarmonicOnNhd u {z ∈ ball a r | f z ≠ 0})
    (vanish : ∀ z, f z = 0 → u z = 0) : HarmonicOnNhd u (ball a r) := by
  let P := discPoisson a r u
  obtain ⟨⟨harm,continuous,trace⟩,M,pos,_,compare⟩ := p089_l44 radius cont hol regular harmonic
  rw [closure_ball _ radius.ne'] at continuous
  rw [frontier_ball _ radius.ne'] at trace
  have agree (z) (hz : z ∈ closedBall a r) (nz : f z ≠ 0) : P z = u z := by
    have nonzero := div_ne_zero nz (ofReal_ne_zero.mpr pos.ne')
    let L := Real.log ‖f z / M‖
    have bound (t : ℝ) (ht : 0 < t) : t * L ≤ P z - u z ∧ P z - u z ≤ -(t * L) := by
      have estimate := compare t ht z hz
      rw [logValue,if_neg nonzero,← EReal.coe_mul,← EReal.coe_neg,
        EReal.coe_le_coe_iff,EReal.coe_le_coe_iff] at estimate
      exact estimate
    have limit : Tendsto (fun t => t * L) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have near : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using near.mul_const L
    have first : 0 ≤ P z - u z :=
      le_of_tendsto limit (eventually_mem_nhdsWithin.mono fun t ht => (bound t ht).1)
    have second : P z - u z ≤ -0 :=
      ge_of_tendsto limit.neg (eventually_mem_nhdsWithin.mono fun t ht => (bound t ht).2)
    rw [neg_zero] at second
    exact sub_eq_zero.mp (le_antisymm second first)
  let V := {z ∈ ball a r | P z - u z ≠ 0}
  have diff : ContinuousOn (P - u) (closedBall a r) := continuous.sub regular
  have opened : IsOpen V := by
    simpa only [V,mem_compl_iff,mem_singleton_iff,Pi.sub_apply] using!
      (diff.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
        (isClosed_singleton (x := (0 : ℝ))).isOpen_compl
  have subset : V ⊆ ball a r := sep_subset _ _
  have across : closure V ⊆ closedBall a r :=
    closure_minimal (subset.trans ball_subset_closedBall) isClosed_closedBall
  have zero (z) (hz : z ∈ V) : u z = 0 := by
    apply vanish
    by_contra nonzero
    exact hz.2 (sub_eq_zero.mpr (agree z (across (subset_closure hz)) nonzero))
  have onV : HarmonicOnNhd u V := by
    intro z hz
    have localEq : u =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [opened.mem_nhds hz] with y hy
      exact zero y hy
    exact (harmonicAt_congr_nhds localEq).mpr (harmonicAt_const _)
  have boundary (z) (hz : z ∈ frontier V) : (P - u) z = 0 := by
    rcases (mem_closedBall.mp (across hz.1)).lt_or_eq with inner | rim
    · by_contra different
      exact hz.2 (opened.interior_eq.symm ▸ (show z ∈ V from ⟨mem_ball.mpr inner,different⟩))
    exact sub_eq_zero.mpr (trace (mem_sphere.mpr rim))
  have bounded := isBounded_ball.subset subset
  have error : HarmonicOnNhd (P - u) V := (harm.mono subset).sub onV
  have upper := exercise_2_4_12 opened bounded
    (continuous_coe_real_ereal.comp_continuousOn (diff.mono across)).upperSemicontinuousOn
    (subharmonic_of_harmonic error) continuousOn_const (harmonicOnNhd_const 0)
    (fun z hz => EReal.coe_le_coe (boundary z hz).le)
  have lower := exercise_2_4_12 opened bounded continuousOn_const.upperSemicontinuousOn
    (subharmonic_of_harmonic (harmonicOnNhd_const 0)) (diff.mono across) error
    (fun z hz => EReal.coe_le_coe (boundary z hz).ge)
  have same (z) (hz : z ∈ ball a r) : P z = u z := by
    by_contra ne
    have member : z ∈ V := ⟨hz,sub_ne_zero.mpr ne⟩
    exact member.2 (le_antisymm (EReal.coe_le_coe_iff.mp (upper z member))
      (EReal.coe_le_coe_iff.mp (lower z member)))
  intro z hz
  have localEq : P =ᶠ[𝓝 z] u := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact same y hy
  exact (harmonicAt_congr_nhds localEq).mp (harm z hz)

theorem p089_l70 (radius : 0 < r) (cont : ContinuousOn f (closedBall a r))
    (hol : DifferentiableOn ℂ f {z ∈ ball a r | f z ≠ 0}) :
    HarmonicOnNhd (fun z => (f z).re) (ball a r) ∧
    HarmonicOnNhd (fun z => (f z).im) (ball a r) ∧ DifferentiableOn ℂ f (ball a r) := by
  have opened := nonzeroDiscOpen cont
  obtain ⟨rePart,imPart⟩ := Chapter00.p010_l16 opened hol
  have realPart := radoHarmonicComponent radius cont hol
    (continuous_re.comp_continuousOn cont) rePart (fun _ zero => by simp [zero])
  have imaginaryPart := radoHarmonicComponent radius cont hol
    (continuous_im.comp_continuousOn cont) imPart (fun _ zero => by simp [zero])
  refine ⟨realPart,imaginaryPart,?_⟩
  by_cases patch : {z ∈ ball a r | f z ≠ 0}.Nonempty
  · obtain ⟨p,hp⟩ := patch
    obtain ⟨ρ,positive,contained⟩ := Metric.mem_nhds_iff.mp (opened.mem_nhds hp)
    have fit : ball p ρ ⊆ ball a r := contained.trans (sep_subset _ _)
    obtain ⟨g,analytic,realEq⟩ := realPart.exists_analyticOnNhd_ball_re_eq
    -- Match the additive constant of the conjugate on a nonzero patch.
    have difference : AnalyticOnNhd ℂ (g - f) (ball p ρ) := fun z hz =>
      (analytic z (fit hz)).sub (hol.analyticAt (opened.mem_nhds (contained hz)))
    obtain ⟨c,constant⟩ := difference.eq_const_of_re_eq_const (c₀ := 0)
      (fun z hz => by
        rw [Pi.sub_apply,sub_re]
        exact sub_eq_zero.mpr (realEq (fit hz)))
      isOpen_ball (isConnected_ball positive)
    let F := fun z => g z - c
    have localEq (z) (hz : z ∈ ball p ρ) : F z = f z := by
      unfold F
      exact sub_eq_iff_eq_add.mpr (by rw [← constant z hz,Pi.sub_apply]; abel)
    have full : AnalyticOnNhd ℂ F (ball a r) := fun z hz => (analytic z hz).sub analyticAt_const
    have purelyImaginary : c.re = 0 := by
      rw [← constant p (mem_ball_self positive),Pi.sub_apply,sub_re]
      exact sub_eq_zero.mpr (realEq hp.1)
    have reEq (z) (hz : z ∈ ball a r) : (F z).re = (f z).re := by
      unfold F
      rw [sub_re,purelyImaginary,sub_zero]
      exact realEq hz
    have imH : HarmonicOnNhd (fun z => (F z).im) (ball a r) :=
      fun z hz => (full z hz).harmonicAt_im
    have imEq := exercise_2_4_3 ⟨isOpen_ball,isConnected_ball radius⟩ (imH.sub imaginaryPart)
      isOpen_ball fit ⟨p,mem_ball_self positive⟩ (fun z hz => sub_eq_zero.mpr
        (congrArg Complex.im (localEq z hz)))
    exact full.differentiableOn.congr fun _ hz =>
      (Complex.ext (reEq _ hz) (sub_eq_zero.mp (imEq hz))).symm
  · exact (differentiableOn_const (0 : ℂ)).congr fun z hz => by
      by_contra ne
      exact patch ⟨z,hz,ne⟩
abbrev RadoHarmonicReconstruction := @p089_l70

end Rado

-- The exercise requests the dimension reduction; the planar assertion is
-- deliberately separate from this implication.
theorem exercise_2_4_31
    (plane : ∀ (V : Set ℂ) (g : ℂ → ℂ), IsOpen V → ContinuousOn g V →
      DifferentiableOn ℂ g {w ∈ V | g w ≠ 0} → DifferentiableOn ℂ g V)
    {n : ℕ} {W : Set (Space n)} {F : Space n → ℂ} (o : IsOpen W)
    (c : ContinuousOn F W) (d : definition_1_1_2 {z ∈ W | F z ≠ 0} F) :
    definition_1_1_2 W F := by
  refine ⟨local_of_continuous o c,fun x hx i => ?_⟩
  let D := (fun w => Function.update x i w) ⁻¹' W
  have u : IsOpen D := o.preimage (update_diff x i).continuous
  have b : ContinuousOn (slice F x i) D :=
    c.comp (update_diff x i).continuous.continuousOn (fun _ hz => hz)
  have p := plane D (slice F x i) u b (fun _ hz => (slice_at d hz).differentiableWithinAt)
  exact p.differentiableAt (u.mem_nhds (by simpa [D] using hx))
abbrev RadoReduction := @exercise_2_4_31

-- The disc proof applies around every point, including a zero with
-- a neighborhood on which the function vanishes identically.
lemma planarRado {D : Set ℂ} {g : ℂ → ℂ} (opened : IsOpen D) (cont : ContinuousOn g D)
    (hol : DifferentiableOn ℂ g {z ∈ D | g z ≠ 0}) : DifferentiableOn ℂ g D := by
  intro z hz
  obtain ⟨r,radius,subset⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (opened.mem_nhds hz)
  have localHol : DifferentiableOn ℂ g {w ∈ ball z r | g w ≠ 0} :=
    hol.mono fun _ hw => ⟨subset (ball_subset_closedBall hw.1),hw.2⟩
  have onDisc := (p089_l70 radius (cont.mono subset) localHol).2.2
  exact (onDisc.differentiableAt (ball_mem_nhds z radius)).differentiableWithinAt

theorem theorem_2_4_12 {n : ℕ} {W : Set (Space n)} {F : Space n → ℂ} (opened : IsOpen W)
    (cont : ContinuousOn F W) (hol : definition_1_1_2 {z ∈ W | F z ≠ 0} F) :
    definition_1_1_2 W F :=
  exercise_2_4_31 (fun _ _ => planarRado) opened cont hol
abbrev RadoExtension := @theorem_2_4_12

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02

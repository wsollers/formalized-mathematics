import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.DiscTests
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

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

lemma complexHessianMatrix_eval {u : Space n → ℝ} {p : Space n}
    (smooth : ContDiffAt ℝ 2 u p) (v : Space n) :
    star v ⬝ᵥ (complexHessianMatrix u p *ᵥ v) = p066_l90 u p v v := by
  have expand (w : Space n) :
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
  conv_rhs => rw [← symmetry v v,expand,map_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [product,map_mul,symmetry]
  rfl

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
end Smoothing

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

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02

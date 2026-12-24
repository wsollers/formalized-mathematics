import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.NormalGraph
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Convolution
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Forms
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Metric Filter Set MeasureTheory Chapter01
open scoped Topology Real

variable {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def cylinderChart (φ : Column n × X → Column n) (p : Column n × X) : Space n :=
  fun i => p.1 i + I * (φ p i : ℂ)

section GraphChart
open Chapter02
open scoped ContDiff

-- Split off the last complex coordinate, leaving the indexing of the
-- polynomials and the real integration variables unchanged.
private def splitLast (n : ℕ) : Space (n+1) ≃L[ℂ] Space n × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (fun i => z i.castSucc,z (Fin.last n))
      invFun := fun z => Fin.snoc z.1 z.2
      left_inv := by
        intro z; funext i; cases i using Fin.lastCases <;> simp
      right_inv := by
        intro z; apply Prod.ext
        · funext i; simp
        · simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

abbrev GraphParameters (n : ℕ) := Column (n+1) × Column n

-- The coordinates (x,y') are read from a complex point by omitting
-- only the last imaginary part.
def readGraph (z : Space (n+1)) : GraphParameters n :=
  (WithLp.toLp 2 (fun i => (z i).re),WithLp.toLp 2 (fun i => (z i.castSucc).im))

private lemma readGraph_cont : Continuous (readGraph (n := n)) := by
  apply Continuous.prodMk
  · exact (contDiff_euclidean (𝕜 := ℝ) (n := 1) |>.mpr
      (fun i => reCLM.contDiff.comp (show ContDiff ℝ 1 (fun z : Space (n+1) => z i) by fun_prop))).continuous
  · exact (contDiff_euclidean (𝕜 := ℝ) (n := 1) |>.mpr
      (fun i => imCLM.contDiff.comp (show ContDiff ℝ 1 (fun z : Space (n+1) => z i.castSucc) by fun_prop))).continuous

private def graphBase (u : GraphParameters n) : Space n × ℝ :=
  (fun j => u.1 j.castSucc + I * (u.2 j : ℂ),u.1 (Fin.last n))

private lemma graphBase_smooth : ContDiff ℝ ∞ (graphBase (n := n)) := by
  unfold graphBase
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro j
    exact (ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ (fun u : GraphParameters n => u.1 j.castSucc) by fun_prop)).add
      (contDiff_const.mul (ofRealCLM.contDiff.comp
        (show ContDiff ℝ ∞ (fun u : GraphParameters n => u.2 j) by fun_prop)))
  · fun_prop

-- Insert y' with final coordinate zero. The graph supplies precisely
-- the missing coordinate.
def freeImaginary (n : ℕ) : GraphParameters n →L[ℝ] Column (n+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 (Fin.snoc (fun j => u.2 j) 0)
      map_add' := by
        intro u v; ext j; cases j using Fin.lastCases <;> simp
      map_smul' := by
        intro a u; ext j; cases j using Fin.lastCases <;> simp }

def graphImaginary (h : GraphParameters n → ℝ) (u : GraphParameters n) : Column (n+1) :=
  freeImaginary n u + h u • EuclideanSpace.single (Fin.last n) 1

private lemma graphEntry (h : GraphParameters n → ℝ) (u : GraphParameters n) :
    (∀ j : Fin n, graphImaginary h u j.castSucc = u.2 j) ∧
    graphImaginary h u (Fin.last n) = h u := by
  constructor
  · intro j
    change (Fin.snoc (α := fun _ => ℝ) (fun k => u.2 k) (0 : ℝ)) j.castSucc +
      h u * (EuclideanSpace.single (Fin.last n) (1 : ℝ)) j.castSucc = _
    simp
  · change (Fin.snoc (α := fun _ => ℝ) (fun k => u.2 k) (0 : ℝ)) (Fin.last n) +
      h u * (EuclideanSpace.single (Fin.last n) (1 : ℝ)) (Fin.last n) = _
    simp

private lemma graph_read (h : GraphParameters n → ℝ) :
    Function.LeftInverse readGraph (cylinderChart (graphImaginary h)) := by
  intro u
  apply Prod.ext
  · ext j
    change ((u.1 j : ℂ) + I * (graphImaginary h u j : ℂ)).re = _
    simp
  · ext j
    change ((u.1 j.castSucc : ℂ) + I * (graphImaginary h u j.castSucc : ℂ)).im = _
    simp [(graphEntry h u).1]

private lemma graph_write (h : GraphParameters n → ℝ) (z : Space (n+1)) :
    (z (Fin.last n)).im = h (readGraph z) ↔
      cylinderChart (graphImaginary h) (readGraph z) = z := by
  constructor
  · intro eq
    funext j
    cases j using Fin.lastCases with
    | last =>
      apply Complex.ext <;> simp [cylinderChart,(graphEntry h (readGraph z)).2,← eq]
      rfl
    | cast j =>
      apply Complex.ext <;> simp [cylinderChart,(graphEntry h (readGraph z)).1] <;> rfl
  · intro eq
    have last := congrArg (fun w : Space (n+1) => (w (Fin.last n)).im) eq
    simpa [cylinderChart,(graphEntry h (readGraph z)).2] using last.symm

-- Substitution of the inverse affine change of coordinates preserves
-- holomorphic polynomials. Write out the coordinate polynomials first.
private lemma affinePolynomial {m : ℕ} (A : Space m ≃L[ℂ] Space m) (b : Space m)
    (c : MultiIndex m → ℂ) (S : Finset (MultiIndex m)) :
    ∃ P : MvPolynomial (Fin m) ℂ, ∀ z : Space m,
      MvPolynomial.eval z P = ∑ α ∈ S, p019_l30 c 0 (A z + b) α := by
  let Q (i : Fin m) : MvPolynomial (Fin m) ℂ :=
    (∑ j, MvPolynomial.X j * MvPolynomial.C (A (Pi.single j 1) i)) + MvPolynomial.C (b i)
  have eq (z : Space m) (i : Fin m) : MvPolynomial.eval z (Q i) = (A z + b) i := by
    have expand : ∑ j, z j • (Pi.single j 1 : Space m) = z := by
      funext j; simp [Finset.sum_apply,Pi.single_apply]
    have component := congrArg (fun w : Space m => A w i) expand
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at component
    simp [Q,component]
  refine ⟨∑ α ∈ S, MvPolynomial.C (c α) * ∏ i, Q i ^ α i,fun z => ?_⟩
  simp only [map_sum,map_mul,map_prod,map_pow,MvPolynomial.eval_C,eq,p019_l30,
    p018_l35,sub_zero]

private lemma readGraph_zero : readGraph (0 : Space (n+1)) = 0 := by
  apply Prod.ext <;> ext i <;> simp [readGraph]

private lemma graphBase_read (z : Space (n+1)) :
    graphBase (readGraph z) = ((splitLast n z).1,(splitLast n z).2.re) := by
  apply Prod.ext
  · funext j
    change (z j.castSucc).re + I * ((z j.castSucc).im : ℂ) = z j.castSucc
    rw [mul_comm I,Complex.re_add_im]
  · rfl

private lemma graphSmooth {h : GraphParameters n → ℝ} {u : GraphParameters n}
    (smooth : ContDiffAt ℝ ∞ h u) :
    ContDiffAt ℝ ∞ (graphImaginary h) u ∧
      ContDiffAt ℝ ∞ (cylinderChart (graphImaginary h)) u := by
  have d : ContDiffAt ℝ ∞ (graphImaginary h) u :=
    (freeImaginary n).contDiff.contDiffAt.add (smooth.smul contDiffAt_const)
  refine ⟨d,contDiffAt_pi.mpr ?_⟩
  intro j
  have dj := contDiffAt_euclidean.mp d j
  unfold cylinderChart
  apply ContDiffAt.add
  · exact ofRealCLM.contDiff.contDiffAt.comp u
      (show ContDiffAt ℝ ∞ (fun x : GraphParameters n => x.1 j) u by fun_prop)
  · exact contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp u dj)

private lemma graphSlope {h : GraphParameters n → ℝ} (flat : HasStrictFDerivAt h (0 : GraphParameters n →L[ℝ] ℝ) 0) :
    HasStrictFDerivAt (graphImaginary h) (freeImaginary n) 0 ∧
      ∀ x, freeImaginary n (x,0) = 0 := by
  constructor
  · have add := (freeImaginary n).hasStrictFDerivAt.add
      (flat.smul_const (EuclideanSpace.single (Fin.last n) (1 : ℝ)))
    simpa using! add
  · intro x
    ext j
    change (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin n => (0 : ℝ)) 0) j = 0
    cases j using Fin.lastCases <;> simp

-- The parameter box can be chosen inside any prescribed neighborhood.
-- On the smaller box the chart has compact image and the image contains
-- a relative neighborhood of p in the hypersurface.
private lemma cylinderNeighborhood {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Set E} {p : E} (F : Space (n+1) ≃L[ℂ] E) {h : GraphParameters n → ℝ}
    (smooth : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ h u) (zero : h 0 = 0)
    (chart : ∀ᶠ z in 𝓝 0, p + F z ∈ M ↔ cylinderChart (graphImaginary h) (readGraph z) = z)
    (W : Set E) (near : W ∈ 𝓝 p) :
    let Z := fun t => p + F (cylinderChart (graphImaginary h) t)
    ∃ a d : ℝ, 0 < a ∧ 0 < d ∧
      (∀ u ∈ closedBall (0 : Column (n+1)) a ×ˢ closedBall (0 : Column n) d,
        Z u ∈ M ∩ W ∧ ContDiffAt ℝ ∞ h u ∧ ContDiffAt ℝ ∞ Z u) ∧
      IsCompact (Z '' p120_l73 a d) ∧ Z '' p120_l73 a d ∈ 𝓝[M] p := by
  intro Z
  let C := cylinderChart (graphImaginary h)
  have origin : C 0 = 0 := by
    funext j
    simp [C,cylinderChart,graphImaginary,zero]
  have center : Z 0 = p := by change p + F (C 0) = p; rw [origin,map_zero,add_zero]
  have reg (t) (ht : ContDiffAt ℝ ∞ h t) : ContDiffAt ℝ ∞ Z t :=
    contDiffAt_const.add ((F.contDiff.restrict_scalars ℝ).contDiffAt.comp t (graphSmooth ht).2)
  have tend : Tendsto C (𝓝 0) (𝓝 0) := by
    simpa only [origin] using (show ContinuousAt C 0 from
      (graphSmooth smooth.self_of_nhds).2.continuousAt).tendsto
  have tendZ : Tendsto Z (𝓝 0) (𝓝 p) := by
    simpa only [center] using (reg 0 smooth.self_of_nhds).continuousAt.tendsto
  have localPatch : ∀ᶠ u in 𝓝 0,
      Z u ∈ M ∩ W ∧ ContDiffAt ℝ ∞ h u ∧ ContDiffAt ℝ ∞ Z u := by
    filter_upwards [smooth,tend.eventually chart,tendZ near] with u sm onGraph inW
    refine ⟨⟨onGraph.mpr ?_,inW⟩,sm,reg u sm⟩
    rw [show readGraph (C u) = u from graph_read h u]
  obtain ⟨a,ha,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp localPatch
  have all (u) (hu : u ∈ closedBall (0 : Column (n+1)) a ×ˢ closedBall (0 : Column n) a) :
      Z u ∈ M ∩ W ∧ ContDiffAt ℝ ∞ h u ∧ ContDiffAt ℝ ∞ Z u := by
    apply sub
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (mem_closedBall.mp hu.1) (mem_closedBall.mp hu.2)
  refine ⟨a,a,ha,ha,all,?_,?_⟩
  · apply ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
    intro u hu
    exact (all u ⟨closedBall_subset_closedBall (by linarith : a/4 ≤ a) hu.1,
      hu.2⟩).2.2.continuousAt.continuousWithinAt
  · let back (x) := F.symm (x - p)
    have t : Tendsto back (𝓝 p) (𝓝 0) := by
      simpa [back] using (show Continuous back by unfold back; fun_prop).continuousAt
        (x := p) |>.tendsto
    have read : Tendsto (readGraph ∘ back) (𝓝 p) (𝓝 0) := by
      simpa only [readGraph_zero] using readGraph_cont.continuousAt.tendsto.comp t
    have box : p120_l73 a a ∈ 𝓝 (0 : GraphParameters n) := by
      rw [show (0 : GraphParameters n) = (0,0) from rfl,nhds_prod_eq]
      exact prod_mem_prod (closedBall_mem_nhds _ (by positivity)) (closedBall_mem_nhds _ ha)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (t.eventually chart),
      mem_nhdsWithin_of_mem_nhds (read box)] with x hx eq small
    have inverse : p + F (back x) = x := by simp [back]
    refine ⟨readGraph (back x),small,?_⟩
    change p + F (cylinderChart (graphImaginary h) (readGraph (back x))) = x
    rw [eq.mp (by rwa [inverse]),inverse]

-- Page 120. Translate and rotate using Proposition 2.3.3. The graph
-- depends only on the hypersurface and the point. W may be any smaller
-- neighborhood on which the trace has a smooth representative.
theorem p120_l50 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Set E} {p : E}
    (dim : Module.finrank ℂ E = n + 1) (smooth : Hypersurface ∞ M) (hp : p ∈ M) :
    ∃ (F : Space (n+1) ≃L[ℂ] E) (h : GraphParameters n → ℝ),
      let φ := graphImaginary h
      let Z := fun u => p + F (cylinderChart φ u)
      (∀ z, ‖F z‖^2 = ‖euclid n (fun j => z j.castSucc)‖^2 + ‖z (Fin.last n)‖^2) ∧
      (∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ h u) ∧ h 0 = 0 ∧ fderiv ℝ h 0 = 0 ∧
      HasStrictFDerivAt φ (freeImaginary n) 0 ∧ (∀ x, freeImaginary n (x,0) = 0) ∧
      (∀ u, (∀ j : Fin n, φ u j.castSucc = u.2 j) ∧ φ u (Fin.last n) = h u) ∧
      Function.LeftInverse readGraph (cylinderChart φ) ∧
      (∀ᶠ z in 𝓝 0, p + F z ∈ M ↔ (z (Fin.last n)).im = h (readGraph z)) ∧
      (∀ W ∈ 𝓝 p, ∃ a d : ℝ, 0 < a ∧ 0 < d ∧
        (∀ u ∈ closedBall (0 : Column (n+1)) a ×ˢ closedBall (0 : Column n) d,
          Z u ∈ M ∩ W ∧ ContDiffAt ℝ ∞ h u ∧ ContDiffAt ℝ ∞ Z u) ∧
        IsCompact (Z '' p120_l73 a d) ∧ Z '' p120_l73 a d ∈ 𝓝[M] p) ∧
      ∀ (B : Space (n+1) ≃L[ℂ] E) (c : MultiIndex (n+1) → ℂ)
        (S : Finset (MultiIndex (n+1))), ∃ P : MvPolynomial (Fin (n+1)) ℂ,
        ∀ z : Space (n+1),
          MvPolynomial.eval z P = ∑ α ∈ S, p019_l30 c 0 (F.symm (B z - p)) α := by
  obtain ⟨r,reg⟩ := smooth p hp
  obtain ⟨A,ψ,unitary,regψ,value,slope,shape,_⟩ := proposition_2_3_3 dim reg
  let F := (splitLast n).trans A
  let h := ψ ∘ graphBase
  have base : graphBase (0 : GraphParameters n) = 0 := by
    rw [← readGraph_zero,graphBase_read,map_zero]
    exact Prod.ext rfl Complex.zero_re
  have tend : Tendsto (graphBase (n := n)) (𝓝 0) (𝓝 0) := by
    simpa only [base] using graphBase_smooth.continuous.continuousAt
      (x := (0 : GraphParameters n)) |>.tendsto
  have regular : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ h u := by
    filter_upwards [tend.eventually regψ] with u hu
    exact hu.comp u graphBase_smooth.contDiffAt
  have zero : h 0 = 0 := by simp only [h,Function.comp_apply,base,value]
  have flat : fderiv ℝ h 0 = 0 := by
    have d : DifferentiableAt ℝ ψ (graphBase 0) := by
      rw [base]
      exact regψ.self_of_nhds.differentiableAt (by simp)
    rw [show h = ψ ∘ graphBase from rfl,fderiv_comp _ d
      (graphBase_smooth.differentiable (by simp) _),base,slope]
    rfl
  have strict := regular.self_of_nhds.hasStrictFDerivAt (by simp)
  rw [flat] at strict
  have chart : ∀ᶠ z in 𝓝 0, p + F z ∈ M ↔ (z (Fin.last n)).im = h (readGraph z) := by
    have split : Tendsto (splitLast n) (𝓝 0) (𝓝 0) := by
      simpa using (splitLast n).continuous.continuousAt (x := 0) |>.tendsto
    filter_upwards [split.eventually shape] with z hz
    rw [show h (readGraph z) = _ from congrArg ψ (graphBase_read z)]
    exact hz
  obtain ⟨derivative,horizontal⟩ := graphSlope strict
  refine ⟨F,h,fun z => unitary (splitLast n z),regular,zero,flat,derivative,horizontal,
    graphEntry h,graph_read h,chart,?_,?_⟩
  · exact cylinderNeighborhood F regular zero
      (chart.mono fun z hz => hz.trans (graph_write h z))
  · intro B c S
    obtain ⟨P,eval⟩ := affinePolynomial (B.trans F.symm) (-F.symm p) c S
    refine ⟨P,fun z => ?_⟩
    rw [map_sub,sub_eq_add_neg]
    exact eval z

abbrev SmoothCylinderCoordinates := @p120_l50

end GraphChart

private lemma phase_re (φ : Column n × X → Column n) (p q : Column n × X) :
    (p118_l25 (cylinderChart φ p - cylinderChart φ q)).re =
      ‖p.1-q.1‖^2 - ‖φ p-φ q‖^2 := by
  rw [p118_l25,re_sum,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [cylinderChart,sq]

-- Put the time vector first; in particular its length goes to zero with
-- the transverse endpoint. No unit vector in that direction is required.
def cylinderJacobian (y : X) (G : Column n →L[ℝ] ℝ)
    (Z : Column n × X →L[ℝ] Space n) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  let v : Fin (n+1) → Column n × X :=
    Fin.cons (0,y) (fun j => (EuclideanSpace.single j 1,0))
  Matrix.of (Fin.cons (fun j => (G (v j).1 : ℂ)) (fun i j => Z (v j) i))

private lemma continuous_density :
    Continuous (fun a : X × (Column n →L[ℝ] ℝ) × (Column n × X →L[ℝ] Space n) =>
      (cylinderJacobian a.1 a.2.1 a.2.2).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [cylinderJacobian,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ] <;> fun_prop

def along (y : X) (u : Column n × ℝ) : Column n × X := (u.1,u.2 • y)

def cylinderDensity (φ : Column n × X → Column n) (f : Column n × X → ℂ)
    (g : Column n → ℝ) (y : X) (u : Column n × ℝ) :=
  ((π:ℂ)^((n:ℂ)/2))⁻¹ * f (along y u) *
    (cylinderJacobian y (fderiv ℝ g u.1) (fderiv ℝ (cylinderChart φ) (along y u))).det

private lemma continuous_cylinder {φ : Column n × X → Column n}
    {V : Set (Column n × X)} {K : Set (X × Column n × ℝ)}
    {f : Column n × X → ℂ} {g : Column n → ℝ}
    (cf : ContinuousOn f V) (dg : ContDiff ℝ 1 g)
    (dz : ContinuousOn (fderiv ℝ (cylinderChart φ)) V)
    (maps : MapsTo (fun a : X × Column n × ℝ => along a.1 a.2) K V) :
    ContinuousOn (fun a : X × Column n × ℝ => cylinderDensity φ f g a.1 a.2) K := by
  have ca : Continuous (fun a : X × Column n × ℝ => along a.1 a.2) := by
    unfold along; fun_prop
  have c := (dg.continuous_fderiv one_ne_zero).comp
    (continuous_snd.fst : Continuous (fun a : X × Column n × ℝ => a.2.1))
  have cc : ContinuousOn (fun a : X × Column n × ℝ =>
      (a.1, fderiv ℝ g a.2.1, fderiv ℝ (cylinderChart φ) (along a.1 a.2))) K :=
    continuous_fst.continuousOn.prodMk
      (c.continuousOn.prodMk (dz.comp ca.continuousOn maps))
  have jac := (continuous_density (X := X) (n := n)).comp_continuousOn cc
  unfold cylinderDensity
  exact (continuousOn_const.mul (cf.comp ca.continuousOn maps)).mul jac

private lemma away_center {φ : Column n × X → Column n}
    {f : Column n × X → ℂ} {g : Column n → ℝ} {r : ℝ} {y : X} {u : Column n × ℝ}
    (plateau : ∀ x, ‖x‖ ≤ r/2 → g x = 1)
    (nz : (ball (0:Column n) r ×ˢ Ioo (0:ℝ) 1).indicator (cylinderDensity φ f g y) u ≠ 0) :
    u ∈ ball (0:Column n) r ×ˢ Ioo (0:ℝ) 1 ∧ r/2 ≤ ‖u.1‖ := by
  let T := ball (0:Column n) r ×ˢ Ioo (0:ℝ) 1
  have ut : u ∈ T := by
    by_contra e
    exact nz (indicator_of_notMem e _)
  have low : r/2 ≤ ‖u.1‖ := by
    by_contra! e
    have eq : g =ᶠ[𝓝 u.1] fun _ => 1 :=
      (continuous_norm.continuousAt.eventually (gt_mem_nhds e)).mono fun x hx => plateau x hx.le
    have z := eq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_const_apply] at z
    apply nz
    rw [indicator_of_mem ut,cylinderDensity,z]
    apply mul_eq_zero_of_right
    exact Matrix.det_eq_zero_of_row_eq_zero 0 (by intro j; simp [cylinderJacobian])
  exact ⟨ut,low⟩

private lemma decay_of_compact [ProperSpace X] {r d : ℝ} (hr : 0 < r)
    {S T : Set (Column n × ℝ)} (incl : T ⊆ S) (k : IsCompact S)
    {F : X → Column n × ℝ → ℂ}
    (cd : ContinuousOn (fun a : X × Column n × ℝ => F a.1 a.2) (closedBall 0 d ×ˢ S))
    {Q : (Column n × X) × X → Column n × ℝ → ℂ}
    (annulus : ∀ b ∈ p120_l73 r d ×ˢ closedBall (0:X) d, ∀ u, T.indicator (F b.2) u ≠ 0 →
      ∃ t w : ℝ, r/4 ≤ t ∧ 0 ≤ w ∧ w ≤ (1/4)*t + r/16 ∧ (Q b u).re = t^2-w^2) :
    TendstoUniformlyOn (fun j : ℕ => fun b : (Column n × X) × X =>
      (j:ℝ)^((n:ℝ)/2) • ∫ u, exp (-(j:ℂ) * Q b u) * T.indicator (F b.2) u)
      0 atTop (p120_l73 r d ×ˢ closedBall 0 d) := by
  obtain ⟨C,bound⟩ := ((isCompact_closedBall (0:X) d).prod k).exists_bound_of_continuousOn cd
  have ig : Integrable (S.indicator (fun _ => C)) :=
    (integrable_indicator_iff k.measurableSet).mpr (integrableOn_const k.measure_lt_top.ne)
  refine claim_3_3_6_decay hr n
    (a := fun b : (Column n × X) × X => T.indicator (F b.2))
    (Q := Q)
    ig ?_ annulus
  · intro b hb u
    by_cases us : u ∈ S
    · rw [indicator_of_mem us]
      have e := bound (b.2,u) ⟨hb.2,us⟩
      by_cases ut : u ∈ T
      · rw [indicator_of_mem ut]; exact e
      rw [indicator_of_notMem ut,norm_zero]
      exact (norm_nonneg _).trans e
    simp [indicator_of_notMem us,indicator_of_notMem (mt (@incl u) us)]

private lemma phase_estimate {φ : Column n × X → Column n}
    {p q : Column n × X} {A d r : ℝ}
    (ha : 0 < A) (small : 2*A*d ≤ r/16)
    (t : ‖p.1‖ ≤ r/4) (lo : r/2 ≤ ‖q.1‖) (e : ‖p.2‖ ≤ d) (w : ‖q.2‖ ≤ d)
    (slope : ‖φ p - φ q‖ ≤ ‖p.1-q.1‖/4 + A*‖p.2-q.2‖) :
    ∃ a b : ℝ, r/4 ≤ a ∧ 0 ≤ b ∧ b ≤ (1/4)*a + r/16 ∧
      (p118_l25 (cylinderChart φ p - cylinderChart φ q)).re = a^2-b^2 := by
  refine ⟨‖p.1-q.1‖,‖φ p-φ q‖,?_,norm_nonneg _,?_,phase_re φ p q⟩
  · linarith only [t,lo,norm_sub_norm_le q.1 p.1,norm_sub_rev q.1 p.1]
  have h : ‖p.2 - q.2‖ ≤ 2*d := by linarith only [e,w,norm_sub_le p.2 q.2]
  exact slope.trans (by linarith only [small,mul_le_mul_of_nonneg_left h ha.le])

theorem claim_3_3_6 [ProperSpace X] {φ : Column n × X → Column n}
    {D : Column n × X →L[ℝ] Column n} (h : HasStrictFDerivAt φ D 0)
    (flat : ∀ x, D (x,0) = 0) {U : Set (Column n × X)} (hu : U ∈ 𝓝 0)
    (dz : ContinuousOn (fderiv ℝ (cylinderChart φ)) U) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧
      let V := closedBall (0:Column n) r ×ˢ closedBall (0:X) d
      let T := ball (0:Column n) r ×ˢ Ioo (0:ℝ) 1
      V ⊆ U ∧ ∀ (f : Column n × X → ℂ) (g : Column n → ℝ),
        ContinuousOn f V → ContDiff ℝ 1 g → (∀ x, ‖x‖ ≤ r/2 → g x = 1) →
        TendstoUniformlyOn (fun j : ℕ => fun b : (Column n × X) × X =>
          (j:ℝ)^((n:ℝ)/2) • ∫ u : Column n × ℝ,
            exp (-(j:ℂ) * p118_l25 (cylinderChart φ b.1 - cylinderChart φ (along b.2 u))) *
              T.indicator (cylinderDensity φ f g b.2) u)
          0 atTop (p120_l73 r d ×ˢ closedBall 0 d) := by
  obtain ⟨r,d,A,hr,hd,ha,small,sub,slope⟩ := p123_l13 h flat hu
  let B := closedBall (0:X) d
  let V := closedBall (0:Column n) r ×ˢ B
  let T := ball (0:Column n) r ×ˢ Ioo (0:ℝ) 1
  let S := closedBall (0:Column n) r ×ˢ Icc (0:ℝ) 1
  have incl : T ⊆ S := prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have k : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have maps : MapsTo (fun a : X × Column n × ℝ => along a.1 a.2) (B ×ˢ S) V := by
    as_aux_lemma =>
      rintro ⟨y,x,t⟩ ⟨hy,hx,ht⟩
      refine ⟨hx,?_⟩
      change t • y ∈ closedBall (0:X) d
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (by simpa [B,mem_closedBall] using hy)
  refine ⟨r,d,hr,hd,sub,?_⟩
  intro f g cf dg plateau
  have cd := continuous_cylinder cf dg (dz.mono sub) maps
  have decay := decay_of_compact hr incl k (F := cylinderDensity φ f g) cd
    (Q := fun b u => p118_l25 (cylinderChart φ b.1 - cylinderChart φ (along b.2 u)))
  apply decay
  as_aux_lemma =>
    intro b hb u nz
    obtain ⟨ut,low⟩ := away_center plateau nz
    have qv : along b.2 u ∈ V := @maps (b.2,u) (show (b.2,u) ∈ B ×ˢ S from ⟨hb.2,incl ut⟩)
    have pv : b.1 ∈ V :=
      ⟨closedBall_subset_closedBall (by linarith only [hr] : r/4 ≤ r) hb.1.1,hb.1.2⟩
    exact phase_estimate (p := b.1) (q := along b.2 u) ha small
      (mem_closedBall_zero_iff.mp hb.1.1) (by rw [show (along b.2 u).1 = u.1 from rfl]; exact low)
      (mem_closedBall_zero_iff.mp pv.2) (mem_closedBall_zero_iff.mp qv.2)
      (slope _ pv _ qv)
abbrev UniformCylinderDecay := @claim_3_3_6

section CylinderFaces

-- On real tangent vectors the form dz is the complex determinant.
-- Matrix.detRowAlternating takes its inputs in rows. Transposition
-- puts the vectors in columns, as in the cylinder Jacobian.
def complexVolume (n : ℕ) : (Space n) [⋀^Fin n]→L[ℝ] ℂ :=
  let volumeForm : (Space n) [⋀^Fin n]→L[ℂ] ℂ :=
    { Matrix.detRowAlternating with
      cont := by
        change Continuous (fun v : Fin n → Space n => (Matrix.of v).det)
        apply Continuous.matrix_det
        apply continuous_matrix
        intro i j
        simp only [Matrix.of_apply]
        fun_prop }
  volumeForm.restrictScalars ℝ

lemma complexVolume_apply (v : Fin n → Space n) :
    complexVolume n v = Matrix.det (Matrix.of fun i j => v j i) :=
  (Matrix.det_transpose (Matrix.of v)).symm

def segmentMap (n : ℕ) (y : X) : CylinderPoint n →L[ℝ] Column n × X :=
  (ContinuousLinearMap.fst ℝ (Column n) ℝ).prod
    ((ContinuousLinearMap.snd ℝ (Column n) ℝ).smulRight y)

def weightedCylinder (φ : Column n × X → Column n) (f : Column n × X → ℂ)
    (g : Column n → ℝ) (y : X) (j : ℕ) (w : Space n) : CylinderForm n :=
  fun u =>
    let p := along y u
    (((Real.sqrt j : ℂ)^n / (π:ℂ)^((n:ℂ)/2)) *
      exp (-(j:ℂ) * p118_l25 (w - cylinderChart φ p)) * g u.1 * f p) •
      (complexVolume n).compContinuousLinearMap
        ((fderiv ℝ (cylinderChart φ) p).comp (segmentMap n y))

-- Restriction to a face takes only x-derivatives, even on the upper
-- face. Absorb the determinant in the amplitude of the integral.
def sliceAmplitude (φ : Column n × X → Column n) (f : Column n × X → ℂ)
    (g : Column n → ℝ) (p : Column n × X) : ℂ :=
  g p.1 * f p * Matrix.det (Matrix.of fun i (k : Fin n) =>
    fderiv ℝ (cylinderChart φ) p (EuclideanSpace.single k 1,0) i)

def sliceIntegral (φ : Column n × X → Column n) (f : Column n × X → ℂ)
    (g : Column n → ℝ) (y : X) (j : ℕ) (w : Space n) :=
  p122_l33 (fun x => cylinderChart φ (x,y)) (fun x => sliceAmplitude φ f g (x,y)) j w

lemma cylinderFace (φ : Column n × X → Column n) (f : Column n × X → ℂ)
    (g : Column n → ℝ) (y : X) (j : ℕ) (w : Space n) (t : ℝ) :
    (∫ x, weightedCylinder φ f g y j w (x,t) horizontalFrame) =
      sliceIntegral φ f g (t • y) j w := by
  have axis (k : Fin n) :
      segmentMap n y (horizontalFrame k) = (EuclideanSpace.single k 1,0) := by
    change (EuclideanSpace.single k 1, (0 : ℝ) • y) = _
    rw [zero_smul]
  rw [sliceIntegral, p122_l33, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [weightedCylinder, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, complexVolume_apply,
    Function.comp_apply, ContinuousLinearMap.comp_apply, axis, along, sliceAmplitude, mul_assoc]

theorem p122_l03 {R : ℝ} (φ : Column n × X → Column n) (f : Column n × X → ℂ)
    {g : Column n → ℝ} (off : ∀ x, R ≤ ‖x‖ → g x = 0) (y : X) (j : ℕ) (w : Space n) :
    (∀ u, R ≤ ‖u.1‖ → weightedCylinder φ f g y j w u = 0) ∧
    (∫ x, weightedCylinder φ f g y j w (x,1) horizontalFrame) -
      (∫ x, weightedCylinder φ f g y j w (x,0) horizontalFrame) =
        sliceIntegral φ f g y j w - sliceIntegral φ f g 0 j w := by
  constructor
  · intro u hu
    ext v
    simp [weightedCylinder, off _ hu]
  · rw [cylinderFace, cylinderFace, one_smul, zero_smul]

abbrev CylinderBoundaryComparison := @p122_l03

theorem weightedStokes {R : ℝ} (positive : 0 < R) {φ : Column n × X → Column n}
    {f : Column n × X → ℂ} {g : Column n → ℝ} (off : ∀ x, R ≤ ‖x‖ → g x = 0)
    {y : X} {j : ℕ} {w : Space n}
    (sm : ∀ u ∈ closedBall 0 R ×ˢ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 (weightedCylinder φ f g y j w) u) :
    (∫ u in ball (0 : Column n) R ×ˢ Ioo (0 : ℝ) 1,
      extDeriv (weightedCylinder φ f g y j w) u (cylinderFrame n)) =
      sliceIntegral φ f g y j w - sliceIntegral φ f g 0 j w := by
  obtain ⟨wall, faces⟩ := p122_l03 φ f off y j w
  exact (p121_l45 positive sm wall).trans faces

-- At a point of the graph, translate by its real part. The sign of
-- both displacements disappears when squaring the complex coordinates.
lemma sliceIntegral_top (φ : Column n × X → Column n) (f : Column n × X → ℂ)
    (g : Column n → ℝ) (j : ℕ) (p : Column n × X) :
    sliceIntegral φ f g p.2 j (cylinderChart φ p) =
      p124_l10 φ (sliceAmplitude φ f g) j p := by
  have square (x : Column n) :
      (j : ℂ) * p118_l25 (cylinderChart φ p - cylinderChart φ (p + (x,0))) =
      p118_l25 (fun i => (((Real.sqrt j • x) i : ℝ) : ℂ) +
        I * (((Real.sqrt j • (φ (p + (x,0)) - φ p)) i : ℝ) : ℂ)) := by
    rw [p118_l25, p118_l25, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have sq : (Real.sqrt j : ℂ)^2 = (j : ℂ) := by
      rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg j), ofReal_natCast]
    simp only [cylinderChart, Pi.sub_apply, Prod.fst_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, ofReal_mul, ofReal_add, ofReal_sub]
    rw [← sq]
    ring
  unfold sliceIntegral p122_l33 p124_l10
  dsimp only
  rw [← integral_add_left_eq_self _ p.1, Complex.real_smul, ofReal_pow, div_eq_mul_inv,
    mul_assoc, mul_left_comm]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  have e : (p.1 + x, p.2) = p + (x,0) := by
    apply Prod.ext <;> simp
  rw [e, neg_mul, square]
  rfl

end CylinderFaces

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03

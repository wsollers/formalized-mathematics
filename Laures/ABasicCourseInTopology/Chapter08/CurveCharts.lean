import Laures.ABasicCourseInTopology.Chapter08.Complex
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Polynomial.CauchyBound

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Set Topology
open scoped ContDiff

variable {r : ℂ → ℂ → ℂ}

-- The inverse is analytic as a map into the ambient plane. The source
-- carries the subspace topology of the equation, not a transported one.
def CurveChart (a : Curve r) (u : ℂ × ℂ → ℂ) : Prop :=
  ∃ U : Set (Curve r), IsOpen U ∧ a ∈ U ∧ ∃ V : Set ℂ, IsOpen V ∧
    ∃ e : U ≃ₜ V, (∀ z : U, (e z).val = u z.val.val) ∧
      ∃ g : ℂ → ℂ × ℂ, AnalyticOnNhd ℂ g V ∧ ∀ t : V, (e.symm t).val.val = g t.val

private lemma regularChart (a : Curve r) (h : AnalyticAt ℂ (Function.uncurry r) a.val)
    (u : (ℂ × ℂ) →L[ℂ] ℂ) (v : ℂ × ℂ)
    (axis : ∀ z, u z = 0 → ∃ t : ℂ, z = t • v)
    (regular : fderiv ℂ (Function.uncurry r) a.val v ≠ 0) : CurveChart a u := by
  let D := fderiv ℂ (Function.uncurry r) a.val
  let F (z : ℂ × ℂ) := (u z,r z.1 z.2)
  let L := u.prod D
  have inj : Function.Injective L := by
    intro x y equal
    have zero : L (x - y) = 0 := by rw [map_sub,equal,sub_self]
    obtain ⟨t,ht⟩ := axis (x - y) (congrArg Prod.fst zero)
    have vanishes : D (x - y) = 0 := congrArg Prod.snd zero
    rw [ht,map_smul,smul_eq_mul] at vanishes
    have ht0 := (mul_eq_zero.mp vanishes).resolve_right regular
    exact sub_eq_zero.mp (by rw [ht,ht0,zero_smul])
  let A := (L.toLinearMap.linearEquivOfInjective inj rfl).toContinuousLinearEquiv
  have positive : (ω : ℕ∞ω) ≠ 0 := by simp
  have smooth : ContDiffAt ℂ ω (Function.uncurry r) a.val := h.contDiffAt
  have both : ContDiffAt ℂ ω F a.val := u.contDiff.contDiffAt.prodMk smooth
  have derivative : HasFDerivAt F (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) a.val :=
    u.hasFDerivAt.prodMk (smooth.differentiableAt positive).hasFDerivAt
  let e := both.toOpenPartialHomeomorph F derivative positive
  have center : a.val ∈ e.source := both.mem_toOpenPartialHomeomorph_source derivative positive
  let line (t : ℂ) := (t,(0 : ℂ))
  have onAxis (z : Curve r) : e z.val = line (u z.val) := Prod.ext rfl z.property
  let g := e.symm ∘ line
  have inverse : ContDiffAt ℂ ω e.symm (e a.val) := both.to_localInverse derivative positive
  rw [onAxis a] at inverse
  have lineSmooth : ContDiffAt ℂ ω line (u a.val) := contDiffAt_id.prodMk contDiffAt_const
  have graph : ContDiffAt ℂ ω g (u a.val) := inverse.comp _ lineSmooth
  have near : {t | ContDiffAt ℂ ω g t} ∈ 𝓝 (u a.val) := graph.eventually (by simp)
  have lineCont : Continuous line := continuous_id.prodMk continuous_const
  have hit : line (u a.val) ∈ e.target := by
    rw [← onAxis a]
    exact e.map_source center
  obtain ⟨V,inside,opened,base⟩ := mem_nhds_iff.mp
    (Filter.inter_mem ((e.open_target.preimage lineCont).mem_nhds hit) near)
  have good (t : V) : line t.val ∈ e.target := (inside t.property).1
  have analytic : AnalyticOnNhd ℂ g V := fun t ht =>
    (show ContDiffAt ℂ ω g t from (inside ht).2).analyticAt
  have right (t : V) : F (g t.val) = line t.val := e.right_inv (good t)
  let U := (Subtype.val : Curve r → ℂ × ℂ) ⁻¹' e.source ∩
    (fun z : Curve r => u z.val) ⁻¹' V
  have openU : IsOpen U := (e.open_source.preimage continuous_subtype_val).inter
    (opened.preimage (u.continuous.comp continuous_subtype_val))
  have projects (t : V) : u (g t.val) = t.val := congrArg Prod.fst (right t)
  let back (t : V) : U :=
    ⟨⟨g t.val,congrArg Prod.snd (right t)⟩,e.map_target (good t),
      show u (g t.val) ∈ V by rw [projects]; exact t.property⟩
  have cont : Continuous (fun t : V => g t.val) :=
    (e.continuousOn_invFun.comp_continuous (lineCont.comp continuous_subtype_val) good)
  let chart : U ≃ₜ V := {
    toFun z := ⟨u z.val.val,z.property.2⟩
    invFun := back
    left_inv z := Subtype.ext (Subtype.ext (by
      change e.symm (line (u z.val.val)) = z.val.val
      rw [← onAxis z.val,e.left_inv z.property.1]))
    right_inv t := Subtype.ext (projects t)
    continuous_toFun := (u.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := (cont.subtype_mk _).subtype_mk _ }
  exact ⟨U,openU,⟨center,base⟩,V,opened,chart,fun _ => rfl,g,analytic,fun _ => rfl⟩

theorem firstProjectionOfAnalytic (a : Curve r) (h : AnalyticAt ℂ (Function.uncurry r) a.val)
    (vertical : deriv (r a.val.1) a.val.2 ≠ 0) : CurveChart a Prod.fst := by
  apply regularChart a h (ContinuousLinearMap.fst ℂ ℂ ℂ) (0,1)
  · rintro ⟨x,y⟩ (zero : x = 0)
    exact ⟨y,by simp [zero]⟩
  · have along : HasDerivAt (fun y => (a.val.1,y)) (0,1) a.val.2 :=
      (hasDerivAt_const a.val.2 a.val.1).prodMk (hasDerivAt_id' _)
    have smooth : ContDiffAt ℂ 1 (Function.uncurry r) a.val := h.contDiffAt
    have eq := (smooth.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq
      a.val.2 along rfl).deriv
    exact fun zero => vertical (eq.trans zero)

def planePolynomial (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (x y : ℂ) : ℂ :=
  ∑ i ∈ s, c i * x ^ i.1 * y ^ i.2

theorem p168_l15 (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (a : Curve (planePolynomial s c))
    (vertical : deriv (planePolynomial s c a.val.1) a.val.2 ≠ 0) : CurveChart a Prod.fst := by
  have smooth : ContDiff ℂ ω (fun z : ℂ × ℂ => ∑ i ∈ s, c i * z.1 ^ i.1 * z.2 ^ i.2) :=
    ContDiff.sum (fun i _ => (contDiff_const.mul (contDiff_fst.pow i.1)).mul (contDiff_snd.pow i.2))
  exact firstProjectionOfAnalytic a smooth.contDiffAt.analyticAt vertical
abbrev FirstProjectionChart := p168_l15

-- The equation as a polynomial in the vertical coordinate whose coefficients
-- are polynomials in the horizontal one.
def verticalPolynomial (P : Polynomial (Polynomial ℂ)) (x : ℂ) : Polynomial ℂ :=
  P.map (Polynomial.evalRingHom x)
abbrev PolynomialCurve (P : Polynomial (Polynomial ℂ)) :=
  Curve (fun x y => (verticalPolynomial P x).eval y)

private lemma verticalEval (P : Polynomial (Polynomial ℂ)) (x y : ℂ) :
    (verticalPolynomial P x).eval y =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).eval x * y ^ i := by
  rw [verticalPolynomial,Polynomial.eval_map,Polynomial.eval₂_eq_sum_range]
  rfl

private lemma polynomialSmooth (q : Polynomial ℂ) : ContDiff ℂ ω (fun x => q.eval x) := by
  simp only [Polynomial.eval_eq_sum_range]
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)

private lemma verticalSmooth (P : Polynomial (Polynomial ℂ)) :
    ContDiff ℂ ω (Function.uncurry fun x y => (verticalPolynomial P x).eval y) := by
  have sum : ContDiff ℂ ω (fun z : ℂ × ℂ =>
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).eval z.1 * z.2 ^ i) :=
    ContDiff.sum fun i _ => ((polynomialSmooth (P.coeff i)).comp contDiff_fst).mul (contDiff_snd.pow i)
  have equal : (Function.uncurry fun x y => (verticalPolynomial P x).eval y) = fun z : ℂ × ℂ =>
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).eval z.1 * z.2 ^ i :=
    funext fun z => verticalEval P z.1 z.2
  exact equal ▸ sum

private lemma verticalDegree (P : Polynomial (Polynomial ℂ)) {x : ℂ}
    (top : P.leadingCoeff.eval x ≠ 0) : verticalPolynomial P x ≠ 0 ∧
      (verticalPolynomial P x).natDegree = P.natDegree :=
  ⟨fun zero => top (by
    simpa [verticalPolynomial] using congrArg (fun q => q.coeff P.natDegree) zero),
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ top⟩

private lemma properAwayFromEscape (P : Polynomial (Polynomial ℂ)) :
    IsProperMap ({x | P.leadingCoeff.eval x ≠ 0}.restrictPreimage
      (fun z : PolynomialCurve P => z.val.1)) := by
  have cont : Continuous (fun z : PolynomialCurve P => z.val.1) := continuous_subtype_val.fst
  refine isProperMap_iff_isCompact_preimage.mpr ⟨cont.restrictPreimage,fun K compact => ?_⟩
  let bound (x : {x | P.leadingCoeff.eval x ≠ 0}) : ℝ :=
    (∑ i ∈ Finset.range P.natDegree, ‖(P.coeff i).eval x.val‖) / ‖P.leadingCoeff.eval x.val‖ + 1
  have boundCont : Continuous bound :=
    ((continuous_finsetSum _ fun i _ =>
      ((P.coeff i).continuous.comp continuous_subtype_val).norm).div
      (P.leadingCoeff.continuous.comp continuous_subtype_val).norm
      fun x => norm_ne_zero_iff.mpr x.property).add continuous_const
  obtain ⟨M,hM⟩ := (compact.image boundCont).bddAbove
  have image : IsCompact ((Subtype.val '' K) ×ˢ Metric.closedBall (0 : ℂ) M ∩
      {z : ℂ × ℂ | (verticalPolynomial P z.1).eval z.2 = 0}) :=
    ((compact.image continuous_subtype_val).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_singleton.preimage (verticalSmooth P).continuous)
  have embedded : IsEmbedding (fun z : (fun z : PolynomialCurve P => z.val.1) ⁻¹'
      {x | P.leadingCoeff.eval x ≠ 0} => z.val.val) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  rw [embedded.isCompact_iff]
  convert! image using 1
  ext point
  constructor
  · rintro ⟨⟨⟨z,onCurve⟩,top⟩,inside,rfl⟩
    refine ⟨⟨⟨_,inside,rfl⟩,?_⟩,onCurve⟩
    have root := (show (verticalPolynomial P z.1).IsRoot z.2 from onCurve).norm_lt_cauchyBound
      (verticalDegree P top).1
    have small : ‖z.2‖ ≤ bound ⟨z.1,top⟩ := by
      refine (NNReal.coe_lt_coe.mpr root).le.trans ?_
      have coefficient (i : ℕ) :
          (verticalPolynomial P z.1).coeff i = (P.coeff i).eval z.1 := by
        simp [verticalPolynomial]
      have sup : (Finset.range P.natDegree).sup
          (fun i => ‖(verticalPolynomial P z.1).coeff i‖₊) ≤
          ∑ i ∈ Finset.range P.natDegree, ‖(P.coeff i).eval z.1‖₊ :=
        Finset.sup_le fun i hi => by
          rw [coefficient]
          exact Finset.single_le_sum (f := fun i => ‖(P.coeff i).eval z.1‖₊)
            (fun _ _ => zero_le) hi
      have lead : (verticalPolynomial P z.1).leadingCoeff = P.leadingCoeff.eval z.1 := by
        rw [Polynomial.leadingCoeff,(verticalDegree P top).2,coefficient]
        rfl
      have total : (verticalPolynomial P z.1).cauchyBound ≤
          (∑ i ∈ Finset.range P.natDegree, ‖(P.coeff i).eval z.1‖₊) /
            ‖P.leadingCoeff.eval z.1‖₊ + 1 := by
        rw [Polynomial.cauchyBound,(verticalDegree P top).2,lead]
        gcongr
      simpa [bound] using NNReal.coe_le_coe.mpr total
    exact mem_closedBall_zero_iff.mpr (small.trans (hM ⟨_,inside,rfl⟩))
  · rintro ⟨⟨⟨base,inside,equal⟩,_⟩,onCurve⟩
    have top : P.leadingCoeff.eval point.1 ≠ 0 := equal ▸ base.property
    have same : base = ⟨point.1,top⟩ := Subtype.ext equal
    exact ⟨⟨⟨point,onCurve⟩,top⟩,show (⟨point.1,top⟩ : {x | P.leadingCoeff.eval x ≠ 0}) ∈ K from
      same ▸ inside,rfl⟩

-- Two kinds of points are removed from the base: those where the degree in the
-- vertical coordinate drops, and those with a multiple root above them.
-- The values of `x` with a lower degree or a multiple root are removed because of Errata Laures-023.
theorem p168_l16_corrected (P : Polynomial (Polynomial ℂ)) :
    IsCoveringMapOn (fun z : PolynomialCurve P => z.val.1)
      {x | P.leadingCoeff.eval x ≠ 0 ∧ ∀ y, (verticalPolynomial P x).eval y = 0 →
        (verticalPolynomial P x).derivative.eval y ≠ 0} := by
  let p (z : PolynomialCurve P) : ℂ := z.val.1
  let L : Set ℂ := {x | P.leadingCoeff.eval x ≠ 0}
  have cont : Continuous p := continuous_subtype_val.fst
  have openL : IsOpen L := isOpen_ne.preimage P.leadingCoeff.continuous
  rintro x ⟨top,simple⟩
  have chart (z : PolynomialCurve P) (over : p z = x) :
      ∃ U ∈ 𝓝 z, IsOpenEmbedding (U.restrict p) := by
    have vertical : deriv (fun y => (verticalPolynomial P z.val.1).eval y) z.val.2 ≠ 0 := by
      rw [Polynomial.deriv]
      have above : z.val.1 = x := over
      have onCurve := z.property
      change (verticalPolynomial P z.val.1).eval z.val.2 = 0 at onCurve
      rw [above] at onCurve ⊢
      exact simple _ onCurve
    obtain ⟨U,openU,inside,V,openV,e,eq,-⟩ := firstProjectionOfAnalytic z
      (verticalSmooth P).contDiffAt.analyticAt vertical
    refine ⟨U,openU.mem_nhds inside,?_⟩
    have same : U.restrict p = Subtype.val ∘ e := funext fun w => (eq w).symm
    rw [same]
    exact openV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have localHomeo : IsLocalHomeomorphOn p (p ⁻¹' {x}) :=
    (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr chart
  have restricted : IsLocalHomeomorphOn (L.restrictPreimage p)
      (L.restrictPreimage p ⁻¹' {⟨x,top⟩}) := by
    refine IsLocalHomeomorphOn.of_comp_left (g := (Subtype.val : L → ℂ)) ?_
      (openL.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn.mono (subset_univ _))
      fun _ _ => cont.restrictPreimage.continuousAt
    exact localHomeo.comp
      ((openL.preimage cont).isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn.mono (subset_univ _))
      fun z hz => congrArg Subtype.val hz
  have finite : (L.restrictPreimage p ⁻¹' {⟨x,top⟩}).Finite := by
    refine Set.Finite.of_injOn (f := fun z => z.val.val.2)
      (t := {y | (verticalPolynomial P x).IsRoot y}) ?_ ?_
      (Polynomial.finite_setOf_isRoot (verticalDegree P top).1)
    · intro z hz
      have above : z.val.val.1 = x := congrArg Subtype.val hz
      have onCurve := z.val.property
      change (verticalPolynomial P z.val.val.1).eval z.val.val.2 = 0 at onCurve
      rwa [above] at onCurve
    · intro z hz w hw second
      exact Subtype.ext (Subtype.ext (Prod.ext
        ((congrArg Subtype.val hz).trans (congrArg Subtype.val hw).symm) second))
  have covered := (properAwayFromEscape P).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (s := {⟨x,top⟩}) (fun _ h => h ▸ finite) restricted ⟨x,top⟩ rfl
  exact ((covered.subtypeVal_comp _ openL).comp_subtypeVal _ openL (openL.preimage cont)
    top).to_isEvenlyCovered_preimage
abbrev RemoveCriticalAndEscapeValues := p168_l16_corrected

-- `regular` is a sufficient condition, not a necessary one, because of Errata Laures-022.
theorem p168_l14_corrected (a : Curve r) (h : AnalyticAt ℂ (Function.uncurry r) a.val)
    (regular : deriv (fun x => r x a.val.2) a.val.1 ≠ 0 ∨ deriv (r a.val.1) a.val.2 ≠ 0) :
    CurveChart a Prod.fst ∨ CurveChart a Prod.snd := by
  rcases regular with horizontal | vertical
  · right
    apply regularChart a h (ContinuousLinearMap.snd ℂ ℂ ℂ) (1,0)
    · rintro ⟨x,y⟩ (zero : y = 0)
      exact ⟨x,by simp [zero]⟩
    · have along : HasDerivAt (fun x => (x,a.val.2)) (1,0) a.val.1 :=
        (hasDerivAt_id' _).prodMk (hasDerivAt_const a.val.1 a.val.2)
      have smooth : ContDiffAt ℂ 1 (Function.uncurry r) a.val := h.contDiffAt
      have eq := (smooth.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq
        a.val.1 along rfl).deriv
      exact fun zero => horizontal (eq.trans zero)
  · exact Or.inl (firstProjectionOfAnalytic a h vertical)
abbrev RegularEquationGivesAnalyticChart := @p168_l14_corrected

-- Squaring the equation of a line does not change the underlying set.
theorem p168_l14_counterexample (a : Curve (fun _ y => y^2)) :
    CurveChart a Prod.fst ∧ deriv (fun _ : ℂ => a.val.2 ^ 2) a.val.1 = 0 ∧
      deriv (fun y : ℂ => y ^ 2) a.val.2 = 0 := by
  have zero (z : Curve (fun _ y => y^2)) : z.val.2 = 0 :=
    (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp (show z.val.2 ^ 2 = 0 from z.property)
  refine ⟨?_,deriv_const _ _,by rw [deriv_pow_field,zero a]; norm_num⟩
  let e : Curve (fun _ y => y^2) ≃ₜ ℂ := {
    toFun z := z.val.1
    invFun x := ⟨(x,0),by norm_num⟩
    left_inv z := Subtype.ext (Prod.ext rfl (zero z).symm)
    right_inv _ := rfl
    continuous_toFun := continuous_subtype_val.fst
    continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk
      (fun _ => by change (0 : ℂ) ^ 2 = 0; norm_num) }
  refine ⟨univ,isOpen_univ,mem_univ _,univ,isOpen_univ,
    ((Homeomorph.Set.univ _).trans e).trans (Homeomorph.Set.univ _).symm,
    fun _ => rfl,fun x => (x,0),fun x _ => ?_,fun _ => rfl⟩
  exact (show ContDiffAt ℂ ω (fun t : ℂ => (t,(0 : ℂ))) x from
    contDiffAt_id.prodMk contDiffAt_const).analyticAt
abbrev RepeatedEquationOfSmoothLine := p168_l14_counterexample

end Laures.ABasicCourseInTopology.Chapter08

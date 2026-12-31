import Laures.ABasicCourseInTopology.Chapter08.Complex
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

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

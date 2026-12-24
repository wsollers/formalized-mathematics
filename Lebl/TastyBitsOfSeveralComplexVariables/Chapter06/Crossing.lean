import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.PuiseuxTheorem
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Components
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Tangent
import Mathlib.Analysis.Complex.AbsMax

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 Chapter02 SheetSelection BranchProduct FiniteProjection
open scoped Topology ContDiff

namespace Crossing

/-- A plane germ on which every analytic arc through the origin
lies in the first coordinate axis is itself contained in that axis. -/
lemma axis {Z : Set (Space 2)} (a : EquationsAt 0 Z) (m : 0 ∈ Z)
    (arcs : ∀ γ, OnCurve Z γ → ∀ᶠ t in 𝓝 0, γ t 1 = 0) :
    ∀ᶠ z in 𝓝 0, z ∈ Z → z 1 = 0 := by
  have boundary : Z ∉ 𝓝 0 := by
    intro inside
    let γ := fun t : ℂ => (fun _ : Fin 2 => t)
    have d : Differentiable ℂ γ := by unfold γ; fun_prop
    have h := arcs γ ⟨rfl,(Eventually.of_forall d).and
      (d.continuous.continuousAt.eventually (eventually_mem_set.mpr inside))⟩
    obtain ⟨t,ne,eq⟩ := (eventually_mem_nhdsWithin.and
      (h.filter_mono (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))).exists
    exact ne eq
  obtain ⟨f,localEq,nonzero⟩ := AdaptedCylinder.equationAtBoundary a boundary
  obtain ⟨A,_,_,_,⟨L,affine⟩,k,_,ord⟩ := AdaptedCylinder.coordinates
    (localEq.mono fun _ h => h.1) (localEq.self_of_nhds.2 m) nonzero
  have e : (A : Plane → Space 2) = L := funext fun z => (affine z).trans (zero_add _)
  rw [e] at ord
  have lim : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have d : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (f ∘ L) z :=
    (lim.eventually localEq).mono fun z h => h.1.comp _ (L.differentiable z)
  obtain ⟨ι,fin,b,cover⟩ := verticalOrder d ord
  have each (i) : ∀ᶠ t in 𝓝 0, L ((b i).chart t) ∈ Z → L ((b i).chart t) 1 = 0 := by
    let γ := L ∘ (b i).chart
    have c : γ 0 = 0 := by
      have center : (b i).chart 0 = 0 :=
        Prod.ext (by simp [Branch.chart,zero_pow (b i).positive.ne']) (b i).zero
      simp [γ,center]
    have dg : ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ γ t :=
      (b i).differentiable.mono fun _ h => (L.differentiable _).comp _ h
    rcases dichotomy a c dg with yes|no
    · exact (arcs γ ⟨c,dg.and yes⟩).mono fun _ h _ => h
    filter_upwards [no] with t ht
    intro hz
    have eq : t = 0 := by_contra fun ne => ht ne hz
    subst t
    exact congrFun c 1
  have inv : Tendsto L.symm (𝓝 0) (𝓝 0) := by simpa using L.symm.continuous.tendsto 0
  filter_upwards [localEq,inv.eventually cover,
    inv.eventually (eventually_all.mpr fun i => (b i).small (each i))] with z h g small
  intro hz
  obtain ⟨i,t,ht⟩ := g.mp (by simpa using h.2 hz)
  have val := small i t ht
  rw [ht,L.apply_symm_apply] at val
  exact val hz

lemma liftAxis {Y : Set (Space 3)} (a : EquationsAt 0 Y) (mem : 0 ∈ Y)
    (isolated : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space 2),t) ∈ Y → t = 0)
    (arcs : ∀ γ, OnCurve Y γ → ∀ᶠ t in 𝓝 0, γ t 2 = 0) :
    ∀ᶠ z in 𝓝 0, z ∈ Y → z 2 = 0 := by
  obtain ⟨A⟩ := prepare mem a isolated
  have lower : ∀ᶠ x in 𝓝 0, x ∈ A.lower → x 1 = 0 := by
    apply axis A.baseAnalytic (A.origin mem)
    intro γ path
    obtain ⟨b,h⟩ := A.lift a path
    have along : ∀ᶠ t in 𝓝 (0:ℂ), γ (t^b.degree) 1 = 0 :=
      (arcs _ h).mono fun t ht => (congrFun (base_join (γ (t^b.degree)) (b.height t)) 1).symm.trans ht
    have an : AnalyticAt ℂ (fun t => γ t 1) 0 :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (path.2.mono fun _ i => differentiableAt_pi.mp i.1 _)
    rcases an.eventually_eq_zero_or_eventually_ne_zero with yes|no
    · exact yes
    have lim : Tendsto (fun t : ℂ => t ^ b.degree) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow b.positive.ne'] using! (continuous_id.pow b.degree).tendsto (0:ℂ)
    obtain ⟨t,ne,eq,imp⟩ := (eventually_mem_nhdsWithin.and
      ((along.and (lim.eventually (eventually_nhdsWithin_iff.mp no))).filter_mono
        (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))).exists
    exact (imp (pow_ne_zero _ ne) eq).elim
  have lim : Tendsto (@base 2) (𝓝 0) (𝓝 0) := by simpa using base.continuous.tendsto (0:Space 3)
  exact (A.projectNear.and (lim.eventually lower)).mono fun _ h hz => h.2 (h.1 hz)


def product (z : Space 3) : ℂ := z 0 * (z 0 - z 1)

def rho (z : Space 3) : ℝ := (z 2).re + ‖product z‖ ^ 2

def surface := {z | rho z = 0}

def pair := {z : Space 3 | z 2 = 0 ∧ product z = 0}

lemma smooth : ContDiff ℝ ∞ rho := by
  have d : ContDiff ℝ ∞ product := by unfold product; fun_prop
  exact (Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ (2 : Fin 3))).add (d.norm_sq ℂ)

lemma regular (p : Space 3) (m : p ∈ surface) : p054_l20 ∞ surface p rho := by
  refine ⟨m,univ,univ_mem,isOpen_univ,smooth.contDiffOn,fun q _ => ⟨?_,Iff.rfl⟩⟩
  intro zero
  let g : ℝ → Space 3 := fun t => q + t • ![0,0,1]
  have d : DifferentiableAt ℝ g 0 := by unfold g; fun_prop
  have der : HasFDerivAt rho (0 : Space 3 →L[ℝ] ℝ) (g 0) := by
    rw [show g 0 = q by unfold g; rw [zero_smul,add_zero],← zero]
    exact (smooth.differentiable (by simp) q).hasFDerivAt
  have eq : rho ∘ g = fun t => rho q + t := by
    funext t
    simp only [Function.comp_apply,rho,product,g,Pi.add_apply,Pi.smul_apply]
    change (q 2 + t • (1:ℂ)).re + ‖(q 0 + t • (0:ℂ)) * ((q 0 + t • (0:ℂ)) - (q 1 + t • (0:ℂ)))‖ ^ 2 = _
    simp [Complex.real_smul]
    ring
  have val := der.comp_hasDerivAt _ d.hasDerivAt
  rw [eq] at val
  exact zero_ne_one (α := ℝ) (val.unique ((hasDerivAt_id' 0).const_add _))

lemma flat (γ : ℂ → Space 3) (h : OnCurve surface γ) :
    ∀ᶠ t in 𝓝 0, γ t 2 = 0 := by
  let f := fun t => γ t 2
  have df : ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ f t :=
    h.2.mono fun _ b => differentiableAt_pi.mp b.1 _
  have zero : f 0 = 0 := by simp [f,h.1]
  have bound : IsLocalMax (norm ∘ (fun t => Complex.exp (f t))) 0 := by
    filter_upwards [h.2] with t ht
    change ‖Complex.exp (f t)‖ ≤ ‖Complex.exp (f 0)‖
    rw [Complex.norm_exp,Complex.norm_exp,Real.exp_le_exp,zero,Complex.zero_re]
    have eq : (f t).re + ‖product (γ t)‖ ^ 2 = 0 := ht.2
    nlinarith [sq_nonneg ‖product (γ t)‖]
  have same := Complex.eventually_eq_of_isLocalMax_norm (df.mono fun _ b => b.cexp) bound
  have lim : Tendsto (fun t => (f t).im) (𝓝 0) (𝓝 0) := by
    simpa [zero] using! (Complex.continuous_im.continuousAt.comp df.self_of_nhds.continuousAt).tendsto
  filter_upwards [same,lim.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with t ht m
  change f t = 0
  rw [← Complex.log_exp m.1 m.2.le,ht,zero,Complex.exp_zero,Complex.log_one]

lemma maximal {Y : Set (Space 3)} (a : EquationsAt 0 Y) (mem : 0 ∈ Y)
    (sub : ∀ᶠ z in 𝓝 0, z ∈ Y → z ∈ surface) :
    ∀ᶠ z in 𝓝 0, z ∈ Y → z ∈ pair := by
  have zero (z) (h : z ∈ surface) (w : z 2 = 0) : z ∈ pair := by
    change (z 2).re + ‖product z‖ ^ 2 = 0 at h
    simp [w] at h
    exact ⟨w,h⟩
  have iso : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space 2),t) ∈ Y → t = 0 := by
    have lim : Tendsto (fun t : ℂ => ((0:Space 2),t)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [lim.eventually (join_lim.eventually sub)] with t h
    intro hz
    have eq : t*(t-0) = 0 := (zero _ (h hz) rfl).2
    simpa using eq
  have along (γ) (h : OnCurve Y γ) : ∀ᶠ t in 𝓝 0, γ t 2 = 0 :=
    flat γ ⟨h.1,(h.2.and (h.limit.eventually sub)).mono fun _ b => ⟨b.1.1,b.2 b.1.2⟩⟩
  exact (sub.and (liftAxis a mem iso along)).mono fun z h hz => zero z (h.1 hz) (h.2 hz)

lemma analytic : Subvariety univ pair := by
  refine ⟨isOpen_univ,subset_univ _,fun p _ => ?_⟩
  have d : Differentiable ℂ product := by unfold product; fun_prop
  exact meet_equations (equation_germ (.of_forall (differentiable_apply 2)))
    (equation_germ (.of_forall d))

lemma singular : (0 : Space 3) ∈ Sing pair := by
  refine ⟨by simp [pair,product],fun r => ?_⟩
  let Y := {z : Space 3 | z 2 = 0 ∧ z 0 = 0}
  let Z := {z : Space 3 | z 2 = 0 ∧ z 0 - z 1 = 0}
  have a := analytic.2.2 0 (mem_univ _)
  have coord (i : Fin 3) : Differentiable ℂ (fun z : Space 3 => z i) := by fun_prop
  refine regular_irreducible a r ⟨a,Y,Z,?_,?_,?_,?_,?_⟩
  · exact meet_equations (equation_germ (.of_forall (coord 2)))
      (equation_germ (.of_forall (coord 0)))
  · exact meet_equations (equation_germ (.of_forall (coord 2)))
      (equation_germ (.of_forall ((coord 0).sub (coord 1))))
  · exact Eventually.of_forall fun z => propext (by
      change z ∈ pair ↔ z ∈ Y ∪ Z
      simp [pair,Y,Z,product,mul_eq_zero,and_or_left])
  · intro h
    have l : Tendsto (fun t : ℂ => t • (![0,1,0] : Space 3)) (𝓝 0) (𝓝 0) := by
      have c : Continuous (fun t : ℂ => t • (![0,1,0] : Space 3)) := by fun_prop
      simpa only [zero_smul] using c.tendsto 0
    obtain ⟨t,ne,b⟩ := (eventually_mem_nhdsWithin.and
      ((l.eventually h).filter_mono (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))).exists
    exact ne (by simpa [Y,Z] using b)
  · intro h
    have l : Tendsto (fun t : ℂ => t • (![1,1,0] : Space 3)) (𝓝 0) (𝓝 0) := by
      have c : Continuous (fun t : ℂ => t • (![1,1,0] : Space 3)) := by fun_prop
      simpa only [zero_smul] using c.tendsto 0
    obtain ⟨t,ne,b⟩ := (eventually_mem_nhdsWithin.and
      ((l.eventually h).filter_mono (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))).exists
    exact ne (by simpa [Y,Z] using b)

end Crossing

open Crossing in
/-- The zero set of Re w + |x(x-y)|² contains the crossing in w = 0.
Every analytic germ through the origin in this hypersurface lies in that crossing. -/
theorem exercise_6_8_3 :
    (∀ p ∈ surface, p054_l20 ∞ surface p rho) ∧
    Subvariety univ pair ∧ (0 : Space 3) ∈ Sing pair ∧ pair ⊆ surface ∧
    ∀ Y, EquationsAt (0 : Space 3) Y → 0 ∈ Y →
      (∀ᶠ z in 𝓝 0, z ∈ Y → z ∈ surface) → ∀ᶠ z in 𝓝 0, z ∈ Y → z ∈ pair := by
  refine ⟨regular,analytic,singular,?_,fun _ => Crossing.maximal⟩
  rintro z ⟨w,h⟩
  simp [surface,rho,w,h]
abbrev SingularMaximalComplexGerm := exercise_6_8_3


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

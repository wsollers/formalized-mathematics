import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Components
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Discs
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Residues
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.SphereMaps

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter Complex OnePoint Chapter01 Chapter02 Chapter03 Chapter04 Chapter05
open scoped Topology Real Classical
variable {p q : ℂ} {r : ℝ} {g : ℂ → ℂ} {U V : Set ℂ}

theorem p162_l06 : Function.Involutive Reciprocal ∧
    ∀ z, SphereHolomorphicAt Reciprocal z := by
  have e : (fun z => Inversion • z) = Reciprocal := funext p022_l18
  exact ⟨recipTwice,by rw [← e]; exact p131_l07 Inversion⟩
abbrev InversionOnTheSphere := p162_l06

def back (p : ℂ) (g : ℂ → ℂ) (z : ℂ) := p+(g z)⁻¹
def factor (p q : ℂ) (g : ℂ → ℂ) (z : ℂ) := 1 + (p-q)*g z

lemma factorZero (p q w : ℂ) : 1+(p-q)*w = 0 ↔ invertAt p (finPt q) = finPt w := by
  by_cases e : q = p
  · subst q; simp [invertAt_pole,finPt]
  rw [invertAt_fin e,show finPt (q-p)⁻¹ = finPt w ↔ (q-p)⁻¹ = w from
    OnePoint.coe_injective.eq_iff,← one_div,div_eq_iff (sub_ne_zero.mpr e)]
  constructor <;> intro h <;> linear_combination h

lemma backEq (p w : ℂ) (h : w ≠ 0) : invertAt p (finPt (p+w⁻¹)) = finPt w := by
  apply (factorZero ..).mp
  field_simp
  <;> ring

lemma pullBackD (p : ℂ) {z : ℂ} (d : DifferentiableAt ℂ g z) (n : g z ≠ 0) :
    HasDerivAt (back p g) (-deriv g z / g z^2) z := by
  unfold back; simpa [div_eq_mul_inv,mul_comm] using! (d.hasDerivAt.inv n).const_add p

theorem p162_l26 (p q : ℂ) {z : ℂ} (d : DifferentiableAt ℂ g z) (n : g z ≠ 0)
    (j : factor p q g z ≠ 0) :
    poleAt q (back p g z) * deriv (back p g) z = ld (factor p q g) z - ld g z := by
  have e := ((d.hasDerivAt.const_mul (p-q)).const_add 1).deriv
  change deriv (factor p q g) z = _ at e
  have k : back p g z-q = factor p q g z/g z := by unfold back factor; field_simp; ring
  rw [poleAt,k,(pullBackD p d n).deriv,ld,ld,e]
  field_simp
  <;> unfold factor
  <;> ring
abbrev PulledBackKernel := @p162_l26

def kernelDen (p q : ℂ) (g : ℂ → ℂ) (z : ℂ) := factor p q g z * g z
def kernel (p q : ℂ) (g : ℂ → ℂ) := (-deriv g) / kernelDen p q g

theorem p162_l67 (b : Biholomorphism g disc V) {x : ℂ} (hx : x ∈ disc) :
    (kernelDen p q g x = 0 ↔ invertAt p (finPt q) = finPt (g x) ∨ g x = 0) ∧
    (kernelDen p q g x = 0 → SimplePole (kernel p q g) x ∧
      Res (kernel p q g) x = if g x = 0 then -1 else 1) := by
  have a := analytic discOpen b.2.1 x hx
  have n := lemma_5_6_1 discOpen b.2.1 b.1.injOn x hx
  have h : AnalyticAt ℂ (kernelDen p q g) x :=
    (analyticAt_const.add (analyticAt_const.mul a)).mul a
  have d : deriv (kernelDen p q g) x =
      (p-q)*deriv g x*g x + factor p q g x*deriv g x :=
    (((a.differentiableAt.hasDerivAt.const_mul (p-q)).const_add 1).mul
      a.differentiableAt.hasDerivAt).deriv
  refine ⟨by rw [kernelDen,mul_eq_zero,factor,factorZero],fun z => ?_⟩
  have e : deriv (kernelDen p q g) x = if g x = 0 then deriv g x else -deriv g x := by
    rw [d]
    split
    · rename_i u; simp [factor,u]
    rename_i u
    have l := (mul_eq_zero.mp z).resolve_right u
    rw [l,zero_mul,add_zero]
    unfold factor at l
    linear_combination deriv g x * l
  have m : deriv (kernelDen p q g) x ≠ 0 := by rw [e]; split <;> simp [n]
  have j : SimpleZero (kernelDen p q g) x :=
    ⟨one_pos,h,by simpa using h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero z m⟩
  have w : (-deriv g) x ≠ 0 := neg_ne_zero.mpr n
  refine ⟨?_,?_⟩
  · let F := kernelDen p q g / (-deriv g)
    have A : AnalyticAt ℂ F x := h.div a.deriv.neg w
    have v : F x = 0 := by simp [F,z]
    have k : deriv F x ≠ 0 := by
      rw [show deriv F x = _ from
        (h.differentiableAt.hasDerivAt.div a.deriv.neg.differentiableAt.hasDerivAt w).deriv]
      simp [z,m,n]
    have l : SimpleZero F x :=
      ⟨one_pos,A,by simpa using A.analyticOrderAt_eq_one_of_zero_deriv_ne_zero v k⟩
    have E : F⁻¹ = kernel p q g := by
      funext y; simp [F,kernel,inv_div]
    exact E ▸ p126_l37 l
  rw [kernel,proposition_5_3_5 a.deriv.neg j,e]
  split <;> simp [n]
abbrev TwoSimpleKernelResidues := @p162_l67

private lemma meanCount (a : 0 < r) (s : closedBall 0 r ⊆ disc) (d : Holomorphic g disc)
    (n : ∀ z ∈ sphere (0:ℂ) r, g z ≠ 0)
    (simple : ∀ z ∈ disc, g z = 0 → deriv g z ≠ 0 ∧ ∀ y ∈ disc, g y = 0 → y = z) :
    τ⁻¹ * circleIntegral (ld g) 0 r = if 0 ∈ g '' ball 0 r then 1 else 0 := by
  obtain ⟨A,B,C⟩ := circleData a s
  have L := p137_l06 discOpen A B (withoutPoles discOpen d)
    (goodTrace discOpen d (by rw [roundTrace]; exact n))
  rw [roundAlong,C] at L
  rw [L]
  have b := ball_subset_closedBall.trans s
  have k : ∀ z ∈ ball 0 r, AnalyticAt ℂ g z := fun z h => analytic discOpen d z (b h)
  split
  · rename_i v
    obtain ⟨z,hz,e⟩ := v
    obtain ⟨m,t⟩ := simple z (b hz) e
    have w : SimpleZero g z := by
      simpa [e] using exercise_5_6_1_hint (k z hz) m
    rw [countOnly hz k w (fun y hy => t y (b hy))]
    simp
  · rename_i v
    rw [countNone k (fun z hz e => v ⟨z,hz,e⟩),Int.cast_zero]

theorem p162_l60 (a : 0 < r) (s : closedBall 0 r ⊆ disc) (b : Biholomorphism g disc V)
    (n : ∀ z ∈ sphere (0:ℂ) r, g z ≠ 0) :
    τ⁻¹ * circleIntegral (ld g) 0 r = if 0 ∈ g '' ball 0 r then 1 else 0 :=
  meanCount a s b.2.1 n fun z hz e => ⟨lemma_5_6_1 discOpen b.2.1 b.1.injOn _ hz,
    fun y hy w => b.1.injOn hy hz (w.trans e.symm)⟩
abbrev SimpleDenominatorCount := @p162_l60

theorem p163_l03 (a : 0 < r) (s : closedBall 0 r ⊆ disc) (b : Biholomorphism g disc V)
    (n : ∀ z ∈ sphere (0:ℂ) r, factor p q g z ≠ 0) :
    τ⁻¹ * circleIntegral (ld (factor p q g)) 0 r =
      if invertAt p (finPt q) ∈ finPt '' (g '' ball 0 r) then 1 else 0 := by
  have D : Holomorphic (factor p q g) disc :=
    fun _ h => ((b.2.1 _ h).const_mul _).const_add _
  have h : 0 ∈ factor p q g '' ball 0 r ↔ invertAt p (finPt q) ∈ finPt '' (g '' ball 0 r) := by
    constructor
    · rintro ⟨z,hz,e⟩
      exact ⟨_,mem_image_of_mem _ hz,((factorZero ..).mp e).symm⟩
    rintro ⟨_,⟨z,hz,rfl⟩,e⟩
    exact ⟨z,hz,(factorZero ..).mpr e.symm⟩
  rw [meanCount a s D n,h]
  intro z hz e
  have v : p-q ≠ 0 := fun j => by simp [factor,j] at e
  exact ⟨by
      unfold factor; rw [deriv_const_add,deriv_const_mul _ (b.2.1 z hz)]
      exact mul_ne_zero v (lemma_5_6_1 discOpen b.2.1 b.1.injOn z hz),
    fun y hy w => b.1.injOn hy hz (mul_left_cancel₀ v (add_left_cancel (w.trans e.symm)))⟩
abbrev SimpleNumeratorCount := @p163_l03

private lemma pullPath (a : 0 < r) (s : closedBall 0 r ⊆ disc) (b : Biholomorphism g disc V)
    (n : ∀ z ∈ sphere (0:ℂ) r, g z ≠ 0) (p : ℂ) :
    RegularPath (back p g ∘ circleMap 0 r) 0 (2*π) ∧
    ∀ q ∉ back p g '' sphere 0 r,
      Line (back p g ∘ circleMap 0 r) 0 (2*π) (poleAt q) =
        circleIntegral (ld (factor p q g)) 0 r - circleIntegral (ld g) 0 r := by
  let W := disc ∩ g ⁻¹' ({0}ᶜ : Set ℂ)
  have o : IsOpen W := (proposition_2_1_3 b.2.1).isOpen_inter_preimage
    discOpen isClosed_singleton.isOpen_compl
  have D : Holomorphic (back p g) W := fun z h => (pullBackD p (b.2.1 _ h.1) h.2).differentiableAt
  have M (z) (hz : z ∈ sphere (0:ℂ) r) : z ∈ W := ⟨s (sphere_subset_closedBall hz),n z hz⟩
  have C : ContinuousOn (deriv (back p g)) W :=
    fun _ h => (analytic o D _ h).deriv.continuousAt.continuousWithinAt
  have v : MapsTo (circleMap 0 r) (Icc 0 (2*π)) W :=
    fun _ _ => M _ (circleMap_mem_sphere _ a.le _)
  constructor
  · apply (proposition_3_1_7 (p056_l47 0 a).1.1.1 o isOpen_univ v D C
      (fun _ _ => trivial) (continuousOn_const (c := (0:ℂ)))).2.2.2
    intro t ht
    have h := v ht
    rw [(pullBackD p (b.2.1 _ h.1) h.2).deriv]
    exact div_ne_zero (neg_ne_zero.mpr (lemma_5_6_1 discOpen b.2.1 b.1.injOn _ h.1))
      (pow_ne_zero _ h.2)
  intro q miss
  let T := W ∩ back p g ⁻¹' ({q}ᶜ : Set ℂ)
  have t : IsOpen T := (proposition_2_1_3 D).isOpen_inter_preimage o isClosed_singleton.isOpen_compl
  have j (z) (hz : z ∈ sphere (0:ℂ) r) : factor p q g z ≠ 0 := by
    intro e
    apply miss
    exact ⟨z,hz,OnePoint.coe_injective ((invertAt p).injective
      ((backEq p _ (n z hz)).trans ((factorZero ..).mp e).symm))⟩
  have m : MapsTo (circleMap 0 r) (Icc 0 (2*π)) T :=
    fun x hx => ⟨v hx,fun e => miss ⟨_,circleMap_mem_sphere _ a.le _,e⟩⟩
  have k : ContinuousOn (poleAt q) ({q}ᶜ : Set ℂ) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun _ h => sub_ne_zero.mpr h
  have l := (proposition_3_1_7 (p056_l47 0 a).1.1.1 t isClosed_singleton.isOpen_compl
    m (fun x hx => D x hx.1) (C.mono inter_subset_left) (fun _ h => h.2) k).2.2.1
  let A := roundChain a (sphere_subset_closedBall.trans s)
  have E : trace A = sphere 0 r := roundTrace ..
  rw [← l,(p056_l47 0 a).2.2,← roundAlong a (sphere_subset_closedBall.trans s),
    ← roundAlong a (sphere_subset_closedBall.trans s),← roundAlong a (sphere_subset_closedBall.trans s)]
  have d : Holomorphic (factor p q g) disc :=
    fun _ h => ((b.2.1 _ h).const_mul _).const_add _
  rw [← alongDiff (A := A) (f := ld (factor p q g)) (g := ld g)]
  · apply alongCongr
    rw [E]
    exact fun z hz => p162_l26 p q (b.2.1 _ (M z hz).1) (n z hz) (j z hz)
  · rw [E]; exact fun z hz => (regularLD ⟨analytic discOpen d _ (M z hz).1,j z hz⟩).continuousAt.continuousWithinAt
  rw [E]; exact fun z hz => (regularLD ⟨analytic discOpen b.2.1 _ (M z hz).1,n z hz⟩).continuousAt.continuousWithinAt

def hit (B : Set ℂ) (x : RiemannSphere) : ℂ := if x ∈ finPt '' B then 1 else 0

theorem p162_l24 (a : 0 < r) (s : closedBall 0 r ⊆ disc) (b : Biholomorphism g disc V)
    (n : ∀ z ∈ sphere (0:ℂ) r, g z ≠ 0) (m : MapsTo (back p g) (sphere 0 r) U) :
    ∃ A : Chain U, Cycle A ∧ trace A = back p g '' sphere 0 r ∧
      ∀ q ∉ trace A, Winding A q = hit (g '' ball 0 r) (finPt 0) -
        hit (g '' ball 0 r) (invertAt p (finPt q)) := by
  obtain ⟨d,k⟩ := pullPath a s b n p
  let T : Track U := ⟨0,2*π,back p g ∘ circleMap 0 r,d,
    fun _ _ => m (circleMap_mem_sphere _ a.le _)⟩
  let A : Chain U := [(-1,T)]
  have l : T.closed := congrArg (back p g) (p056_l47 0 a).1.1.2
  have e : trace A = back p g '' sphere 0 r := by
    simp [A,trace,T,Track.trace,Set.image_comp,(p056_l47 0 a).2.1]
    rw [← Set.image_image,(p056_l47 0 a).2.1]
  refine ⟨A,⟨A,fun _ _ => rfl,by simpa [A] using l⟩,e,fun q h => ?_⟩
  rw [e] at h
  have j (z) (hz : z ∈ sphere (0:ℂ) r) (v : factor p q g z = 0) : False :=
    h ⟨z,hz,OnePoint.coe_injective ((invertAt p).injective
      ((backEq p _ (n z hz)).trans ((factorZero ..).mp v).symm))⟩
  have N : hit (g '' ball 0 r) (finPt 0) = τ⁻¹ * circleIntegral (ld g) 0 r := by
    rw [p162_l60 a s b n]; simp [hit,finPt]
  rw [N,show hit (g '' ball 0 r) (invertAt p (finPt q)) = _ from (p163_l03 a s b j).symm]
  simp [A,Winding,definition_4_1_1,Along,p058_l90,T,Track.run,k q h]
  <;> ring
abbrev ClockwisePullback := @p162_l24

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06

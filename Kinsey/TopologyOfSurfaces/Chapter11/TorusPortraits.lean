import Kinsey.TopologyOfSurfaces.Chapter11.Surfaces
import Kinsey.TopologyOfSurfaces.Chapter03.Wrapping
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter03 Complex
open scoped ComplexConjugate Real
noncomputable section

namespace TorusPortrait

def chart (p : Torus) (q : XY) : Torus :=
  (p.1 * Circle.exp q.1, p.2 * Circle.exp q.2)

theorem angles (p : Torus) : IsLocalHomeomorph (chart p) := by
  have both : IsLocalHomeomorph (fun q : XY => (Circle.exp q.1, Circle.exp q.2)) := by
    intro q
    obtain ⟨e,he,h⟩ := isLocalHomeomorph_circleExp q.1
    obtain ⟨f,hf,k⟩ := isLocalHomeomorph_circleExp q.2
    exact ⟨e.prod f,⟨he,hf⟩,funext fun r => Prod.ext (congrFun h r.1) (congrFun k r.2)⟩
  exact (Homeomorph.mulLeft p).isLocalHomeomorph.comp both

def Small (q : XY) := q.1^2 + q.2^2 < (π/3)^2

def Model (f : Torus → ℂ) (p : Torus) (v : XY → XY) :=
  ∀ q, Small q → f (chart p q) = ((v q).1 : ℂ) + (v q).2 * I

private lemma rotate {x : ℝ → ℝ} {r t : ℝ} (u : Circle) (h : HasDerivAt x r t) :
    HasDerivAt (fun s => (↑(u * Circle.exp (x s)) : ℂ))
      (I * (↑(u * Circle.exp (x t)) : ℂ) * r) t := by
  apply (((h.ofReal_comp.mul_const I).cexp).const_mul (u : ℂ)).congr_deriv
  simp only [Circle.coe_mul,Circle.coe_exp]
  ring

-- Angular velocity is measured in the moving tangent frame, not in the ambient axes.
theorem Model.carry {f : Torus → ℂ} {p : Torus} {v : XY → XY} (model : Model f p v)
    {γ : ℝ → XY} {t : ℝ} (inside : Small (γ t)) (h : HasDerivAt γ (v (γ t)) t) :
    HasDerivAt (fun s => ((↑(chart p (γ s)).1 : ℂ),(↑(chart p (γ s)).2 : ℂ)))
      (torusField f (chart p (γ t))) t := by
  have dx : HasDerivAt (fun s => (γ s).1) (v (γ t)).1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have dy : HasDerivAt (fun s => (γ s).2) (v (γ t)).2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  unfold torusField
  rw [model _ inside]
  simpa [chart] using (rotate p.1 dx).prodMk (rotate p.2 dy)

-- Freeze the field at -i on the far semicircle. In the transition band
-- its real component cannot vanish unless the cutoff has already vanished.
def weight (u : Circle) := min 1 (max 0 (2 * (u : ℂ).re))
def angle (u : Circle) := Real.arcsin (u : ℂ).im

def pair (p : Torus) : ℂ :=
  ↑(weight p.2 * angle p.2) + ↑(weight p.2 * (1 - angle p.1) - 1) * I

def triple (p : Torus) := -(pair p * conj (pair p.swap))

lemma continuousPair : Continuous pair := by
  unfold pair weight angle
  fun_prop

lemma zeros (p : Torus) : pair p = 0 ↔ p = (1,1) ∨ p = (-1,1) := by
  rcases p with ⟨u,w⟩
  constructor
  · intro h
    have hr : weight w * angle w = 0 := by simpa [pair] using congrArg Complex.re h
    have hi : weight w * (1 - angle u) - 1 = 0 := by
      simpa [pair] using congrArg Complex.im h
    have nonzero : weight w ≠ 0 := fun e => by rw [e] at hi; norm_num at hi
    have hw := Real.arcsin_eq_zero_iff.mp (mul_eq_zero.mp hr |>.resolve_left nonzero)
    rcases real_axis w hw with rfl | rfl
    · norm_num [weight] at hi
      have hu : (u : ℂ).im = 0 := Real.arcsin_eq_zero_iff.mp (show angle u = 0 by linarith)
      rcases real_axis u hu with rfl | rfl <;> simp
    · norm_num [weight] at nonzero
  · rintro (e|e) <;> rw [e] <;> norm_num [pair,weight,angle]

private lemma near {x : ℝ} (h : x^2 < (π/3)^2) :
    angle (Circle.exp x) = x ∧ angle (-Circle.exp x) = -x ∧
    weight (Circle.exp x) = 1 ∧ weight (-Circle.exp x) = 0 := by
  have small : |x| < π/3 := by nlinarith [sq_abs x,abs_nonneg x,Real.pi_pos]
  obtain ⟨lo,hi⟩ := abs_lt.mp small
  have inv := Real.arcsin_sin (x := x) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have bound := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x)
    (show π/3 ≤ π by linarith [Real.pi_pos]) small.le
  rw [Real.cos_abs,Real.cos_pi_div_three] at bound
  have pos : 1 ≤ 2 * Real.cos x := by linarith
  have neg : -(2 * Real.cos x) ≤ 0 := by linarith
  simp [angle,weight,Circle.coe_exp,Complex.exp_re,Complex.exp_im,Real.arcsin_neg,inv,
    max_eq_right (zero_le_one.trans pos),min_eq_left pos,max_eq_left neg]

lemma localPair (q : XY) (h : Small q) :
    pair (Circle.exp q.1,Circle.exp q.2) = (q.2 : ℂ) - q.1 * I ∧
    pair (-Circle.exp q.1,Circle.exp q.2) = (q.2 : ℂ) + q.1 * I ∧
    pair (Circle.exp q.1,-Circle.exp q.2) = -I := by
  unfold Small at h
  obtain ⟨x,x',_,_⟩ := near (show q.1^2 < (π/3)^2 by linarith [sq_nonneg q.2])
  obtain ⟨y,_,w,w'⟩ := near (show q.2^2 < (π/3)^2 by linarith [sq_nonneg q.1])
  refine ⟨?_,?_,?_⟩ <;> simp [pair,x,x',y,w,w'] <;> ring

def FieldWith (f : Torus → ℂ) (Z : Torus → Prop) :=
  Continuous (torusField f) ∧ ∀ p,
    (conj (p.1 : ℂ) * (torusField f p).1).re = 0 ∧
    (conj (p.2 : ℂ) * (torusField f p).2).re = 0 ∧ (torusField f p = 0 ↔ Z p)

lemma inFrame {f : Torus → ℂ} {Z : Torus → Prop} (hc : Continuous f)
    (hz : ∀ p, f p = 0 ↔ Z p) : FieldWith f Z := by
  obtain ⟨continuous,tangent⟩ := frame_field f hc
  exact ⟨continuous,fun p => ⟨(tangent p).1,(tangent p).2.1,(tangent p).2.2.trans (hz p)⟩⟩

def orbit (a b t : ℝ) : XY :=
  (a * Real.cos t + b * Real.sin t,b * Real.cos t - a * Real.sin t)

def Center (f : Torus → ℂ) (p : Torus) :=
  Model f p v4 ∧ ∀ a b, Small (a,b) → Through v4 a b (orbit a b) ∧
    ∀ t, Small (orbit a b t) ∧ orbit a b (t + 2 * π) = orbit a b t

def Saddle (f : Torus → ℂ) (p : Torus) :=
  (Model f p v2 ∧ ∀ a b, Through v2 a b (fun t => (a * Real.exp t,b * Real.exp (-t)))) ∨
  (Model f p v3 ∧ ∀ a b, Through v3 a b
    (fun t => (a * Real.cosh t + b * Real.sinh t,b * Real.cosh t + a * Real.sinh t)))

lemma center : Center pair (1,1) := by
  constructor
  · intro q h
    simpa [chart,v4,sub_eq_add_neg] using (localPair q h).1
  intro a b h
  refine ⟨exercise_11_2_4 a b,fun t => ⟨?_,by simp [orbit]⟩⟩
  change a^2 + b^2 < (π/3)^2 at h
  apply lt_of_eq_of_lt _ h
  dsimp [orbit]
  linear_combination (a^2 + b^2) * Real.cos_sq_add_sin_sq t

def dipole (q : XY) : XY :=
  let z := I * ((q.1 : ℂ) + q.2 * I)^2
  (z.re,z.im)

def line (z : ℂ) (t : ℝ) := z⁻¹ - t * I
def arcFlow (z : ℂ) (t : ℝ) := (line z t)⁻¹

-- Inversion sends the two families of circles tangent at zero to vertical
-- lines. The line through zero gives the two axial branches.
lemma velocity (z : ℂ) (t : ℝ) (h : line z t ≠ 0) :
    HasDerivAt (fun s => ((arcFlow z s).re,(arcFlow z s).im))
      (dipole ((arcFlow z t).re,(arcFlow z t).im)) t := by
  have dl : HasDerivAt (line z) (-I) t := by
    have derivative := ((hasDerivAt_id' t).ofReal_comp.mul_const I).const_sub z⁻¹
    simp at derivative
    exact derivative
  have dv : HasDerivAt (arcFlow z) (I * (arcFlow z t)^2) t := by
    apply (dl.inv h).congr_deriv
    simp [arcFlow,div_eq_mul_inv]
  unfold dipole
  simp only [Complex.re_add_im]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t dv).prodMk
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t dv)

lemma lobes (z w : ℂ) (hw : w ≠ 0) :
    (∃ t, arcFlow z t = w) ↔ w.re = z⁻¹.re * (w.re^2 + w.im^2) := by
  have eq : w⁻¹.re = z⁻¹.re ↔ w.re = z⁻¹.re * (w.re^2 + w.im^2) := by
    rw [Complex.inv_re,div_eq_iff (Complex.normSq_pos.mpr hw).ne',Complex.normSq_apply]
    simp only [pow_two]
  rw [← eq]
  constructor
  · rintro ⟨t,rfl⟩
    simp [arcFlow,line]
  intro he
  refine ⟨z⁻¹.im - w⁻¹.im,?_⟩
  have same : line z (z⁻¹.im - w⁻¹.im) = w⁻¹ := by
    apply Complex.ext
    · simpa [line] using he.symm
    · simp [line]
  rw [arcFlow,same,inv_inv]

def Dipole (f : Torus → ℂ) (p : Torus) :=
  Model f p dipole ∧ ∀ z : ℂ, z ≠ 0 → arcFlow z 0 = z ∧
    (∀ t, line z t ≠ 0 → HasDerivAt (fun s => ((arcFlow z s).re,(arcFlow z s).im))
      (dipole ((arcFlow z t).re,(arcFlow z t).im)) t) ∧
    ∀ w : ℂ, w ≠ 0 → ((∃ t, arcFlow z t = w) ↔ w.re = z⁻¹.re * (w.re^2 + w.im^2))

lemma models (q : XY) (h : Small q) :
    triple (chart (1,1) q) = I * ((q.1 : ℂ) + q.2 * I)^2 ∧
    triple (chart (-1,1) q) = (q.1 : ℂ) + ↑(-q.2) * I ∧
    triple (chart (1,-1) q) = (q.2 : ℂ) + q.1 * I := by
  have hs : Small q.swap := by unfold Small at *; simpa [add_comm] using h
  obtain ⟨a,b,c⟩ := localPair q h
  obtain ⟨d,e,g⟩ := localPair q.swap hs
  simp only [Prod.fst_swap,Prod.snd_swap] at d e g
  simp only [triple,chart,one_mul,neg_mul,Prod.swap_prod_mk,a,b,c,d,e,g]
  refine ⟨?_,?_,?_⟩ <;> apply Complex.ext <;>
    simp [pow_two,Complex.mul_re,Complex.mul_im] <;> ring

end TorusPortrait

open TorusPortrait in
theorem exercise_11_23_1 :
    ∃ f, FieldWith f (fun p => p = (1,1) ∨ p = (-1,1)) ∧ Center f (1,1) ∧ Saddle f (-1,1) := by
  refine ⟨TorusPortrait.pair,inFrame continuousPair zeros,center,Or.inr ⟨?_,exercise_11_2_3⟩⟩
  intro q h
  simpa [chart,v3] using (localPair q h).2.1
abbrev TorusCenterAndSaddle := exercise_11_23_1

open TorusPortrait in
theorem exercise_11_23_2 :
    ∃ f, FieldWith f (fun p => p = (1,1) ∨ p = (-1,1) ∨ p = (1,-1)) ∧
      Dipole f (1,1) ∧ Saddle f (-1,1) ∧ Saddle f (1,-1) := by
  have hc : Continuous TorusPortrait.triple :=
    (continuousPair.mul (continuous_conj.comp (continuousPair.comp continuous_swap))).neg
  refine ⟨TorusPortrait.triple,inFrame hc ?_,⟨?_,fun z _ => ⟨by simp [arcFlow,line],velocity z,lobes z⟩⟩,
    Or.inl ⟨fun q h => (models q h).2.1,exercise_11_2_2⟩,
    Or.inr ⟨fun q h => (models q h).2.2,exercise_11_2_3⟩⟩
  · intro p
    simp [TorusPortrait.triple,mul_eq_zero,zeros,Prod.ext_iff] <;> tauto
  · intro q h
    rw [(models q h).1]
    exact (Complex.re_add_im _).symm
abbrev TorusDipoleAndSaddles := exercise_11_23_2

end
end Kinsey.TopologyOfSurfaces.Chapter11

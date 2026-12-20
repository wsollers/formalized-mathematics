import Lebl.BasicAnalysis2.Chapter08.Charts

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Filter Function Metric
open scoped Topology Matrix ContDiff

def upper := {p : E 2 | 0 < p 1}
def denom (p : E 2) := p 0 ^ 2 + (p 1 + 1)^2
def backDenom (p : E 2) := (1-p 0)^2 + p 1 ^ 2
def cayley (p : E 2) := plane ((p 0 ^ 2 + p 1 ^ 2 - 1)/denom p) (-2*p 0/denom p)
def fromDisc (p : E 2) := plane (-2*p 1/backDenom p) ((1-p 0 ^ 2-p 1 ^ 2)/backDenom p)

theorem exercise_8_5_9 :
    BijOn cayley upper (ball 0 1) ∧ ContDiffOn ℝ 1 cayley upper ∧
    MapsTo fromDisc (ball 0 1) upper ∧ LeftInvOn fromDisc cayley upper ∧
    RightInvOn fromDisc cayley (ball 0 1) ∧ ContDiffOn ℝ 1 fromDisc (ball 0 1) := by
  have unit (z : E 2) : z ∈ ball 0 1 ↔ z 0^2 + z 1^2 < 1 := by
    rw [mem_ball,dist_zero_right,← normSquarePlane]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  have d (z) (hz : z ∈ upper) : 0 < denom z :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (add_pos hz one_pos))
  have b (z : E 2) (hz : z ∈ ball 0 1) : 0 < backDenom z := by
    have h := (unit z).mp hz
    unfold backDenom
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (by nlinarith [sq_nonneg (z 1)])) (sq_nonneg _)
  have m : MapsTo cayley upper (ball 0 1) := by
    intro z hz
    have h := d z hz
    have e : 1 - (cayley z 0 ^ 2 + cayley z 1 ^ 2) = 4*z 1/denom z := by
      change 1 - (((z 0^2+z 1^2-1)/denom z)^2 + (-2*z 0/denom z)^2) = _
      field_simp
      unfold denom; ring
    exact (unit _).mpr (sub_pos.mp (e.symm ▸ div_pos (mul_pos (by norm_num) hz) h))
  have n : MapsTo fromDisc (ball 0 1) upper := by
    intro z hz
    exact div_pos (show 0 < 1-z 0^2-z 1^2 by linarith [(unit z).mp hz]) (b z hz)
  have l : LeftInvOn fromDisc cayley upper := by
    intro z hz
    have h := d z hz
    have e : backDenom (cayley z) = 4/denom z := by
      simp [backDenom,cayley,plane]; field_simp; unfold denom; ring
    ext i; fin_cases i <;> simp [fromDisc,e,plane] <;>
      simp [cayley,plane] <;> field_simp <;> (try unfold denom) <;> ring
  have r : RightInvOn fromDisc cayley (ball 0 1) := by
    intro z hz
    have h := b z hz
    have e : denom (fromDisc z) = 4/backDenom z := by
      simp [denom,fromDisc,plane]; field_simp; unfold backDenom; ring
    ext i; fin_cases i <;> simp [cayley,e,plane] <;>
      simp [fromDisc,plane] <;> field_simp <;> (try unfold backDenom) <;> ring
  refine ⟨⟨m,l.injOn,fun z hz => ⟨_,n hz,r hz⟩⟩,?_,n,l,r,?_⟩
  · rw [contDiffOn_piLp]; intro i
    have k : ContDiff ℝ 1 denom := by unfold denom; fun_prop
    fin_cases i <;> simp [cayley,plane] <;>
      exact ContDiffOn.div (by fun_prop) k.contDiffOn (fun z hz => (d z hz).ne')
  · rw [contDiffOn_piLp]; intro i
    have k : ContDiff ℝ 1 backDenom := by unfold backDenom; fun_prop
    fin_cases i <;> simp [fromDisc,plane] <;>
      exact ContDiffOn.div (by fun_prop) k.contDiffOn (fun z hz => (b z hz).ne')
abbrev UpperHalfPlaneDisc := exercise_8_5_9 -- 59:18-30 Explicit inverse formulas and positive denominators give a smooth bijection in both directions.

variable {f : E 2 → ℝ} {p : E 2} {U : Set (E 2)}

private theorem transverse (hf : DifferentiableAt ℝ f p) (nz : Gradient f p ≠ 0) :
    ∃ (i : Fin 2) (A : E 2 ≃L[ℝ] E 2),
      HasFDerivAt (fun z => plane (z i) (f z)) A.toContinuousLinearMap p := by
  let g := Gradient f p
  have k (i : Fin 2) (a b : ℝ) (h : a*g 1-b*g 0 ≠ 0) (e : ∀ z : E 2, a*z 0+b*z 1 = z i) :
      ∃ A : E 2 ≃L[ℝ] E 2, HasFDerivAt (fun z => plane (z i) (f z)) A.toContinuousLinearMap p := by
    obtain ⟨A,hA⟩ := opRegular !![a,b;g 0,g 1] (by simpa [Matrix.det_fin_two] using h)
    refine ⟨A,?_⟩
    rw [hA,vectorDerivative]
    intro j; fin_cases j
    · convert! (coord i).hasFDerivAt (x := p) using 1
      ext v; simpa [coord,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail] using e v
    · convert! hf.hasFDerivAt using 1
      ext v; simp [coord,p025_l44,p040_l103 hf,p020_l18,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,g]
  by_cases h : g 1 = 0
  · have h0 : g 0 ≠ 0 := by
      intro e; apply nz; change g = 0; ext i; fin_cases i; exact e; exact h
    exact ⟨1,k 1 0 1 (by simpa using h0) (by simp)⟩
  exact ⟨0,k 0 1 0 (by simpa using h) (by simp)⟩

theorem exercise_8_5_11 (hu : IsOpen U) (hp : p ∈ U) (c : ContDiffOn ℝ 1 f U)
    (nz : Gradient f p ≠ 0) :
    ∃ (V W : Set (E 2)) (g F : E 2 → E 2), IsOpen V ∧ IsOpen W ∧ p ∈ V ∧ V ⊆ U ∧
      BijOn g W V ∧ ContDiffOn ℝ 1 g W ∧ ContDiffOn ℝ 1 F V ∧
      LeftInvOn g F V ∧ RightInvOn g F W ∧
      ∀ a : ℝ, {z ∈ W | f (g z) = a} = {z ∈ W | z 1 = a} := by
  obtain ⟨i,A,hA⟩ := transverse ((c.contDiffAt (hu.mem_nhds hp)).differentiableAt one_ne_zero) nz
  let F (z : E 2) := plane (z i) (f z)
  have d : ContDiffOn ℝ 1 F U := by
    rw [contDiffOn_piLp]
    intro j; fin_cases j
    · exact (coord i).contDiff.contDiffOn
    · exact c
  obtain ⟨V,W,g,ov,ow,hv,sub,e,m,l,r,cg,_⟩ := theorem_8_5_1 hu hp d A hA
  have s : SurjOn g W V := by
    intro x hx; exact ⟨F x,e ▸ mem_image_of_mem F hx,l hx⟩
  refine ⟨V,W,g,F,ov,ow,hv,sub,⟨m,r.injOn,s⟩,cg,d.mono sub,l,r,?_⟩
  intro a; ext z
  simp only [mem_setOf_eq,and_congr_right_iff]
  intro hz
  have v : f (g z) = z 1 := congrArg (fun x : E 2 => x 1) (r hz)
  rw [v]
abbrev StraightenLevelSets := @exercise_8_5_11 -- 59:35-43 Complete the nonzero gradient to a coordinate system whose second component is the prescribed function.

theorem exercise_8_5_10 (hu : IsOpen U) (hp : p ∈ U) (c : ContDiffOn ℝ 1 f U)
    (nz : Gradient f p ≠ 0) :
    ∃ (δ : ℝ) (γ : ℝ → E 2), 0 < δ ∧ γ 0 = p ∧ ContDiffOn ℝ 1 γ (Ioo (-δ) δ) ∧
      deriv γ 0 ≠ 0 ∧ ∀ t ∈ Ioo (-δ) δ, γ t ∈ U ∧ f (γ t) = f p := by
  obtain ⟨V,W,g,F,ov,ow,hv,s,b,cg,cf,_,r,h⟩ := exercise_8_5_11 hu hp c nz
  obtain ⟨q,hq,rfl⟩ := b.surjOn hv
  let l (t : ℝ) := q+t • axis 0
  have e : l 0 = q := by simp [l]
  have cl : ContDiff ℝ 1 l := by unfold l; fun_prop
  obtain ⟨δ,hδ,t⟩ := Metric.mem_nhds_iff.mp
    ((cl.continuous.tendsto 0) (ow.mem_nhds (show l 0 ∈ W by rwa [e])))
  have m : MapsTo l (Ioo (-δ) δ) W := fun x hx => t (by simpa [mem_ball,Real.dist_eq,abs_lt] using hx)
  have z : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have k := cg.comp cl.contDiffOn m
  refine ⟨δ,g ∘ l,hδ,by simp [e],k,?_,?_⟩
  · intro h0
    have d := (k.contDiffAt (isOpen_Ioo.mem_nhds z)).differentiableAt one_ne_zero
    have a := ((cf.contDiffAt (ov.mem_nhds (b.mapsTo (m z)))).differentiableAt one_ne_zero).hasFDerivAt
    have u := a.comp_hasDerivAt 0 d.hasDerivAt
    have eq : F ∘ (g ∘ l) =ᶠ[𝓝 0] l :=
      (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds z)).mono fun _ hx => r (m hx)
    have v : HasDerivAt l (axis 0) 0 := by
      simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const (axis (0:Fin 2))).const_add q
    have w := (u.congr_of_eventuallyEq eq.symm).unique v
    simp [h0,axis] at w
    have := congrArg (fun v : E 2 => v 0) w
    simp at this
  · have a (w : E 2) (hw : w ∈ W) : f (g w) = w 1 :=
      (show w ∈ {z ∈ W | f (g z) = w 1} by rw [h]; exact ⟨hw,rfl⟩).2
    intro x hx
    exact ⟨s (b.mapsTo (m hx)),by simp [a _ (m hx),a _ hq,l,axis]⟩
abbrev RegularLevelCurve := @exercise_8_5_10 -- 59:31-34 Transport a horizontal segment through the chart center; applying its inverse detects nonzero velocity.

end Lebl.BasicAnalysis2.Chapter08

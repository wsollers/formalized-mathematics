import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Schwarz

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Set Chapter02

private lemma normalizeUpper (a : ℂ) (h : a ∈ upper) :
    Biholomorphism (fun z => (z-a.re)/a.im) upper upper := by
  have p : 0 < a.im := h
  have n : (a.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr p.ne'
  let g := fun z : ℂ => a.im*z+a.re
  let f := fun z : ℂ => (z-a.re)/a.im
  have l : LeftInvOn g f upper := by intro z _; unfold f g; field_simp; ring
  have r : RightInvOn g f upper := by intro z _; unfold f g; field_simp; ring
  have m : MapsTo f upper upper := fun z hz => by
    simpa [upper,f,div_ofReal_im] using div_pos (show 0 < z.im from hz) p
  have u : MapsTo g upper upper := fun z hz => by
    simpa [upper,g] using mul_pos p (show 0 < z.im from hz)
  exact ⟨⟨m,l.injOn,r.surjOn u⟩,fun z _ => by fun_prop,g,⟨l,r⟩,fun z _ => by unfold g; fun_prop⟩

private lemma upperRotation {F : ℂ → ℂ} (h : F ∈ Automorphisms upper) (e : F I = I) :
    ∃ c s : ℝ, c^2+s^2 = 1 ∧ ∀ z ∈ upper,
      F z * (c-(s:ℂ)*z) = c*z+s := by
  obtain ⟨b,d,g,i,k⟩ := p035_l15
  have B : Biholomorphism g disc upper := ⟨⟨i.1.mapsTo b.surjOn,i.2.injOn,
    i.1.surjOn b.mapsTo⟩,k,cay,i.symm,d⟩
  have H := composeBio (composeBio B h) p035_l15
  have j : I ∈ upper := by simp [upper]
  have p : cay I = 0 := by simp [cay]
  have q : g 0 = I := p ▸ i.1 j
  have t : (cay ∘ F ∘ g) 0 = 0 := by simp [q,e,p]
  obtain ⟨θ,u⟩ := (lemma_3_5_1 H.2.1 H.1.mapsTo t).2.2
    (Or.inr (autoNorm H t).2)
  let c := Real.cos (θ/2)
  let s := Real.sin (θ/2)
  have v : c^2+s^2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  have l : (c:ℂ) - s*I ≠ 0 := by
    intro n
    have r := congrArg re n
    have w := congrArg im n
    simp at r w
    simp [r,w] at v
  have E : exp (θ*I) = (c+s*I)/(c-s*I) := by
    rw [eq_div_iff l]
    have plus : (c:ℂ)+s*I = exp (((θ/2:ℝ):ℂ)*I) := by
      rw [exp_mul_I,ofReal_sin,ofReal_cos]
    have minus : (c:ℂ)-s*I = exp (-(((θ/2:ℝ):ℂ)*I)) := by
      rw [← neg_mul,exp_mul_I,cos_neg,sin_neg,ofReal_sin,ofReal_cos,neg_mul,sub_eq_add_neg]
    rw [plus,minus,← exp_add]
    congr 1; push_cast; ring
  have n (z : ℂ) (hz : z ∈ upper) : z+I ≠ 0 := by
    intro h
    have y := congrArg im h
    simp at y
    linarith [show 0 < z.im from hz]
  refine ⟨c,s,v,fun z hz => ?_⟩
  have A := u _ (b.mapsTo hz)
  simp only [Function.comp_apply,i.1 hz,E] at A
  unfold cay at A
  rw [div_mul_div_comm, div_eq_div_iff (n _ (h.1.mapsTo hz)) (mul_ne_zero l (n z hz))] at A
  apply mul_left_cancel₀ (show (2:ℂ)*I ≠ 0 by exact mul_ne_zero (by norm_num) I_ne_zero)
  linear_combination A - (2 * I * s) * I_sq

theorem exercise_3_5_7 {f : ℂ → ℂ} (h : f ∈ Automorphisms upper) :
    ∃ a b c d : ℝ, 0 < a*d-b*c ∧ ∀ z ∈ upper,
      (c:ℂ)*z+d ≠ 0 ∧ f z = (a*z+b)/(c*z+d) := by
  let w := f I
  have hw : w ∈ upper := h.1.mapsTo (by simp [upper])
  have p : 0 < w.im := hw
  have n : (w.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr p.ne'
  have E : ((fun z : ℂ => (z-w.re)/w.im) ∘ f) I = I := by
    change (w-w.re)/w.im = I
    rw [div_eq_iff n,mul_comm]; exact sub_eq_iff_eq_add'.mpr (re_add_im w).symm
  obtain ⟨c,s,v,l⟩ := upperRotation (composeBio h (normalizeUpper w hw)) E
  refine ⟨w.im*c-w.re*s,w.im*s+w.re*c,-s,c,?_,fun z hz => ?_⟩
  · convert p using 1
    linear_combination w.im * v
  have N : (-s:ℂ)*z+c ≠ 0 := by
    intro h
    have j : -(s*z.im) = 0 := by simpa using congrArg im h
    have se := (mul_eq_zero.mp (neg_eq_zero.mp j)).resolve_right
      (show 0 < z.im from hz).ne'
    have ce : c = 0 := by simpa [se] using h
    simp [ce,se] at v
  push_cast
  refine ⟨N,(eq_div_iff N).mpr ?_⟩
  have L := l z hz
  simp only [Function.comp_apply] at L
  field_simp [n] at L
  linear_combination L
abbrev UpperHalfPlaneAutomorphisms := @exercise_3_5_7

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03

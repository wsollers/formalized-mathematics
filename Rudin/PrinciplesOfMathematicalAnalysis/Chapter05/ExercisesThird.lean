import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.LandauSharp

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

theorem helper_third_remainder (hb : b ≠ 0)
    (h : ContinuousOn f (uIcc 0 b)) (k : ContinuousOn F (uIcc 0 b))
    (l : ContinuousOn g (uIcc 0 b))
    (D : ∀ t ∈ uIoo 0 b, HasDerivAt f (F t) t ∧ HasDerivAt F (g t) t ∧ HasDerivAt g (G t) t)
    (e : f 0 = 0) (d : F 0 = 0) :
    ∃ t ∈ uIoo 0 b, 6*f b = 3*b^2*g 0 + b^3*G t := by
  let C := (6*f b - 3*b^2*g 0)/b^3
  let P := fun t => f t + (b-t)*F t + (b-t)^2/2*g t + (b-t)^3/6*C
  have hc : ContinuousOn P (uIcc 0 b) := by unfold P; fun_prop
  have he : P 0 = P b := by
    simp [P,e,d,C]
    field_simp
    ring
  have he' : P (min 0 b) = P (max 0 b) := by
    rcases le_total 0 b with H|H
    · simpa [H] using he
    simpa [H] using he.symm
  have H : min 0 b < max 0 b := min_lt_max.mpr hb.symm
  have L (t : ℝ) (ht : t ∈ uIoo 0 b) :
      HasDerivAt P ((b-t)^2/2*(G t-C)) t := by
    obtain ⟨u,v,w⟩ := D t ht
    have A := (hasDerivAt_id' t).const_sub b
    convert! (((u.add (A.mul v)).add (((A.pow 2).div_const 2).mul w)).add
      (((A.pow 3).div_const 6).mul_const C)) using 1
    simp only [Pi.pow_apply]
    ring
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_zero (f' := fun t => (b-t)^2/2*(G t-C)) H hc he' L
  have hbt : b ≠ t := by
    rintro rfl
    exact (right_notMem_uIoo ht)
  have ee := (sub_eq_zero.mp ((mul_eq_zero.mp ht').resolve_left (by
    exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hbt)) two_ne_zero)))
  refine ⟨t,ht,?_⟩
  rw [ee]
  unfold C
  field_simp
  ring
noncomputable abbrev ThirdOrderRemainderAtZero := @helper_third_remainder

theorem exercise_5_17 (h : ContinuousOn f (Icc (-1) 1)) (k : ContinuousOn F (Icc (-1) 1))
    (l : ContinuousOn g (Icc (-1) 1))
    (D : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (F t) t ∧ HasDerivAt F (g t) t ∧ HasDerivAt g (G t) t)
    (e : f 0 = 0) (d : F 0 = 0) (hm : f (-1) = 0) (hp : f 1 = 1) :
    (∃ s ∈ Ioo (0:ℝ) 1, ∃ t ∈ Ioo (-1:ℝ) 0, G s + G t = 6) ∧
    ∃ t ∈ Ioo (-1:ℝ) 1, 3 ≤ G t := by
  have A : Icc (0:ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have B : Icc (-1:ℝ) 0 ⊆ Icc (-1) 1 := Icc_subset_Icc le_rfl zero_le_one
  have P := helper_third_remainder (f := f) (F := F) (g := g) (G := G) one_ne_zero
  have Q := helper_third_remainder (f := f) (F := F) (g := g) (G := G) (by norm_num : (-1:ℝ) ≠ 0)
  rw [uIcc_of_le zero_le_one,uIoo_of_lt zero_lt_one] at P
  rw [uIcc_of_ge (by norm_num),uIoo_of_gt (by norm_num)] at Q
  obtain ⟨s,hs,H⟩ := P (h.mono A) (k.mono A) (l.mono A)
    (fun t ht => D t ⟨by linarith [ht.1],ht.2⟩) e d
  obtain ⟨t,ht,K⟩ := Q (h.mono B) (k.mono B) (l.mono B)
    (fun t ht => D t ⟨ht.1,by linarith [ht.2]⟩) e d
  rw [hp] at H
  rw [hm] at K
  refine ⟨⟨s,hs,t,ht,by linarith⟩,?_⟩
  by_cases hs' : 3 ≤ G s
  · exact ⟨s,⟨by linarith [hs.1],hs.2⟩,hs'⟩
  exact ⟨t,⟨ht.1,by linarith [ht.2]⟩,by linarith⟩
noncomputable abbrev ThirdDerivativeLowerBound := @exercise_5_17

theorem exercise_5_17_sharp :
    let u := fun t : ℝ => (t^3+t^2)/2
    u (-1) = 0 ∧ u 0 = 0 ∧ u 1 = 1 ∧ deriv u 0 = 0 ∧ ∀ t, deriv (deriv (deriv u)) t = 3 := by
  intro u
  have D : deriv u = fun t => (3*t^2+2*t)/2 := by
    funext t
    simpa [u] using (((hasDerivAt_pow 3 t).add (hasDerivAt_pow 2 t)).div_const 2).deriv
  have E : deriv (fun t : ℝ => (3*t^2+2*t)/2) = fun t => 3*t+1 := by
    funext t
    convert! (((hasDerivAt_pow 2 t).const_mul 3).add ((hasDerivAt_id' t).const_mul 2) |>.div_const 2).deriv using 1
    norm_num; ring
  rw [D,E]
  norm_num [u]

noncomputable abbrev SharpCubicForThirdDerivative := @exercise_5_17_sharp

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05

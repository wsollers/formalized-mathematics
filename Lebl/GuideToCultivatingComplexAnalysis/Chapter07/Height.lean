import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Flux

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Complex Chapter03 Chapter05 InnerProductSpace
open Real (circleAverage)
open scoped Topology ComplexConjugate
variable {u : ℂ → ℝ} {x y w : ℂ} {t : ℝ}

private def num (z : ℂ) (t : ℝ) := (1 - ‖(t:ℂ)*z‖^2)*z.im
private def den (z : ℂ) (t : ℝ) (w : ℂ) :=
  ‖w-(t:ℂ)*z‖^2 * ‖conj w-(t:ℂ)*z‖^2

private lemma denPositive (m : (t:ℂ)*x ∈ ball (0:ℂ) 1) (h : w ∈ sphere (0:ℂ) 1) :
    0 < den x t w := by
  have a (z : ℂ) (hz : z ∈ sphere (0:ℂ) 1) : 0 < ‖z-(t:ℂ)*x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun e => (mem_ball.mp m).ne (e ▸ mem_sphere.mp hz))
  exact mul_pos (sq_pos_of_pos (a _ h)) (sq_pos_of_pos (a _ (by simpa [mem_sphere] using h)))

private lemma reflectedKernel (m : (t:ℂ)*x ∈ ball (0:ℂ) 1) (h : w ∈ sphere (0:ℂ) 1) :
    poissonKernel 0 ((t:ℂ)*x) w - poissonKernel 0 ((t:ℂ)*x) (conj w) =
      4*t*w.im*(num x t/den x t w) := by
  have a : ‖w‖ = 1 := by simpa [mem_sphere] using h
  have j := (denPositive m h).ne'
  unfold den at j
  obtain ⟨b,c⟩ := mul_ne_zero_iff.mp j
  have e : ‖conj w-(t:ℂ)*x‖^2 - ‖w-(t:ℂ)*x‖^2 = 4*t*w.im*x.im := by
    simp [← normSq_eq_norm_sq,normSq_apply,mul_re,mul_im]; ring
  simp only [poissonKernel_def,sub_zero,norm_conj,a,one_pow,num,den]
  rw [div_sub_div _ _ b c]
  rw [mul_comm (‖w-(t:ℂ)*x‖ ^ 2) (1 - ‖(t:ℂ)*x‖^2),← mul_sub,e]
  ring

set_option maxHeartbeats 2000000 in
private lemma heightCompare (h : Harmonic u univ) (odd : ∀ w, u (conj w) = -u w)
    (sign : ∀ w : ℂ, 0 ≤ w.im*u w) (x y : ℂ) (C : ℝ) (b : x.im < C*y.im) :
    u x ≤ C*u y := by
  let W := {v : ℝ × ℂ | num x v.1 * den y v.1 v.2 < C*num y v.1 * den x v.1 v.2}
  have o : IsOpen W := isOpen_lt (by unfold num den; fun_prop) (by unfold num den; fun_prop)
  have l : ({0} : Set ℝ) ×ˢ sphere (0:ℂ) 1 ⊆ W := by
    rintro ⟨t,w⟩ ⟨ht,hw⟩
    change t = 0 at ht
    have j : ‖w‖ = 1 := by simpa [mem_sphere] using hw
    simpa [W,num,den,ht,j] using b
  obtain ⟨T,V,O,_,p,q,r⟩ := generalized_tube_lemma isCompact_singleton (isCompact_sphere ..) o l
  have small (z : ℂ) : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), (t:ℂ)*z ∈ ball (0:ℂ) 1 := by
    have c : Continuous (fun t : ℝ => (t:ℂ)*z) := by fun_prop
    exact ((c.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (isOpen_ball.eventually_mem (by simp [mem_ball])))
  obtain ⟨t,a,k,m,n⟩ := (eventually_mem_nhdsWithin.and
    (((O.eventually_mem (p rfl)).filter_mono nhdsWithin_le_nhds).and
      ((small x).and (small y)))).exists
  have A : 0 < t := a
  let v := fun w : ℂ => u (w/t)
  have H : Harmonic v (ball 0 1) := fun w _ =>
    pullAt (h _ trivial) (show AnalyticAt ℂ (fun z => z/(t:ℂ)) w from
      analyticAt_id.div analyticAt_const (ofReal_ne_zero.mpr A.ne'))
  have K : Continuous v := by
    have d : Continuous u := continuousOn_univ.mp h.contDiffOn.continuousOn
    unfold v; fun_prop
  let F := fun z => poissonKernel 0 ((t:ℂ)*z) • v
  let G := fun z => F z + F z ∘ conj
  have mean (z) (hz : (t:ℂ)*z ∈ ball (0:ℂ) 1) :
      CircleIntegrable (G z) 0 1 ∧ circleAverage (G z) 0 1 = u z + u z := by
    have c : ContinuousOn (F z) (sphere 0 1) := (kernelCont hz).smul K.continuousOn
    have d := c.comp continuous_conj.continuousOn
      (show MapsTo conj (sphere (0:ℂ) 1) (sphere 0 1) from
        fun _ hw => by simpa [mem_sphere] using hw)
    have i := c.circleIntegrable zero_le_one
    have j := d.circleIntegrable zero_le_one
    have e : circleAverage (F z ∘ conj) 0 1 = circleAverage (F z) 0 1 := by
      rw [← Real.circleAverage_zero_one_congr_inv (f := F z)]
      apply Real.circleAverage_congr_sphere
      intro w hw
      rw [abs_one] at hw
      rw [Function.comp_apply,unitInverse hw]
    have Y : circleAverage (F z) 0 1 = u z := by
      refine ((HarmonicContOnCl.mk_ball H K.continuousOn).circleAverage_poissonKernel_smul hz).trans ?_
      simp [v,mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr A.ne')]
    exact ⟨i.add j,by rw [show G z = F z + F z ∘ conj from rfl,Real.circleAverage_add i j,e,Y]⟩
  have R : circleAverage (G x) 0 1 ≤ circleAverage (C • G y) 0 1 := by
    apply Real.circleAverage_mono (mean x m).1 (mean y n).1.const_smul
    intro w hw
    rw [abs_one] at hw
    have f : num x t / den x t w ≤ C*(num y t / den y t w) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (denPositive m hw) (denPositive n hw)]
      have j := r (show (t,w) ∈ T ×ˢ V from ⟨k,q hw⟩)
      simp only [W,mem_setOf_eq] at j
      exact j.le
    have P : 0 ≤ 4*t*w.im*v w := by
      have J := sign (w/t)
      rw [div_ofReal_im,div_mul_eq_mul_div] at J
      have B : 0 ≤ w.im*v w := by simpa [v] using (le_div_iff₀ A).mp J
      rw [mul_assoc (4*t)]; exact mul_nonneg (by positivity) B
    have E (z) (hz : (t:ℂ)*z ∈ ball (0:ℂ) 1) :
        G z w = 4*t*w.im*v w*(num z t / den z t w) := by
      have e : v (conj w) = -v w := by simpa [v] using odd (w/t)
      simp only [G,F,Pi.add_apply,Function.comp_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,e,
        mul_neg,← sub_eq_add_neg,← sub_mul,reflectedKernel hz hw]
      ring
    rw [Pi.smul_apply,smul_eq_mul,E x m,E y n,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left f P
  rw [Real.circleAverage_smul,smul_eq_mul,(mean x m).2,(mean y n).2] at R
  linarith

theorem exercise_7_3_9 (k : ContinuousOn u {z | 0 ≤ z.im})
    (h : Harmonic u {z | 0 < z.im}) (b : ∀ z : ℂ, z.im = 0 → u z = 0)
    (pos : ∀ z : ℂ, 0 < z.im → 0 < u z) :
    ∃ c : ℝ, 0 < c ∧ (∀ z : ℂ, 0 ≤ z.im → u z = c*z.im) ∧
      Pole (InfinityGerm (fun z => (c:ℂ)*z)) 0 := by
  have H := (theorem_7_3_3 isOpen_univ (mapsTo_univ _ _)
    (k.mono inter_subset_right) (h.mono inter_subset_right) (fun z _ => b z)).1
  let v := OddMirror u
  have odd (w) : v (conj w) = -v w := by
    rcases lt_trichotomy w.im 0 with a|a|a
    · simp [v,OddMirror,p186_l18,a.not_ge,a.le]
    · simp [v,OddMirror,p186_l18,a,conj_eq_iff_im.mpr a,b w a]
    simp [v,OddMirror,p186_l18,a,a.le]
  have sign (w : ℂ) : 0 ≤ w.im*v w := by
    rcases lt_trichotomy w.im 0 with a|a|a
    · exact mul_nonneg_of_nonpos_of_nonpos a.le (by
        simpa [v,OddMirror,p186_l18,a.not_ge] using (pos (conj w) (by simpa)).le)
    · simp [a]
    exact mul_nonneg a.le (by simpa [v,OddMirror,p186_l18,a.le] using (pos w a).le)
  have j := pos I (by simp)
  have d : Differentiable ℂ (fun z => (u I : ℂ)*z) := by fun_prop
  refine ⟨u I,j,?_,(exercise_5_2_18 d).1.mpr ⟨Polynomial.C (u I : ℂ)*Polynomial.X,
    by rw [Polynomial.natDegree_C_mul_X _ (ofReal_ne_zero.mpr j.ne')]; norm_num,by simp⟩⟩
  intro z hz
  rcases hz.eq_or_lt with e|e
  · simp [← e,b z e.symm]
  have t (x y : ℂ) (a : 0 < y.im) :
      v x ≤ x.im/y.im*v y := by
    have l : Tendsto (fun s : ℝ => s*v y) (𝓝[>] (x.im/y.im)) (𝓝 (x.im/y.im*v y)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
    apply ge_of_tendsto l
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact heightCompare H odd sign x y s ((div_lt_iff₀ a).mp hs)
  have r := t z I (by simp)
  have l := t I z e
  simp [v,OddMirror,p186_l18,hz,one_div] at l r
  exact le_antisymm (by simpa [mul_comm] using r)
    (by simpa [mul_comm] using (le_inv_mul_iff₀ e).mp l)
abbrev MartinHeightRigidity := @exercise_7_3_9

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07

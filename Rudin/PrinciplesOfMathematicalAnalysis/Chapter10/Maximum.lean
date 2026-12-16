import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.GreenFields
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
open scoped Matrix
local notation "R" n:max => Fin n → ℝ
local notation "v" i:max => (Pi.single i (1:ℝ))
variable {E : Set (R 3)} {g h : (R 3) → ℝ} {x : R 3}

local notation "G" => helper_nabla
local notation "D" => helper_div
local notation "W" => helper_weighted
local notation "A" => helper_skew_field

theorem helper_max_laplacian (o : IsOpen E) (a : ContDiffOn ℝ 2 h E) (m : x ∈ E)
    (l : IsLocalMax h x) : D (G h) x ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  by_contra! r
  let p := fun t : ℝ => x + t • (v i)
  have p0 : p 0 = x := by simp [p]
  have e (t) : HasDerivAt p (v i) t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (v i : R 3)).const_add x
  let f := h ∘ p
  let j := fun t => G h (p t) i
  have b (t) (ht : p t ∈ E) : HasDerivAt f (j t) t :=
    ((a.contDiffAt (o.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (e t)
  have q : HasDerivAt j (fderiv ℝ (fun z => G h z i) x (v i)) 0 := by
    have u := (((contDiffOn_pi.mp (helper_nabla_c1 o a) i).contDiffAt
      (o.mem_nhds (show p 0 ∈ E by rwa [p0]))).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
        (0:ℝ) (e 0)
    rw [p0] at u
    exact u
  have j0 : j 0 = 0 := by simp [j,p0,helper_nabla,l.fderiv_eq_zero]
  have ct : Tendsto p (𝓝 0) (𝓝 x) := p0 ▸ (e 0).continuousAt
  have ok : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < j t ∧ p t ∈ E ∧ f t ≤ f 0 := by
    filter_upwards [q.tendsto_slope_zero_right.eventually (lt_mem_nhds r),
      self_mem_nhdsWithin, (ct.eventually (o.mem_nhds m)).filter_mono nhdsWithin_le_nhds,
      (ct.eventually l).filter_mono nhdsWithin_le_nhds] with t ht u w y
    simp only [zero_add,j0,sub_zero,smul_eq_mul,mem_Ioi] at ht
    exact ⟨pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt u)),w,by simpa [f,p0] using y⟩
  obtain ⟨z,hz,hz'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ok
  obtain ⟨t,ht,tu⟩ := exists_between (show 0 < z from hz)
  have c : ContinuousOn f (Icc 0 t) := by
    intro s hs
    apply (b s ?_).continuousAt.continuousWithinAt
    rcases hs.1.eq_or_lt with rfl|hs'
    · rwa [p0]
    exact (hz' ⟨hs',hs.2.trans_lt tu⟩).2.1
  obtain ⟨s,hs,w⟩ := exists_hasDerivAt_eq_slope f j ht c (fun y hy =>
    b y (hz' ⟨hy.1,hy.2.trans tu⟩).2.1)
  exact (hz' ⟨hs.1,hs.2.trans tu⟩).1.not_ge (w.symm ▸ div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hz' ⟨ht,tu⟩).2.2) (sub_nonneg.mpr ht.le))
noncomputable abbrev LaplacianAtInteriorMaximum := @helper_max_laplacian

theorem helper_perturb (o : IsOpen E) (a : ContDiffOn ℝ 2 h E) (m : x ∈ E)
    (c : ℝ) :
    D (G (fun y => h y + c * (y 0)^2)) x = D (G h) x + 2*c := by
  have b (i : Fin 3) : fderiv ℝ (fun y => G (fun z => h z + c * (z 0)^2) y i) x (v i) =
      fderiv ℝ (fun y => G h y i) x (v i) + c * (2 * ((v i : R 3) 0)) * ((v i : R 3) 0) := by
    have e : (fun y => G (fun z => h z + c * (z 0)^2) y i) =ᶠ[𝓝 x]
        fun y => G h y i + c * (2 * y 0) * ((v i : R 3) 0) := by
      filter_upwards [o.mem_nhds m] with y hy
      have u := ((a.contDiffAt (o.mem_nhds hy)).differentiableAt (by norm_num)).hasFDerivAt
      have d := u.add (((hasFDerivAt_apply (𝕜 := ℝ) (0:Fin 3) y).pow 2).const_mul c)
      have r : fderiv ℝ (fun z => h z + c * (z 0)^2) y = _ := d.fderiv
      unfold helper_nabla
      rw [r]
      simp;ring
    have l := (((contDiffOn_pi.mp (helper_nabla_c1 o a) i).contDiffAt
      (o.mem_nhds m)).differentiableAt one_ne_zero).hasFDerivAt
    have q := l.add ((((hasFDerivAt_apply (𝕜 := ℝ) (0:Fin 3) x).const_mul 2).const_mul c).mul_const
      ((v i : R 3) 0))
    rw [e.fderiv_eq]
    have u := congrArg (fun L : (R 3) →L[ℝ] ℝ => L (v i)) q.fderiv
    simp at u
    simpa only [mul_comm (c * _) _] using! u
  simp only [helper_div,Fin.sum_univ_three,b]
  simp [Pi.single_apply];ring
noncomputable abbrev PerturbedLaplacian := @helper_perturb

theorem helper_harmonic_bound {K : Set (R 3)} (o : IsOpen E) (k : IsCompact K) (u : K ⊆ E)
    (a : ContDiffOn ℝ 2 h E) (z : EqOn (D (G h)) 0 E) (b : EqOn h 0 (frontier K))
    (m : x ∈ K) : h x ≤ 0 := by
  by_contra! r
  obtain ⟨p,_,hp⟩ := k.exists_isMaxOn (f := fun y => (y 0)^2) ⟨x,m⟩ (by fun_prop)
  let c := h x / ((p 0)^2+1)
  have cp : 0 < c := by unfold c; positivity
  let f := fun y : R 3 => h y + c * (y 0)^2
  have l : ContDiffOn ℝ 2 f E := a.add (by fun_prop)
  obtain ⟨y,hy,hm⟩ := k.exists_isMaxOn ⟨x,m⟩ (l.continuousOn.mono u)
  have i : y ∈ interior K := by
    by_contra q
    have j : h y = 0 := b (show y ∈ frontier K from ⟨subset_closure hy,q⟩)
    have t : c * ((p 0)^2 + 1) = h x := div_mul_cancel₀ _ (by positivity)
    have d : f x ≤ f y := hm m
    unfold f at d
    nlinarith [mul_le_mul_of_nonneg_left (show (y 0)^2 ≤ (p 0)^2 from hp hy) cp.le,
      mul_nonneg cp.le (sq_nonneg (x 0))]
  have w := helper_max_laplacian o l (u hy) (hm.isLocalMax (mem_interior_iff_mem_nhds.mp i))
  unfold f at w
  rw [helper_perturb o a (u hy),z (u hy),Pi.zero_apply] at w
  linarith
noncomputable abbrev ZeroBoundaryUpperBound := @helper_harmonic_bound

theorem exercise_10_31_c {K : Set (R 3)} (o : IsOpen E) (k : IsCompact K) (u : K ⊆ E)
    (a : ContDiffOn ℝ 2 h E) (z : EqOn (D (G h)) 0 E) (b : EqOn h 0 (frontier K)) :
    EqOn h 0 K := by
  have j : G (-h) = -G h := by
    funext y i
    simp [helper_nabla,fderiv_neg]
  have w : EqOn (D (G (-h))) 0 E := by
    intro y hy
    rw [j]
    simpa [helper_div,fderiv_fun_neg] using z hy
  intro y hy
  have t := helper_harmonic_bound o k u a.neg w (fun x hx => by simp [b hx]) hy
  exact le_antisymm (helper_harmonic_bound o k u a z b hy) (neg_nonpos.mp t)
noncomputable abbrev HarmonicBoundaryUniqueness := @exercise_10_31_c

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10

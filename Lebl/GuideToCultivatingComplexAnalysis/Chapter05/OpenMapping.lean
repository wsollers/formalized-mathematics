import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Hurwitz
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology
variable {U V : Set ℂ} {f g : ℂ → ℂ} {p : ℂ}

theorem p144_l28 :
    let B := fun z : ℝ × ℝ => (z.1,z.1*z.2)
    Continuous B ∧ range B = {z | z.1 ≠ 0 ∨ z.2 = 0} ∧ ¬IsOpen (range B) ∧ ¬IsClosed (range B) := by
  intro B
  have e : range B = {z | z.1 ≠ 0 ∨ z.2 = 0} := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨a,b⟩,e⟩
      simp [B] at e
      rcases e with ⟨rfl,rfl⟩
      by_cases h : a = 0 <;> simp [h]
    rintro (h|h)
    · exact ⟨(x,y/x),Prod.ext rfl (mul_div_cancel₀ _ h)⟩
    exact ⟨(x,0),Prod.ext rfl ((mul_zero x).trans h.symm)⟩
  refine ⟨by unfold B; fun_prop,e,?_⟩
  rw [e]
  constructor
  · intro o
    obtain ⟨r,h,m⟩ := Metric.isOpen_iff.mp o (0,0) (Or.inr rfl)
    have i := m (show ((0:ℝ),r/2) ∈ ball (0,0) r by
      simp [mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos h,abs_of_pos (half_pos h),h,half_lt_self h])
    exact i.elim (fun n => n rfl) (half_pos h).ne'
  intro c
  obtain ⟨r,h,m⟩ := Metric.isOpen_iff.mp c.isOpen_compl (0,1) (by simp)
  exact m (show (r/2,(1:ℝ)) ∈ ball (0,1) r by
    simp [mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos h,abs_of_pos (half_pos h),h,half_lt_self h])
    (.inl (half_pos h).ne')
abbrev BlowUpImage := p144_l28

theorem p144_l35 (h : Continuous f) (o : IsOpen V) : IsOpen (f ⁻¹' V) := o.preimage h
abbrev OpenPreimage := @p144_l35

theorem theorem_5_5_1 (o : IsOpen U) (c : IsPreconnected U) (d : Holomorphic f U)
    (n : ¬∃ w, ∀ z ∈ U, f z = w) : ∀ V ⊆ U, IsOpen V → IsOpen (f '' V) :=
  ((analytic o d).is_constant_or_isOpen c).resolve_left n
abbrev OpenMapping := @theorem_5_5_1

lemma noFlatInj (o : IsOpen U) (i : InjOn f U) (hp : p ∈ U) :
    ¬∀ᶠ z in 𝓝 p, f z = f p := by
  intro h
  obtain ⟨z,⟨e,hz⟩,n⟩ := (((h.and (o.eventually_mem hp)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] p ≤ 𝓝 p)).and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact n (i hz hp e)

lemma imageNhd (a : AnalyticAt ℂ f p) (n : ¬∀ᶠ z in 𝓝 p, f z = f p) (h : V ∈ 𝓝 p) :
    f '' V ∈ 𝓝 (f p) :=
  (a.eventually_constant_or_nhds_le_map_nhds.resolve_left n) (image_mem_map h)

lemma injectiveOpen (o : IsOpen U) (d : Holomorphic f U) (i : InjOn f U) : IsOpen (f '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,hp,rfl⟩
  exact imageNhd (analytic o d p hp) (noFlatInj o i hp) (o.mem_nhds hp)

lemma inverseContinuous (o : IsOpen U) (d : Holomorphic f U) (i : InjOn f U)
    (j : LeftInvOn g f U) (hp : p ∈ U) : ContinuousAt g (f p) := by
  rw [ContinuousAt,j hp]
  intro S hS
  apply mem_of_superset (imageNhd (analytic o d p hp) (noFlatInj o i hp)
    (inter_mem (o.mem_nhds hp) hS))
  rintro _ ⟨z,hz,rfl⟩
  exact show g (f z) ∈ S by rw [j hz.1]; exact hz.2

theorem exercise_5_5_1 (o : IsOpen U) (d : Holomorphic f U) (i : BijOn f U V)
    (j : InvOn g f U V) : ContinuousOn g V := by
  intro w hw
  obtain ⟨p,hp,rfl⟩ := i.surjOn hw
  exact (inverseContinuous o d i.injOn j.1 hp).continuousWithinAt
abbrev ContinuousHolomorphicInverse := @exercise_5_5_1

theorem exercise_5_5_2 (o : IsOpen U) (c : IsPreconnected U) (d : Holomorphic f U)
    (m : MapsTo f U V) (hp : p ∈ U) (b : f p ∈ frontier V) :
    ∃ w, ∀ z ∈ U, f z = w := by
  by_contra n
  exact b.2 (mem_interior_iff_mem_nhds.mpr (mem_of_superset
    ((theorem_5_5_1 o c d n U Subset.rfl o).mem_nhds (mem_image_of_mem f hp))
    (mapsTo_iff_image_subset.mp m)))
abbrev BoundaryImageForcesConstant := @exercise_5_5_2

theorem exercise_5_5_3 (o : IsOpen U) (c : IsPreconnected U) (d : Holomorphic f U)
    (m : ∀ z ∈ U, |(f z).im| = |(f z).re|) : ∃ w, ∀ z ∈ U, f z = w := by
  by_contra n
  have s : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (by rintro rfl; exact n ⟨0,by simp⟩)
  obtain ⟨p,hp⟩ := s
  obtain ⟨r,h,b⟩ := Metric.isOpen_iff.mp (theorem_5_5_1 o c d n U Subset.rfl o) _
    (mem_image_of_mem _ hp)
  have H (t : ℝ) (a : |t| < r) : |(f p).im| = |(f p).re+t| := by
    obtain ⟨z,hz,e⟩ := b (show f p+(t:ℂ) ∈ ball (f p) r by simpa [mem_ball,dist_eq_norm] using a)
    simpa [e] using m z hz
  have A := congrArg (fun x : ℝ => x^2) (H (r/2) (by rw [abs_of_pos (half_pos h)]; linarith))
  have B := congrArg (fun x : ℝ => x^2) (H (-(r/2)) (by
    rw [abs_neg,abs_of_pos (half_pos h)]; linarith))
  have C := congrArg (fun x : ℝ => x^2) (m p hp)
  simp only [sq_abs] at A B C
  nlinarith [sq_pos_of_pos h]
abbrev DiagonalValuesConstant := @exercise_5_5_3

theorem exercise_5_1_5 (a : AnalyticAt ℂ f p) (n : ¬∀ᶠ z in 𝓝 p, f z = f p) :
    ¬IsLocalMin (fun z => (f z).re) p ∧ ¬IsLocalMax (fun z => (f z).re) p := by
  constructor
  · intro m
    obtain ⟨r,h,b⟩ := Metric.mem_nhds_iff.mp (imageNhd a n
      (show {z | (f p).re ≤ (f z).re} ∈ 𝓝 p from m))
    obtain ⟨z,hz,e⟩ := b (show f p-((r/2:ℝ):ℂ) ∈ ball (f p) r by
      simp [mem_ball,dist_eq_norm,abs_of_pos h,abs_of_pos (half_pos h),half_lt_self h])
    change (f p).re ≤ (f z).re at hz
    simp only [e,sub_re,ofReal_re] at hz
    linarith
  intro m
  obtain ⟨r,h,b⟩ := Metric.mem_nhds_iff.mp (imageNhd a n
    (show {z | (f z).re ≤ (f p).re} ∈ 𝓝 p from m))
  obtain ⟨z,hz,e⟩ := b (show f p+((r/2:ℝ):ℂ) ∈ ball (f p) r by
    simp [mem_ball,dist_eq_norm,abs_of_pos h,abs_of_pos (half_pos h),half_lt_self h])
  change (f z).re ≤ (f p).re at hz
  simp only [e,add_re,ofReal_re] at hz
  linarith
abbrev SaddleAtNonconstantGerm := @exercise_5_1_5

theorem p145_l43_max (a : AnalyticAt ℂ f p) (n : ¬∀ᶠ z in 𝓝 p, f z = f p) :
    ¬IsLocalMax (fun z => ‖f z‖) p := by
  intro m
  have h := imageNhd a n (show {z | ‖f z‖ ≤ ‖f p‖} ∈ 𝓝 p from m)
  have b : f p ∈ interior (closedBall (0:ℂ) ‖f p‖) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset h (by
      rintro _ ⟨z,hz,rfl⟩; exact mem_closedBall_zero_iff.mpr hz))
  rw [interior_closedBall',mem_ball_zero_iff] at b
  exact lt_irrefl _ b
abbrev InteriorValueExcludesMaximum := @p145_l43_max

theorem exercise_5_5_4 {M r : ℝ} (o : IsOpen U) (d : Holomorphic f U)
    (m : 0 < M) (b : ∀ w ∈ U, ‖deriv (deriv f) w‖ ≤ M) (h : 0 < r)
    (s : closedBall p r ⊆ U) (n : M/2*r < ‖deriv f p‖) :
    0 < ‖deriv f p‖*r-M/2*r^2 ∧
    ball (f p) (‖deriv f p‖*r-M/2*r^2) ⊆ f '' ball p r := by
  refine ⟨by nlinarith [mul_lt_mul_of_pos_right n h],p145_l43 o h s d ?_⟩
  intro z hz
  have a : ‖z-p‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hz
  have c := convex_closedBall p r
  have j (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Edge p z t ∈ closedBall p r :=
    c.segment_subset (mem_closedBall_self h.le) (sphere_subset_closedBall hz) (edgeMem ht)
  let R := fun t => f (Edge p z t)-f p-deriv f p*(Edge p z t-p)
  let V := fun t => (deriv f (Edge p z t)-deriv f p)*(z-p)
  have D (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt R (V t) t := by
    have D₁ := (d _ (s (j t ht))).hasDerivAt.scomp t (edgeD p z t)
    convert! (D₁.sub_const (f p)).sub (((edgeD p z t).sub_const p).const_mul (deriv f p)) using 1
    simp [V,smul_eq_mul]; ring
  let B := fun t : ℝ => M/2*r^2*t^2
  have E (t : ℝ) : HasDerivAt B (M*r^2*t) t := by
    convert! ((hasDerivAt_id' t).pow 2).const_mul (M/2*r^2) using 1
    norm_num
    <;> ring
  have J (t) (ht : t ∈ Ico (0:ℝ) 1) : ‖V t‖ ≤ M*r^2*t := by
    have H := c.norm_image_sub_le_of_norm_deriv_le (f := deriv f) (𝕜 := ℂ)
      (fun w hw => (analytic o d w (s hw)).deriv.differentiableAt)
      (fun w hw => b _ (s hw)) (mem_closedBall_self h.le) (j t (Ico_subset_Icc_self ht))
    rw [show Edge p z t-p = t*(z-p) by unfold Edge definition_3_1_12; ring,
      norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,a] at H
    unfold V
    rw [norm_mul,a]
    exact (mul_le_mul_of_nonneg_right H h.le).trans_eq (by ring)
  have L := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (show ContinuousOn R (Icc 0 1) from fun t ht => (D t ht).continuousAt.continuousWithinAt)
    (fun t ht => (D t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show ‖R 0‖ ≤ B 0 by simp [R,B,Edge,definition_3_1_12]) E J (right_mem_Icc.mpr zero_le_one)
  have l : ‖f z-f p-deriv f p*(z-p)‖ ≤ M/2*r^2 := by
    simpa [R,B,Edge,definition_3_1_12] using L
  have k := norm_sub_norm_le (deriv f p*(z-p)) (f z-f p)
  rw [norm_mul,a,norm_sub_rev (deriv f p*(z-p))] at k
  linarith
abbrev SecondDerivativeImageRadius := @exercise_5_5_4

theorem exercise_5_5_6_line : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ x : ℝ, (f x).im = 0) ∧ ¬∃ w, ∀ z, f z = w := by
  refine ⟨id,differentiable_id,fun _ => rfl,?_⟩
  rintro ⟨_,h⟩
  exact zero_ne_one ((h 0).trans (h 1).symm)
abbrev RealLineCounterexample := exercise_5_5_6_line

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05

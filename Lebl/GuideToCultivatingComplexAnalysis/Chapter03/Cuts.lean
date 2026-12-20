import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Cauchy
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Set Metric MeasureTheory
open scoped Real
open scoped ComplexConjugate

-- Coordinates with the outer centre at zero and the inner centre at a ≥ 0.
def cutDomain (R a h : ℝ) :=
  ball (0:ℂ) R ∩ {w | w.re ≠ a ∨ 0 < h*w.im}

private lemma cutStar {R a h : ℝ} (j : (a:ℂ)+h*I ∈ ball 0 R) (n : h ≠ 0) :
    IsOpen (cutDomain R a h) ∧ StarLike (cutDomain R a h) ∧ (a:ℂ) ∉ cutDomain R a h := by
  have q := sq_pos_of_ne_zero n
  refine ⟨isOpen_ball.inter ((isOpen_ne.preimage continuous_re).union
    (isOpen_lt continuous_const (continuous_const.mul continuous_im))),
    ⟨(a:ℂ)+h*I,⟨j,Or.inr (by simpa [sq] using q)⟩,?_⟩,by simp [cutDomain]⟩
  intro w hw u v hu hv s
  refine ⟨convex_ball _ _ j hw.1 hu hv s,?_⟩
  simp only [mem_setOf_eq,add_re,add_im,smul_re,smul_im,ofReal_re,ofReal_im,
    mul_I_re,mul_I_im,smul_eq_mul,neg_zero,add_zero,zero_add]
  rcases hv.eq_or_lt with rfl|p
  · right; simp at s; simpa [s,sq] using q
  rcases hw.2 with k|k
  · left
    intro e
    apply k
    apply mul_left_cancel₀ p.ne'
    linear_combination e - a*s
  right
  nlinarith [mul_nonneg hu q.le,mul_pos p k]

def cutCycle (r a s x y : ℝ) (f : ℂ → ℂ) :=
  Line (circleMap 0 r) x y f + side (circleMap 0 r y) (circleMap a s y) f -
    Line (circleMap a s) x y f - side (circleMap 0 r x) (circleMap a s x) f

def cutFits (r a s x y h R : ℝ) :=
  MapsTo (circleMap 0 r) (Icc x y) (cutDomain R a h) ∧
  MapsTo (circleMap a s) (Icc x y) (cutDomain R a h) ∧
  segment ℝ (circleMap 0 r x) (circleMap a s x) ⊆ cutDomain R a h ∧
  segment ℝ (circleMap 0 r y) (circleMap a s y) ⊆ cutDomain R a h

theorem exercise_3_2_22 {U : Set ℂ} {p z : ℂ} {r s : ℝ}
    (o : IsOpen U) (m : closedBall p r ⊆ U) (j : 0 < s) (l : dist z p+s < r) :
    let a := dist z p
    ∃ (u : ℂ) (R : ℝ), ‖u‖ = 1 ∧ p+u*a = z ∧ r < R ∧
      MapsTo (fun w => p+u*w) (ball 0 R) U ∧
      (∀ h ∈ ({s,-s} : Set ℝ), IsOpen (cutDomain R a h) ∧ StarLike (cutDomain R a h) ∧
        (a:ℂ) ∉ cutDomain R a h) ∧
      cutFits r a s 0 π s R ∧ cutFits r a s (-π) 0 (-s) R := by
  intro a
  have v : 0 ≤ a := dist_nonneg
  have hr : 0 < r := by change a+s < r at l; linarith
  obtain ⟨δ,d,b⟩ := (isCompact_closedBall p r).exists_cthickening_subset_open o m
  rw [cthickening_closedBall d.le hr.le] at b
  let R := δ+r
  have w : r < R := by unfold R; linarith
  let u := exp ((z-p).arg*I)
  have n : ‖u‖ = 1 := norm_exp_ofReal_mul_I _
  refine ⟨u,R,n,by rw [mul_comm]; unfold a u; rw [dist_eq_norm,norm_mul_exp_arg_mul_I]; ring,
    w,fun y hy => b (mem_closedBall.mpr ?_),?_⟩
  · simpa [dist_eq_norm,norm_mul,n] using (mem_ball_zero_iff.mp hy).le
  change a+s < r at l
  have L (y : ℂ) (hy : ‖y‖ ≤ s) : (a:ℂ)+y ∈ ball 0 R := by
    apply mem_ball_zero_iff.mpr
    apply (norm_add_le _ _).trans_lt
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg v]; linarith
  have O (t : ℝ) : circleMap 0 r t ∈ ball 0 R :=
    mem_ball.mpr ((mem_sphere.mp (circleMap_mem_sphere _ hr.le _)).trans_lt w)
  have A (t : ℝ) : circleMap a s t ∈ ball 0 R := by
    simpa [circleMap] using L (circleMap 0 s t) (by simp [abs_of_pos j])
  have B (h t : ℝ) (e : h ≠ 0) (ht : 0 ≤ h*Real.sin t) :
      circleMap 0 r t ∈ cutDomain R a h ∧ circleMap a s t ∈ cutDomain R a h := by
    have H (y : ℂ) (hy : y ∈ ball 0 R) (q : y ≠ a) (b : 0 ≤ h*y.im) (e : h ≠ 0) :
        y ∈ cutDomain R a h := by
      refine ⟨hy,or_iff_not_imp_left.mpr fun k => b.lt_of_ne ?_⟩
      intro f
      exact q (Complex.ext (not_not.mp k) ((mul_eq_zero.mp f.symm).resolve_left e))
    constructor
    · exact H _ (O t) (circleMap_ne_mem_ball (mem_ball_zero_iff.mpr
        (by rw [norm_real,Real.norm_eq_abs,abs_of_nonneg v]; linarith)) _) (by
          rw [circleMap_zero_im,mul_left_comm]; exact mul_nonneg hr.le ht) e
    exact H _ (A t) (circleMap_ne_center j.ne') (by
      simp [circleMap]; nlinarith [mul_nonneg j.le ht]) e
  have D (t h : ℝ) (e : Real.cos t = 1 ∨ Real.cos t = -1) :
      segment ℝ (circleMap 0 r t) (circleMap a s t) ⊆ cutDomain R a h := by
    intro y hy
    refine ⟨(convex_ball _ _).segment_subset (O t) (A t) hy,Or.inl ?_⟩
    obtain ⟨u,v,hu,hv,g,rfl⟩ := hy
    rcases e with e|e <;> simp [circleMap,e] <;> intro q
    · nlinarith [mul_nonneg hu (show 0 ≤ r-a-s by linarith),congrArg (· * a) g,congrArg (· * s) g]
    nlinarith [mul_nonneg hu (show 0 ≤ r+a-s by linarith),congrArg (· * a) g,congrArg (· * s) g]
  refine ⟨?_,⟨?_,?_,D _ _ (by simp),D _ _ (by simp)⟩,
    ⟨?_,?_,D _ _ (by simp),D _ _ (by simp)⟩⟩
  · intro h hh
    rcases (show h = s ∨ h = -s by simpa using hh) with rfl|e
    · exact cutStar (L _ (by simp [norm_mul,abs_of_pos j])) j.ne'
    subst h; exact cutStar (L _ (by simp [norm_mul,abs_of_pos j])) (neg_ne_zero.mpr j.ne')
  · exact fun t ht => (B s t j.ne' (mul_nonneg j.le (Real.sin_nonneg_of_mem_Icc ht))).1
  · exact fun t ht => (B s t j.ne' (mul_nonneg j.le (Real.sin_nonneg_of_mem_Icc ht))).2
  · exact fun t ht => (B (-s) t (neg_ne_zero.mpr j.ne') (mul_nonneg_of_nonpos_of_nonpos (by linarith)
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 ht.1))).1
  exact fun t ht => (B (-s) t (neg_ne_zero.mpr j.ne') (mul_nonneg_of_nonpos_of_nonpos (by linarith)
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 ht.1))).2
abbrev SlitDiscCuts := @exercise_3_2_22

theorem p069_l31 (a r s : ℝ) (hr : 0 < r) (hs : 0 < s) (f : ℂ → ℂ)
    (k : ContinuousOn f (sphere 0 r ∪ sphere a s)) :
    cutCycle r a s 0 π f + cutCycle r a s (-π) 0 f =
      circleIntegral f 0 r - circleIntegral f a s := by
  have J (p : ℂ) (R : ℝ) (l : 0 < R) (c : ContinuousOn f (sphere p R)) :
      Line (circleMap p R) (-π) 0 f + Line (circleMap p R) 0 π f = circleIntegral f p R := by
    let G := fun t => f (circleMap p R t)*deriv (circleMap p R) t
    have C : Continuous G := (c.comp_continuous (continuous_circleMap _ _)
      (fun t => circleMap_mem_sphere _ l.le t)).mul (by rw [show deriv (circleMap p R) = (fun t => circleMap 0 R t * I) from funext (deriv_circleMap p R)]; fun_prop)
    have H : Function.Periodic G (2*π) := by
      intro t; simp [G,deriv_circleMap,periodic_circleMap _ _ t]
    rw [← (p056_l47 p l).2.2]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (C.intervalIntegrable _ _) (C.intervalIntegrable _ _)).trans
      (by simpa [show -π+2*π = π by ring] using! H.intervalIntegral_add_eq (-π) 0)
  have E (p : ℂ) (R : ℝ) : circleMap p R (-π) = circleMap p R π := by
    simpa [show -π+2*π = π by ring] using ((periodic_circleMap p R) (-π)).symm
  unfold cutCycle
  rw [E,E,← J 0 r hr (k.mono subset_union_left),← J a s hs (k.mono subset_union_right)]
  abel
abbrev OppositeBridgeCancellation := p069_l31

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03

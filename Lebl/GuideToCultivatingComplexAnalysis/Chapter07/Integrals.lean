import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Series
import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Harnack
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Complex InnerProductSpace MeasureTheory Chapter02 Chapter03
open Real (circleAverage)
open scoped Real
open scoped Topology Interval ComplexConjugate
variable {U : Set ℂ} {u : ℂ → ℝ} {f : ℂ → ℂ} {s t : ℝ}

theorem exercise_7_2_9 (k : ContinuousOn f (closedBall 0 1)) (d : Holomorphic f (ball 0 1))
    (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
    f z = τ⁻¹ * (∮ w in C(0,1), ((w+z)/(w-z))*((f w).re : ℂ)/w) + I*(f 0).im := by
  let D := ball (0:ℂ) 1
  let G := schwarz 0 1 (re ∘ f)
  have c := (Complex.continuous_re.comp_continuousOn k).mono (sphere_subset_closedBall (x := (0:ℂ)) (ε := (1:ℝ)))
  obtain ⟨g,e⟩ := schwarzData one_pos c
  have v : EqOn (re ∘ G) (re ∘ f) D := fun _ hw =>
    (e hw).trans (p175_l04 (p166_l60 isOpen_ball d).1 (Complex.continuous_re.comp_continuousOn k) (ball_subset_closedBall hw))
  obtain ⟨a,A⟩ := exercise_2_1_5 isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected
    (f := fun w => (f w-G w)/I) (fun w hw => ((d w hw).sub (g w hw)).div_const _)
    (fun w hw => by
      have h : (G w).re = (f w).re := v hw
      simp [div_im,h])
  have J : (G 0).im = 0 := by
    have E : G 0 = circleAverage (ofReal ∘ (re ∘ f)) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro w hw
      rw [abs_one] at hw
      simp [herglotzRieszKernel,show w ≠ 0 by rintro rfl; simp [mem_sphere] at hw]
    rw [E,← imCLM_apply,← imCLM.circleAverage_comp_comm
      ((continuous_ofReal.comp_continuousOn c).circleIntegrable zero_le_one)]
    simp [Function.comp_def,Real.circleAverage_const]
  have b : (f 0).im = a := by
    simpa [div_re,J] using congrArg re (A 0 (mem_ball_self one_pos))
  have h : G z = τ⁻¹ * (∮ w in C(0,1), ((w+z)/(w-z))*((f w).re : ℂ)/w) := by
    unfold G schwarz
    rw [Real.circleAverage_eq_circleIntegral one_ne_zero,smul_eq_mul,τ]
    congr 1
    apply circleIntegral.integral_congr zero_le_one
    intro w _
    simp [herglotzRieszKernel,div_eq_mul_inv]; ring
  rw [← h,b]
  linear_combination (div_eq_iff I_ne_zero).mp (A z hz)
abbrev SchwarzIntegral := @exercise_7_2_9

lemma massWitness (h : Harmonic u (closedBall 0 1)) (e : u 0 = 0)
    (m : (∫ t in -π..π, |u (circleMap 0 1 t)|) = 4*π) :
    ∃ t, 1 ≤ u (circleMap 0 1 t) := by
  let v := fun z => max (u z) 0
  have a := exercise_7_2_14 one_pos h e
  have k : ContinuousOn v (sphere 0 1) :=
    (h.contDiffOn.continuousOn.mono sphere_subset_closedBall).sup continuousOn_const
  have q : circleAverage v 0 1 = 1 := by
    rw [symmetricAverage,smul_eq_mul,inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne']
    unfold v; rw [m] at a; linarith
  by_contra! n
  have b (z) (hz : z ∈ sphere (0:ℂ) 1) : v z < 1 := by
    rw [← abs_one (α := ℝ),← image_circleMap_Ioc] at hz
    obtain ⟨t,_,rfl⟩ := hz
    exact max_lt (n t) one_pos
  exact (strictCircle one_pos k (fun z hz => (b _ hz).le)
    ⟨_,circleMap_mem_sphere _ zero_le_one 0,b _ (circleMap_mem_sphere _ zero_le_one 0)⟩).ne q

theorem exercise_7_2_15 (h : Harmonic u (closedBall 0 1)) (e : u 0 = 0)
    (m : (∫ t in -π..π, |u (circleMap 0 1 t)|) = 4*π) :
    (∃ t, u (circleMap 0 1 t) = 1) ∧ ∃ t, u (circleMap 0 1 t) = -1 := by
  obtain ⟨t,l⟩ := massWitness h e m
  obtain ⟨s,j⟩ := massWitness h.neg (by simp [e]) (by simpa using m)
  simp only [Pi.neg_apply] at j
  have k := h.contDiffOn.continuousOn.comp_continuous (continuous_circleMap 0 1)
    (fun w => sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one w))
  have q := isPreconnected_univ.intermediate_value (mem_univ s) (mem_univ t) k.continuousOn
  obtain ⟨x,_,a⟩ := q (show (1:ℝ) ∈ Icc (u (circleMap 0 1 s)) (u (circleMap 0 1 t))
    from ⟨by linarith,l⟩)
  obtain ⟨y,_,b⟩ := q (show (-1:ℝ) ∈ Icc (u (circleMap 0 1 s)) (u (circleMap 0 1 t))
    from ⟨by linarith,by linarith⟩)
  exact ⟨⟨_,a⟩,_,b⟩
abbrev TwoTraceLevels := @exercise_7_2_15

theorem exercise_7_2_16 {F : ℂ → ℝ → ℝ} (o : IsOpen U)
    (k : ContinuousOn (Function.uncurry F) (U ×ˢ Icc 0 1))
    (d : ∀ t ∈ Icc (0:ℝ) 1, Harmonic (fun z => F z t) U) :
    Harmonic (fun z => ∫ t in (0:ℝ)..1, F z t) U := by
  let G := fun (z : U) (t : ℝ) => F z (projIcc 0 1 zero_le_one t)
  have K : Continuous (Function.uncurry G) := k.comp_continuous (f := fun x : U × ℝ => ((x.1:ℂ),(projIcc 0 1 zero_le_one x.2:ℝ)))
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp ((continuous_projIcc (h := zero_le_one)).comp continuous_snd)))
    (fun x => ⟨x.1.property,(projIcc 0 1 zero_le_one x.2).property⟩)
  have c : ContinuousOn (fun z => ∫ t in (0:ℝ)..1, F z t) U := by
    rw [continuousOn_iff_continuous_restrict]
    apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) K 0 1).congr
    intro z
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => by simp [G,projIcc_of_mem zero_le_one ht]
  apply (theorem_7_2_5 o c).mpr
  intro p hp
  obtain ⟨R,a,s⟩ := Metric.isOpen_iff.mp o _ hp
  refine ⟨R,a,s,fun r b l => ?_⟩
  let H := fun θ t => F (circleMap p r θ) t
  have j : ContinuousOn (Function.uncurry H) (Icc 0 (2*π) ×ˢ Icc 0 1) :=
    k.comp (((continuous_circleMap _ _).comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun x hx => ⟨s (closedBall_subset_ball l (sphere_subset_closedBall
        (circleMap_mem_sphere p b.le x.1))),hx.2⟩)
  have T : IntegrableOn (Function.uncurry H) (uIoc 0 (2*π) ×ˢ uIoc 0 1) := by
    rw [uIoc_of_le Real.two_pi_pos.le,uIoc_of_le zero_le_one]
    exact (j.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  dsimp only
  erw [Real.circleAverage_def,smul_eq_mul,intervalIntegral_intervalIntegral_swap T,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun t ht => p177_l32 (d t ht) s b.le l
abbrev HarmonicFubini := @exercise_7_2_16

def box (s : ℝ) := {z : ℂ | |z.re| < s ∧ |z.im| < 1}
def steps (s t : ℝ) := ⌈4*t/min (s-t) 1⌉₊ + 1

theorem exercise_7_2_21_a (a : 0 < t) (b : t < s) :
    comparison (box s) (ofReal '' Icc (-t) t) (3^(steps s t)) := by
  let r := min (s-t) 1/2
  have d : 0 < min (s-t) 1 := lt_min (sub_pos.mpr b) one_pos
  have j : 0 < r := half_pos d
  have S (x : ℝ) (hx : x ∈ Icc (-t) t) : ball (x:ℂ) (2*r) ⊆ box s := by
    intro z hz
    have e : ‖z-x‖ < min (s-t) 1 := by rwa [mem_ball,dist_eq_norm,show 2*r = min (s-t) 1 by unfold r; ring] at hz
    have m := abs_lt.mp ((abs_re_le_norm _).trans_lt (lt_min_iff.mp e).1)
    simp only [sub_re,ofReal_re] at m
    exact ⟨abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩,
      by simpa using (abs_im_le_norm _).trans_lt (lt_min_iff.mp e).2⟩
  intro u h
  have L (n : ℕ) (x y : ℝ) (hx : x ∈ Icc (-t) t) (hy : y ∈ Icc (-t) t)
      (l : |x-y| < n*r) : u x ≤ 3^n*u y := by
    induction n generalizing x with
    | zero => simp at l; exact absurd l (not_lt.mpr (abs_nonneg _))
    | succ n ih =>
      by_cases small : |x-y| < r
      · have k := (p181_l25 j (S y hy) (z := x) (by simpa [mem_ball,dist_eq_norm,
          ← ofReal_sub,Real.norm_eq_abs]) h).2
        exact k.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n))
          (h.2 _ (S y hy (mem_ball_self (by positivity)))))
      have N : 0 < (n:ℝ) := by push_cast at l; nlinarith [le_of_not_gt small,Nat.cast_nonneg (α := ℝ) n]
      let w := ((n:ℝ)*x+y)/(n+1)
      have m : w ∈ Icc (-t) t := by
        constructor
        · rw [show w = _ from rfl,le_div_iff₀ (by positivity)]
          nlinarith [hx.1,hy.1]
        · unfold w; rw [div_le_iff₀ (by positivity)]; nlinarith [hx.2,hy.2]
      have v : |x-w| < r := by
        rw [show x-w = (x-y)/(n+1) by unfold w; field_simp; ring,abs_div,
          abs_of_pos (by positivity : (0:ℝ) < n+1),div_lt_iff₀ (by positivity)]
        push_cast at l; linarith
      have W : |w-y| < n*r := by
        rw [show w-y = n*(x-w) by unfold w; field_simp; ring,abs_mul,abs_of_pos N]
        exact mul_lt_mul_of_pos_left v N
      have k := (p181_l25 j (S w m) (z := x)
        (by simpa [mem_ball,dist_eq_norm,← ofReal_sub,Real.norm_eq_abs] using v) h).2
      rw [pow_succ',mul_assoc]
      exact k.trans (mul_le_mul_of_nonneg_left (ih w m W) (by norm_num))
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  apply L _ _ _ hx hy
  have n := (div_le_iff₀ d).mp (Nat.le_ceil (4*t/min (s-t) 1))
  unfold steps r
  push_cast
  rw [abs_lt]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
abbrev RectangleSegmentBound := @exercise_7_2_21_a

theorem exercise_7_2_21_b (a : 0 < t) (b : t < s) :
    comparison (box s) {(-t:ℂ),(t:ℂ)} (3^(steps s t)) := by
  have l : {(-t:ℂ),(t:ℂ)} ⊆ ofReal '' Icc (-t) t := by
    have h : -t ≤ t := by linarith
    exact insert_subset ⟨-t,⟨le_rfl,h⟩,by simp⟩
      (singleton_subset_iff.mpr ⟨t,⟨h,le_rfl⟩,rfl⟩)
  exact fun _ h _ hx _ hy => exercise_7_2_21_a a b _ h _ (l hx) _ (l hy)
abbrev RectangleEndpointBound := @exercise_7_2_21_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07

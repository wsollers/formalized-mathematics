import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Bocher
import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Boundary

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Complex InnerProductSpace Chapter02 Chapter05
open scoped Real
open Real (circleAverage)
open scoped Topology ComplexConjugate
variable {U : Set ℂ} {u v : ℂ → ℝ} {f : ℂ → ℂ} {p : ℂ} {r : ℝ}

lemma boundedRemoval (o : IsOpen U) (hp : p ∈ U) (h : Harmonic u (U \ {p}))
    {M : ℝ} (b : ∀ z ∈ U \ {p}, |u z| ≤ M) :
    ∃ F, Harmonic F U ∧ EqOn F u (U \ {p}) := by
  apply theorem_7_3_1 o hp h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have t := ((logDown p).const_div_atBot M).norm
  rw [norm_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (o.mem_nhds hp)] with z n m
  rw [norm_div,norm_div,Real.norm_eq_abs,Real.norm_eq_abs M]
  exact div_le_div_of_nonneg_right ((b z ⟨m,n⟩).trans (le_abs_self M)) (norm_nonneg _)

theorem exercise_7_3_1 (a : 0 < r) (d : Holomorphic f (ball p r \ {p})) {B : ℝ}
    (b : ∀ z ∈ ball p r \ {p}, B ≤ (f z).re) : Removable f p := by
  let F := fun z => exp (-f z)
  have D : Holomorphic F (ball p r \ {p}) := fun z hz => (d z hz).neg.cexp
  have k (z) (hz : z ∈ ball p r \ {p}) : ‖F z‖ ≤ Real.exp (-B) := by
    simpa [F,norm_exp] using b z hz
  obtain ⟨h,g⟩ := p166_l60 (isOpen_ball.sdiff isClosed_singleton) D
  obtain ⟨x,X,e⟩ := boundedRemoval isOpen_ball (mem_ball_self a) h
    (fun z hz => (abs_re_le_norm _).trans (k _ hz))
  obtain ⟨y,Y,l⟩ := boundedRemoval isOpen_ball (mem_ball_self a) g
    (fun z hz => (abs_im_le_norm _).trans (k _ hz))
  have j : ContinuousAt (pair x y) p :=
    (continuous_ofReal.continuousAt.comp (X p (mem_ball_self a)).1.continuousAt).add
      ((continuous_ofReal.continuousAt.comp (Y p (mem_ball_self a)).1.continuousAt).mul
        continuousAt_const)
  have t : Tendsto F (𝓝[≠] p) (𝓝 (pair x y p)) := by
    apply j.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p a)] with z n m
    simp [pair,e ⟨m,n⟩,l ⟨m,n⟩]
  have w := puncture isOpen_ball (mem_ball_self a) (show Holomorphic (-f) (ball p r \ {p}) from
    fun z hz => (d z hz).neg)
  rcases exercise_5_2_21 w with ⟨_,G,A,E⟩ | wild
  · exact ⟨-G,A.neg,by simpa using E.neg⟩
  exact False.elim (wild.2.1 ((boundedExtension wild.1).mp (boundedLimit t)))
abbrev LowerRealPartRemovable := @exercise_7_3_1

theorem exercise_7_3_2 :
    let V := ball (0:ℂ) 1 \ {0}
    ContinuousOn (fun z => 1-‖z‖) (frontier V) ∧
      ¬∃ u, Dirichlet V (fun z => 1-‖z‖) u := by
  let V := ball (0:ℂ) 1 \ {0}
  have e : closure V = closedBall 0 1 := by
    refine Subset.antisymm ((closure_mono sdiff_subset).trans closure_ball_subset_closedBall) ?_
    rw [← closure_ball _ one_ne_zero]
    apply closure_minimal _ isClosed_closure
    intro z hz
    by_cases n : z = 0
    · subst z
      apply mem_closure_iff_nhds.mpr
      intro T hT
      exact ((eventually_mem_set.mpr hT).filter_mono
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ))) |>.and
        (((eventually_mem_set.mpr (ball_mem_nhds 0 one_pos)).filter_mono
          nhdsWithin_le_nhds).and eventually_mem_nhdsWithin)).exists
    exact subset_closure ⟨hz,n⟩
  refine ⟨by fun_prop,?_⟩
  rintro ⟨u,_,k,h,t⟩
  change ContinuousOn u (closure V) at k
  rw [e] at k
  have g := exercise_7_2_13 isOpen_ball (mem_ball_self one_pos)
    (k.mono ball_subset_closedBall) h
  have J : frontier (ball (0:ℂ) 1) ⊆ frontier V := by
    intro z hz
    exact ⟨by rw [e]; exact closure_ball_subset_closedBall hz.1,
      fun i => hz.2 (interior_mono sdiff_subset i)⟩
  have D := proposition_7_2_1 isOpen_ball isBounded_ball
    (k.mono closure_ball_subset_closedBall) g continuousOn_const (hc 0) (fun z hz => by
      rw [t (J hz)]
      rw [frontier_ball _ one_ne_zero] at hz
      simp [show ‖z‖ = 1 by simpa [mem_sphere] using hz])
  have q : (0:ℂ) ∈ frontier V := ⟨by rw [e]; simp [mem_closedBall],
    fun i => (interior_subset i).2 rfl⟩
  have := D (subset_closure (mem_ball_self one_pos))
  simp [t q] at this
abbrev PuncturedDirichletObstruction := exercise_7_3_2

def p186_l18 (u : ℂ → ℝ) (z : ℂ) := if 0 ≤ z.im then u z else -u (conj z)
abbrev OddMirror := p186_l18

theorem p186_l43 (s : MapsTo conj U U) (b : ∀ z ∈ U, z.im = 0 → u z = 0)
    (m : p.im = 0) (a : 0 < r) (l : sphere p r ⊆ U) :
    circleAverage (OddMirror u) p r = 0 := by
  let G := fun t => OddMirror u (circleMap p r t)
  have h (t) : G (-t) = -G t := by
    let z := circleMap p r t
    have y : z ∈ U := l (circleMap_mem_sphere p a.le t)
    have e : circleMap p r (-t) = conj z := by
      rw [show conj z = _ from conj_circleMap p r t,conj_eq_iff_im.mpr m]
    change OddMirror u (circleMap p r (-t)) = -OddMirror u z
    rw [e]
    rcases lt_trichotomy z.im 0 with j | j | j
    · simp [OddMirror,p186_l18,j.not_ge,j.le]
    · simp [OddMirror,p186_l18,j,b z y j,conj_eq_iff_im.mpr j]
    simp [OddMirror,p186_l18,j.le,j]
  have E := intervalIntegral.integral_comp_neg G (a := -π) (b := π)
  simp only [neg_neg,h,intervalIntegral.integral_neg] at E
  rw [symmetricAverage,show (∫ t in -π..π, G t) = 0 by linarith,smul_zero]
abbrev CancelReflectedSemicircles := @p186_l43

theorem theorem_7_3_3 (o : IsOpen U) (s : MapsTo conj U U)
    (k : ContinuousOn u (U ∩ {z | 0 ≤ z.im})) (h : Harmonic u (U ∩ {z | 0 < z.im}))
    (b : ∀ z ∈ U, z.im = 0 → u z = 0) :
    Harmonic (OddMirror u) U ∧ EqOn (OddMirror u) u (U ∩ {z | 0 ≤ z.im}) := by
  have c : ContinuousOn (OddMirror u) U := by
    apply ContinuousOn.if
    · rintro z ⟨hz,l⟩
      have t : 0 = z.im := frontier_le_subset_eq continuous_const continuous_im l
      simp [conj_eq_iff_im.mpr t.symm,b z hz t.symm]
    · simpa [(isClosed_le continuous_const continuous_im).closure_eq] using k
    · apply (k.comp continuous_conj.continuousOn _).neg
      rintro z ⟨hz,j⟩
      have e : z.im ≤ 0 := closure_lt_subset_le continuous_im continuous_const
        (by simpa only [not_le] using j)
      exact ⟨s hz,by simpa⟩
  refine ⟨(theorem_7_2_5 o c).mpr ?_,fun z hz => if_pos hz.2⟩
  intro z hz
  by_cases j : z.im = 0
  · obtain ⟨R,a,l⟩ := Metric.isOpen_iff.mp o _ hz
    refine ⟨R,a,l,fun r d v => ?_⟩
    rw [p186_l43 s b j d (sphere_subset_closedBall.trans ((closedBall_subset_ball v).trans l))]
    simp [OddMirror,p186_l18,j,b z hz j]
  have H : HarmonicAt (OddMirror u) z := by
    rcases lt_or_gt_of_ne j with t | t
    · have y := mirrorAt (p := z) (h _ ⟨s hz,by simpa⟩)
      apply (harmonicAt_congr_nhds _).mp y.neg
      filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds t)] with w hw
      exact (if_neg (not_le.mpr hw)).symm
    apply (harmonicAt_congr_nhds _).mp (h z ⟨hz,t⟩)
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds t)] with w hw
    exact (if_pos (le_of_lt hw)).symm
  obtain ⟨R,a,l⟩ := Metric.mem_nhds_iff.mp ((o.eventually_mem hz).and H.eventually)
  refine ⟨R,a,fun _ hw => (l hw).1,fun r d v => ?_⟩
  exact p177_l32 (U := ball z R) (fun _ hw => (l hw).2) Subset.rfl d.le v
abbrev SchwarzHarmonicReflection := @theorem_7_3_3

lemma entireByLine {g : ℂ → ℂ} (d : Differentiable ℂ f) (h : Differentiable ℂ g)
    (a b : ℂ) (n : b ≠ 0) (e : ∀ t : ℝ, f (a+t*b) = g (a+t*b)) : f = g := by
  have m : a ∈ closure ({z | f z = g z} \ {a}) := by
    apply mem_closure_iff_nhds.mpr
    intro T k
    have t : Tendsto (fun t : ℝ => a+t*b) (𝓝[≠] 0) (𝓝 a) := by
      simpa using ((show Continuous (fun t : ℝ => a+t*b) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    obtain ⟨x,hx,j⟩ := ((t.eventually (eventually_mem_set.mpr k)).and
      eventually_mem_nhdsWithin).exists
    exact ⟨_,hx,e x,by simp [n,show x ≠ 0 from j]⟩
  exact funext fun z => (d.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_mem_closure (h.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (mem_univ a) m (mem_univ z)

lemma entireReal (d : Differentiable ℂ f) (h : ∀ x : ℝ, (f x).im = 0) :
    ∀ z, f (conj z) = conj (f z) := by
  have k : Differentiable ℂ (conj ∘ f ∘ conj) := fun z => by
    simpa only [conj_conj] using (d (conj z)).conj_conj
  have t := entireByLine d k 0 1 one_ne_zero (fun x => by simp [conj_eq_iff_im.mpr (h x)])
  exact fun z => by simpa using congrFun t (conj z)

theorem exercise_7_3_5_a (d : Differentiable ℂ f) (h : ∀ x : ℝ, (f x).im = 0)
    (k : ∀ y : ℝ, (f (y*I)).re = 0) : ∀ z, f z = -f (-z) := by
  apply congrFun (entireByLine d (g := fun z => -f (-z)) (by fun_prop) 0 I I_ne_zero ?_)
  intro y
  have t := entireReal d h (y*I)
  simp only [map_mul,conj_ofReal,conj_I,mul_neg] at t
  simp only [zero_add,t]
  apply Complex.ext <;> simp [k]
abbrev EntireOddSymmetry := @exercise_7_3_5_a

theorem exercise_7_3_5_b (d : Differentiable ℂ f) (h : ∀ x : ℝ, (f x).im = 0)
    (k : ∀ y : ℝ, (f (y*I)).im = 0) : ∀ z, f z = f (-z) := by
  apply congrFun (entireByLine d (g := fun z => f (-z)) (by fun_prop) 0 I I_ne_zero ?_)
  intro y
  simpa [conj_eq_iff_im.mpr (k y)] using (entireReal d h (y*I)).symm
abbrev EntireEvenSymmetry := @exercise_7_3_5_b

theorem exercise_7_3_6 (k : ContinuousOn u {z | 0 ≤ z.im}) (l : ContinuousOn v {z | 0 ≤ z.im})
    (h : Harmonic u {z | 0 < z.im}) (g : Harmonic v {z | 0 < z.im})
    (e : ∀ z : ℂ, z.im = 0 → u z = v z) {M : ℝ}
    (b : ∀ z : ℂ, 0 < z.im → |u z-v z| ≤ M) : EqOn u v {z | 0 ≤ z.im} := by
  have T := theorem_7_3_3 isOpen_univ (mapsTo_univ _ _)
    ((k.sub l).mono inter_subset_right) ((h.sub g).mono inter_subset_right)
    (fun z _ t => sub_eq_zero.mpr (e z t))
  have j : 0 ≤ M := (abs_nonneg _).trans (b I (by simp))
  have a (z : ℂ) : 0 ≤ OddMirror (u-v) z + M := by
    rcases lt_trichotomy z.im 0 with r | r | r
    · have y := (abs_le.mp (b (conj z) (by simpa))).2
      simp [OddMirror,p186_l18,r.not_ge] <;> linarith
    · simp [OddMirror,p186_l18,r,e z r,j]
    have y := (abs_le.mp (b z r)).1
    simp [OddMirror,p186_l18,r.le] <;> linarith
  intro z hz
  have y := exercise_7_1_9 (T.1.add (hc M)) a z
  simpa [OddMirror,p186_l18,show 0 ≤ z.im from hz,e 0 (by simp),sub_eq_zero] using y
abbrev BoundedHalfPlaneUniqueness := @exercise_7_3_6

theorem exercise_7_3_11 (d : Differentiable ℂ f)
    (h : ∀ y : ℝ, (f (y*I)).re = 0) (k : ∀ y : ℝ, (f (1+y*I)).re = 0) :
    ∀ z, f (z+2) = f z := by
  have L (a : ℝ) (b : ∀ y : ℝ, (f (a+y*I)).re = 0) (z : ℂ) :
      f (2*a-conj z) = -conj (f z) := by
    let G := fun w : ℂ => I*f (a+w*I)
    have t := entireReal (f := G) (by unfold G; fun_prop)
      (fun y => by simp [G,b]) ((z-a)/I)
    have e : (a:ℂ)+conj ((z-a)/I)*I = 2*a-conj z := by
      rw [map_div₀,map_sub,conj_ofReal,conj_I]; field_simp; ring
    simp only [G,e,div_mul_cancel₀ _ I_ne_zero,add_sub_cancel,map_mul,conj_I] at t
    apply mul_left_cancel₀ I_ne_zero
    rw [t]; ring
  intro z
  have t := L 1 (by simpa using k) (2*(0:ℝ)-conj z)
  rw [L 0 (by simpa using h)] at t
  simpa [add_comm] using t
abbrev ParallelMirrorsPeriod := @exercise_7_3_11

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07

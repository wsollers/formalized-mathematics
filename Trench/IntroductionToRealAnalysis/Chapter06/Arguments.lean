import Trench.IntroductionToRealAnalysis.Chapter06.Turns
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Function Filter Real Matrix Metric
open scoped Topology
open Chapter05 (E)
open Lebl.BasicAnalysis2.Chapter08 (coord axis sameAngle polarLength normSquarePlane)
variable {G : E 2 → E 2} {T : Set (E 2)} {x : E 2}

theorem p419_l43 (o : IsOpen T) (p : ∀ z ∈ T, 0 < z 0)
    (u : ∀ z ∈ T, ∀ w ∈ T, z 0 = w 0 → ∀ k : ℤ, k ≠ 0 → z 1-w 1 ≠ 2*π*k) :
    Regular polar T := by
  refine ⟨o,?_,(Lebl.BasicAnalysis2.Chapter08.exercise_8_5_8_a 1).contDiffOn,fun z h => ?_⟩
  · intro z a w b e
    obtain ⟨v,r⟩ := sameAngle (p z a) (p w b) e
    obtain ⟨k,h⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp r
    have l : k = 0 := Classical.byContradiction fun d => u z a w b v k d h
    exact samePair v (sub_eq_zero.mp (by simpa [l] using h))
  · rw [(exercise_6_2_14_a z).2]; exact (p z h).ne'

def p420_l16 (G : E 2 → E 2) (T : Set (E 2)) :=
  p419_l32 polar G T ∧ ∀ z ∈ T, 0 < G z 0
abbrev ArgChart := p420_l16

theorem p420_l77 : (∃ G, ArgChart G T) ↔
    ∃ S, Regular polar S ∧ (∀ z ∈ S, 0 < z 0) ∧ polar '' S = T := by
  constructor
  · rintro ⟨G,⟨S,h,rfl,l⟩,p⟩
    exact ⟨S,h,fun z m => by simpa [l m] using p _ (mem_image_of_mem polar m),rfl⟩
  · rintro ⟨S,h,p,rfl⟩
    have l := h.2.1.leftInvOn_invFunOn
    refine ⟨_,⟨S,h,rfl,l⟩,?_⟩; rintro _ ⟨z,m,rfl⟩; rw [l m]; exact p z m

lemma argProperties (h : ArgChart G T) :
    Regular G T ∧ ∀ z ∈ T, polar (G z) = z ∧ G z 0 = ‖z‖ ∧ 0 < ‖z‖ := by
  obtain ⟨⟨S,r,rfl,l⟩,p⟩ := h
  refine ⟨(theorem_6_3_3 r l).1,?_⟩
  rintro _ ⟨z,m,rfl⟩
  have a := p _ (mem_image_of_mem polar m); rw [l m] at a
  have k : ‖polar z‖ = z 0 := (polarLength z).trans (abs_of_pos a)
  rw [l m,k]; exact ⟨rfl,rfl,a⟩

def angularMatrix (x : E 2) : Mat 2 2 :=
  !![x 0/‖x‖,x 1/‖x‖;-x 1/‖x‖^2,x 0/‖x‖^2]

theorem p420_l39 (h : ArgChart G T) (m : x ∈ T) :
    HasFDerivAt G (act (angularMatrix x)) x := by
  have r := (argProperties h).1
  have q := (argProperties h).2 x m
  obtain ⟨⟨S,s,rfl,l⟩,p⟩ := h
  obtain ⟨z,k,rfl⟩ := m
  have t := p _ (mem_image_of_mem polar k); rw [l k] at t
  have e := (theorem_6_3_3 s l).2 z k
  rw [valueOfDerivative (exercise_6_2_14_a z).1] at e
  have a : angularMatrix (polar z) = D G (polar z) := by
    rw [e]; symm; apply Matrix.inv_eq_right_inv
    have w : ‖polar z‖ = z 0 := (polarLength z).trans (abs_of_pos t)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [angularMatrix,w,mul_apply,Fin.sum_univ_two,one_apply,polar,
        show ‖(!₂[z 0*cos (z 1),z 0*sin (z 1)] : E 2)‖ = z 0 from w] <;>
      field_simp <;> nlinarith [sin_sq_add_cos_sq (z 1)]
  rw [a]; exact error_iff.mp (p392_l73 ((r.2.2.1.contDiffAt
    (r.1.mem_nhds (mem_image_of_mem polar k))).differentiableAt one_ne_zero))

theorem exercise_6_3_14_a (h : ArgChart G T) (m : x ∈ T) :
    ¬IsLocalExtr (fun z => G z 1) x := by
  intro e
  have a := e.hasFDerivAt_eq_zero ((coord 1).hasFDerivAt.comp x (p420_l39 h m))
  have b := congrArg (fun L : E 2 →L[ℝ] ℝ => L !₂[-x 1,x 0]) a
  change act (angularMatrix x) !₂[-x 1,x 0] 1 = 0 at b
  have p := ((argProperties h).2 x m).2.2
  simp [theorem_6_1_7_a,angularMatrix,Fin.sum_univ_two] at b
  field_simp at b; nlinarith [normSquarePlane x]

lemma constantTurn {α : Type*} [TopologicalSpace α] {S : Set α}
    (s : IsPreconnected S) {f : α → ℝ} (c : ContinuousOn f S)
    (p : ∀ y ∈ S, ∃ k : ℤ, f y = 2*π*k) {a b : α} (ha : a ∈ S) (hb : b ∈ S) :
    f a = f b := by
  suffices l : ∀ u ∈ S, ∀ v ∈ S, ¬ f u < f v from le_antisymm
    (not_lt.mp (l b hb a ha)) (not_lt.mp (l a ha b hb))
  intro u m v n e
  obtain ⟨j,r⟩ := p u m
  obtain ⟨k,t⟩ := p v n
  have z : (j:ℝ) < k := by nlinarith [pi_pos]
  have w : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by
    have : j < k := by exact_mod_cast z
    omega)
  obtain ⟨x,hx,h⟩ := s.intermediate_value m n c
    (show f u+π ∈ Icc (f u) (f v) from ⟨by linarith [pi_pos],by nlinarith [pi_pos]⟩)
  obtain ⟨i,d⟩ := p x hx
  have eq : (2:ℝ)*i = 2*j+1 := mul_left_cancel₀ pi_pos.ne' (by linarith)
  have bad : 2*i = 2*j+1 := by exact_mod_cast eq
  omega

theorem p420_l80 {H : E 2 → E 2} (h : ArgChart G T) (k : ArgChart H T)
    (c : IsPreconnected T) (m : x ∈ T) :
    (0:E 2) ∉ T ∧ ∃ j : ℤ, ∀ y ∈ T, G y 1-H y 1 = 2*π*j := by
  obtain ⟨r,p⟩ := argProperties h
  obtain ⟨s,q⟩ := argProperties k
  have d (y) (hy : y ∈ T) : ∃ j : ℤ, G y 1-H y 1 = 2*π*j :=
    Angle.angle_eq_iff_two_pi_dvd_sub.mp (sameAngle (h.2 _ hy) (k.2 _ hy)
      ((p y hy).1.trans (q y hy).1.symm)).2
  obtain ⟨j,a⟩ := d x m
  exact ⟨fun e => by simpa using (p 0 e).2.2,j,fun y hy =>
    (constantTurn c (((coord 1).continuous.comp_continuousOn r.2.2.1.continuousOn).sub
      ((coord 1).continuous.comp_continuousOn s.2.2.1.continuousOn)) d hy m).trans a⟩

theorem exercise_6_3_14_b (h : ArgChart G T) {a : ℝ} (s : segment ℝ x (a • x) ⊆ T) :
    G (a • x) 1 = G x 1 := by
  obtain ⟨r,p⟩ := argProperties h
  have m := s (left_mem_segment ℝ x (a • x))
  have c := ((coord 1).continuous.comp_continuousOn (r.2.2.1.continuousOn.mono s))
  have e : G (a • x) 1-G x 1 = G x 1-G x 1 := by
    apply constantTurn (convex_segment x (a • x)).isPreconnected
      (c.sub continuousOn_const) _ (right_mem_segment _ _ _) (left_mem_segment _ _ _)
    intro y hy
    have b := p y (s hy)
    obtain ⟨i,j,hi,hj,ij,rfl⟩ := hy
    rw [smul_smul,← add_smul] at b ⊢
    have pos : 0 < i+j*a := by
      by_contra! f
      have z : (0:E 2) ∈ segment ℝ x (a • x) := by
        have ax : a ≤ 0 := by
          by_contra! ax
          have y0 : (i+j*a) • x ≠ 0 := norm_pos_iff.mp b.2.2
          simp only [ne_eq,smul_eq_zero,not_or] at y0
          exact y0.1 (le_antisymm f (add_nonneg hi (mul_nonneg hj ax.le)))
        refine ⟨-a/(1-a),1/(1-a),div_nonneg (by linarith) (by linarith),
          div_nonneg one_pos.le (by linarith),by rw [← add_div]; exact div_eq_of_eq_mul (by linarith) (by ring),?_⟩
        rw [smul_smul,← add_smul,show -a/(1-a)+1/(1-a)*a=0 by ring,zero_smul]
      simpa using (p 0 (s z)).2.2
    have w : polar !₂[(i+j*a)*G x 0,G x 1] = (i+j*a) • x := by
      conv_rhs => rhs; rw [← (p x m).1]
      ext k; fin_cases k <;> simp [polar] <;> ring
    exact Angle.angle_eq_iff_two_pi_dvd_sub.mp (sameAngle
      (h.2 _ (s (by rw [add_smul,← smul_smul]; exact ⟨i,j,hi,hj,ij,rfl⟩)))
      (mul_pos pos (h.2 x m)) (b.1.trans w.symm)).2
  linarith

theorem exercise_6_3_14_c (h : ArgChart G T) {a b : ℝ} (pa : 0 < a) (ab : a ≤ b) :
    ¬{z : E 2 | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ⊆ T := by
  intro s
  let P := fun t : ℝ => polar !₂[a,t]
  have m (t) : P t ∈ T := by
    have l : ‖P t‖ = a := (polarLength !₂[a,t]).trans (abs_of_pos pa)
    exact s ⟨l.ge,l.le.trans ab⟩
  have d : Continuous P := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun t => (P t).ofLp)
    apply continuous_pi
    intro i; fin_cases i <;> simp [P,polar] <;> fun_prop
  have c : Continuous (fun t => G (P t) 1) :=
    (coord 1).continuous.comp ((argProperties h).1.2.2.1.continuousOn.comp_continuous d m)
  have e (t : ℝ) (_ : t ∈ univ) : ∃ k : ℤ, G (P t) 1-t = 2*π*k :=
    Angle.angle_eq_iff_two_pi_dvd_sub.mp (sameAngle (h.2 _ (m t)) (w := !₂[a,t]) pa
      ((argProperties h).2 _ (m t)).1).2
  have q := constantTurn isPreconnected_univ (c.sub continuous_id).continuousOn e
    (mem_univ (2*π)) (mem_univ 0)
  have l : P (2*π) = P 0 := by ext i; fin_cases i <;> simp [P,polar]
  simp only [Pi.sub_apply,id_eq,l] at q; linarith [pi_pos]

theorem exercise_6_3_14_d (h : ArgChart G T) : T ∉ 𝓝[≠] (0:E 2) := by
  intro t
  obtain ⟨r,p,b⟩ := Metric.mem_nhdsWithin_iff.mp t
  apply exercise_6_3_14_c h (half_pos p) le_rfl
  exact fun z hz => b ⟨by rw [mem_ball,dist_zero_right]; linarith [hz.2],
    norm_pos_iff.mp ((half_pos p).trans_le hz.1)⟩

abbrev RegularPolarRestriction := @p419_l43 -- 419:43-420:16
abbrev ArgumentChart := @p420_l16 -- 420:16-39
abbrev ArgumentDomainCriterion := @p420_l77 -- 420:77-81
abbrev NormAndAngleDifferentials := @p420_l39 -- 420:39-76
abbrev NoAngularExtrema := @exercise_6_3_14_a -- 425:85-88
abbrev ConstantTurnDifferenceOnConnectedSets := @p420_l80 -- 420:80-84
abbrev ArgumentConstantOnRadialSegments := @exercise_6_3_14_b -- 425:89-91
abbrev CompleteCircleObstructsArgument := @exercise_6_3_14_c -- 425:92-101
abbrev NoPuncturedBallChart := @exercise_6_3_14_d -- 426:3-5

end Trench.IntroductionToRealAnalysis.Chapter06

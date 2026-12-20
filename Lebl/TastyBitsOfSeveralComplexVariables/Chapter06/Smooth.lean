import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Dimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Filter Set Metric Chapter01
open scoped Topology ContDiff

theorem example_6_8_7 (g : ℝ → ℝ) (flat : ∀ t, 0 ≤ t → (g t = 0 ↔ t ≤ 1)) :
    let M := {x : ℂ × ℂ | x.2.im = g (‖x.1‖ ^ 2 + x.2.re ^ 2)}
    ∀ U ∈ 𝓝 ((0:ℂ),1), IsOpen U → ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      (0,(s:ℂ)) ∈ U ∧ (∀ᶠ z in 𝓝 (0:ℂ), (z,(s:ℂ)) ∈ M) ∧
      ¬ ∃ Y, Subvariety U Y ∧ Y ⊆ M ∧ ∀ᶠ z in 𝓝 (0:ℂ), (z,(s:ℂ)) ∈ Y := by
  intro M U u _
  obtain ⟨r,h,b⟩ := Metric.mem_nhds_iff.mp u
  have c : ContinuousAt (fun s : ℝ => 1 - s^2) 1 := by fun_prop
  obtain ⟨s,j,a,v,w⟩ := ((eventually_mem_nhdsWithin (s := Iio (1:ℝ)) (a := 1)).and
    (((eventually_gt_nhds (show 0 < (1:ℝ) from one_pos)).and
     ((eventually_mem_set.mpr (ball_mem_nhds (1:ℝ) h)).and
      (c.eventually (gt_mem_nhds (show (1:ℝ)-1^2 < (r/2)^2 by nlinarith))))).filter_mono nhdsWithin_le_nhds)).exists
  have lt : s < 1 := j
  let L (z : ℂ) := (z,(s:ℂ))
  have l : MapsTo L (ball 0 r) U := by
    intro z hz
    apply b
    rw [mem_ball,Prod.dist_eq]
    exact max_lt hz (by simpa [L,dist_eq_norm_sub,← Complex.ofReal_one,← Complex.ofReal_sub] using mem_ball.mp v)
  have m (z : ℂ) : L z ∈ M ↔ ‖z‖^2 + s^2 ≤ 1 := by
    simpa [M,L,eq_comm] using flat (‖z‖^2 + s^2) (by positivity)
  refine ⟨s,a,lt,l (mem_ball_self h),?_,?_⟩
  · have t : ContinuousAt (fun z : ℂ => ‖z‖^2+s^2) 0 := by fun_prop
    filter_upwards [t.eventually (gt_mem_nhds (show ‖(0:ℂ)‖^2+s^2 < 1 by
      simp [abs_of_pos a,lt]))] with z hz using (m z).mpr hz.le
  · rintro ⟨Y,t,q,e⟩
    obtain ⟨W,k,o,y⟩ := _root_.mem_nhds_iff.mp (inter_mem e (ball_mem_nhds (0:ℂ) h))
    have all := exercise_6_5_5 ⟨isOpen_ball,isConnected_ball h⟩
      (show DifferentiableOn ℂ L (ball 0 r) by unfold L; fun_prop) l t o ⟨0,y⟩
      (fun _ i => (k i).2) (fun _ i => (k i).1)
    have bad := (m (↑(r/2) : ℂ)).mp (q (all (by
      simp [mem_ball,abs_of_pos h,abs_of_pos (half_pos h),half_lt_self h])))
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos h)] at bad
    linarith
abbrev NoFixedSmoothExtension := example_6_8_7

def flatten (z : ℂ) := Real.smoothTransition (‖z‖ ^ 2 - 1) * ‖z‖ ^ 2

lemma smooth_flatten : ContDiff ℝ ∞ flatten :=
  (Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℂ).sub contDiff_const)).mul (contDiff_norm_sq ℂ)

lemma norm_square_noncritical (x : ℂ) (m : x ≠ 0) :
    fderiv ℝ (fun y : ℂ => ‖y‖ ^ 2) x ≠ 0 := by
  intro t
  have a := DFunLike.congr_fun t x
  rw [fderiv_norm_sq_apply] at a
  simp [real_inner_self_eq_norm_sq,m] at a

theorem exercise_6_8_7 :
    ∃ ρ : Space 2 → ℝ, ContDiff ℝ ∞ ρ ∧ IsCompact {x | ρ x = 0} ∧
      (∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0) ∧
      ∃ X : Set (Space 2), Subvariety univ X ∧ GraphAt X ![0,2] 1 ∧
        ∀ᶠ x in 𝓝 (![0,2] : Space 2), x ∈ X → ρ x = 0 := by
  let ρ (x : Space 2) := flatten (x 0) + ‖x 1‖ ^ 2 - 4
  have d : ContDiff ℝ ∞ ρ := ((smooth_flatten.comp (by fun_prop :
    ContDiff ℝ ∞ (fun x : Space 2 => x 0))).add
    ((by fun_prop : ContDiff ℝ ∞ (fun x : Space 2 => x 1)).norm_sq ℂ)).sub contDiff_const
  have large (z : ℂ) (a : 2 ≤ ‖z‖ ^ 2) : flatten z = ‖z‖ ^ 2 := by
    rw [flatten,Real.smoothTransition.one_of_one_le (by linarith),one_mul]
  have bound (z : ℂ) : 0 ≤ flatten z ∧ flatten z ≤ ‖z‖ ^ 2 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _),
     mul_le_of_le_one_left (sq_nonneg _) (Real.smoothTransition.le_one _)⟩
  refine ⟨ρ,d,?_,?_,?_⟩
  · refine (isCompact_closedBall (0 : Space 2) 2).of_isClosed_subset
      (isClosed_eq d.continuous continuous_const) ?_
    intro x h
    change flatten (x 0) + ‖x 1‖^2 - 4 = 0 at h
    rw [mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro i; fin_cases i
    · change ‖x 0‖ ≤ 2
      by_cases a : 2 ≤ ‖x 0‖ ^ 2
      · rw [large _ a] at h; nlinarith [sq_nonneg ‖x 1‖]
      · nlinarith
    · change ‖x 1‖ ≤ 2
      nlinarith [(bound (x 0)).1]
  · intro x h e
    have along (L : ℂ → Space 2) (c : Differentiable ℝ L) (z) (r : L z = x) :
        fderiv ℝ (ρ ∘ L) z = 0 := by
      rw [fderiv_comp _ ((d.differentiable (by simp)) _) (c _),r,e]; simp
    by_cases m : x 1 = 0
    · have t : 2 < ‖x 0‖ ^ 2 := by
        simp [ρ,m] at h; linarith [(bound (x 0)).2]
      let L (z : ℂ) : Space 2 := ![z,x 1]
      have k := along L (differentiable_pi.mpr fun i => by fin_cases i <;> simp [L] <;> fun_prop)
        (x 0) (by funext i; fin_cases i <;> rfl)
      have eq : ρ ∘ L =ᶠ[𝓝 (x 0)] fun z => (‖z‖^2 + ‖x 1‖^2) - 4 := by
        filter_upwards [((continuous_norm.pow 2).continuousAt.eventually (lt_mem_nhds t))]
          with z hz
        simp [ρ,L,large _ hz.le]
      rw [eq.fderiv_eq,fderiv_sub_const,fderiv_add_const] at k
      exact norm_square_noncritical _ (by intro u; norm_num [u] at t) k
    · let L (z : ℂ) : Space 2 := ![x 0,z]
      have k := along L (differentiable_pi.mpr fun i => by fin_cases i <;> simp [L] <;> fun_prop)
        (x 1) (by funext i; fin_cases i <;> rfl)
      change fderiv ℝ (fun z => flatten (x 0) + ‖z‖^2 - 4) (x 1) = 0 at k
      rw [fderiv_sub_const,fderiv_const_add] at k
      exact norm_square_noncritical _ m k
  · let X := {x : Space 2 | x 1 = 2}
    let i : Fin 1 ↪ Fin 2 := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩
    let G (z : Space 1) : Space 2 := ![z 0,2]
    have a : Differentiable ℂ G := differentiable_pi.mpr fun j => by
      fin_cases j <;> simp [G] <;> fun_prop
    refine ⟨X,single_eqn isOpen_univ (subset_univ _) (fun x => x 1 - 2)
      (by fun_prop) (fun _ _ => sub_eq_zero.symm),
      ⟨rfl,i,G,Eventually.of_forall (fun _ => ⟨a _,rfl,?_⟩),Eventually.of_forall ?_⟩,?_⟩
    · funext j; fin_cases j; rfl
    · intro z hz; funext j; fin_cases j
      · rfl
      · exact Eq.symm hz
    · have b : Continuous (fun x : Space 2 => ‖x 0‖ ^ 2) := by fun_prop
      filter_upwards [b.continuousAt.eventually (gt_mem_nhds
        (show ‖(![0,2] : Space 2) 0‖ ^ 2 < 1 by simp))] with z hz
      intro m
      norm_num [ρ,flatten,show z 1 = 2 from m,Real.smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr hz.le)]
abbrev SmoothCompactWithComplexLineGerm := exercise_6_8_7

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

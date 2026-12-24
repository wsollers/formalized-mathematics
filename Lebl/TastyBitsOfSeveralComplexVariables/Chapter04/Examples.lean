import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Affine
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.BallExhaustion

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Set Metric Filter Function Complex
open scoped Topology ContDiff

theorem example_4_5_1 :
    (∀ z : ℂ, (![z,0] : Space 2) ∈ puncture ↔ z ≠ 0) ∧
    DifferentiableOn ℂ (fun z : ℂ => z⁻¹) {0}ᶜ ∧
    ¬ ∃ F : Space 2 → ℂ, DifferentiableOn ℂ F puncture ∧ ∀ z ≠ 0, F ![z,0] = z⁻¹ := by
  have e (z : ℂ) : (![z,0] : Space 2) ∈ puncture ↔ z ≠ 0 := by
    simp [puncture,funext_iff,Fin.forall_fin_two]
  refine ⟨e,p136_l17.1,?_⟩
  rintro ⟨F,d,h⟩
  obtain ⟨G,r,t⟩ := puncture_patch.2.2.2.2 _ d
  have a : Differentiable ℂ (fun z : ℂ => (![z,0] : Space 2)) := by
    apply differentiable_pi.mpr
    intro i; fin_cases i <;> simp <;> fun_prop
  exact p136_l17.2.2 ⟨_,(differentiableOn_univ.mp r).comp a,fun z hz =>
    (t ((e z).mpr hz)).trans (h z hz)⟩
abbrev PuncturedAxisCannotExtend := example_4_5_1

def shiftedBall := {x : Space 2 | ‖x 0‖^2 + ‖x 1 - 1‖^2 < 4}

theorem example_4_5_2 :
    (∀ z : ℂ, (![z,0] : Space 2) ∈ shiftedBall ↔ z ∈ ball 0 (Real.sqrt 3)) ∧
    ∃ x ∈ shiftedBall, x 0 ∉ ball 0 (Real.sqrt 3) := by
  constructor
  · intro z
    simp only [shiftedBall,mem_setOf_eq,Matrix.cons_val_zero,Matrix.cons_val_one,zero_sub,
      norm_neg,norm_one,mem_ball_zero_iff,Real.lt_sqrt (norm_nonneg _)]
    constructor <;> intro h <;> linarith
  refine ⟨![((7/4:ℝ) : ℂ),1],?_,?_⟩
  · norm_num [shiftedBall]
  simp only [mem_ball_zero_iff,not_lt,Matrix.cons_val_zero,norm_real,Real.norm_eq_abs]
  rw [abs_of_pos (by norm_num)]
  exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
abbrev ShiftedBallSectionAndProjection := example_4_5_2

/-- Page 146, line 36. Identify the ball in Example 4.5.2 with
the Euclidean ball of radius two before applying Exercise 4.4.17. -/
theorem p146_l36 : ∃ o : IsOpen shiftedBall, Subsingleton (Dolbeault o 0 1) := by
  have same : shiftedBall = EuclideanBall (![0,1] : Space 2) 2 := by
    ext z
    simp only [shiftedBall,EuclideanBall,p014_l09,p013_l45,mem_setOf_eq,Fin.sum_univ_two,
      Pi.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_one,sub_zero,
      Real.sqrt_lt' (show (0:ℝ) < 2 by norm_num)]
    norm_num
  rw [same]
  exact exercise_4_4_17 _ (by norm_num) 0 le_rfl
abbrev FirstVanishingOnShiftedBall := p146_l36

theorem exercise_4_5_1 {f : ℂ → ℂ} (h : DifferentiableOn ℂ f (ball 0 (Real.sqrt 3))) :
    DifferentiableOn ℂ (fun x : Space 2 => f (3*x 0 / (3+x 1))) shiftedBall ∧
    ∀ z : ℂ, f (3 * (![z,0] : Space 2) 0 / (3 + (![z,0] : Space 2) 1)) = f z := by
  have bound (x) (hx : x ∈ shiftedBall) : ‖3*x 0‖^2 < 3 * ‖3+x 1‖^2 := by
    change ‖x 0‖^2 + ‖x 1 - 1‖^2 < 4 at hx
    simp only [← normSq_eq_norm_sq,normSq_apply,mul_re,mul_im,sub_re,sub_im,
      add_re,add_im,one_re,one_im] at hx ⊢
    norm_num
    nlinarith [sq_nonneg (x 1).re,sq_nonneg (x 1).im]
  have ne (x) (hx : x ∈ shiftedBall) : 3 + x 1 ≠ 0 := by
    intro t
    have a := bound x hx
    rw [t,norm_zero] at a
    nlinarith [sq_nonneg ‖3*x 0‖]
  have d : DifferentiableOn ℂ (fun x : Space 2 => 3*x 0 / (3+x 1)) shiftedBall := by
    simp only [div_eq_mul_inv]
    apply DifferentiableOn.mul (by fun_prop)
    exact DifferentiableOn.inv (by fun_prop) ne
  refine ⟨h.comp d ?_,fun z => by simp⟩
  intro x hx
  dsimp only
  rw [mem_ball_zero_iff,Real.lt_sqrt (norm_nonneg _),norm_div,div_pow]
  exact (div_lt_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (ne x hx)))).mpr (bound x hx)
abbrev ShiftedBallRationalRetraction := @exercise_4_5_1

theorem exercise_4_5_2 :
    Chapter00.p006_l08 puncture ∧ ¬ Subsingleton (Dolbeault puncture_domain.1 0 1) ∧
    (∀ z : ℂ, (![z,1] : Space 2) ∈ puncture) ∧
    ∀ f : ℂ → ℂ, Differentiable ℂ f →
      ∃ F : Space 2 → ℂ, DifferentiableOn ℂ F puncture ∧ ∀ z, F ![z,1] = f z := by
  refine ⟨puncture_domain,example_4_4_3,fun z => ⟨mem_univ _,fun e => ?_⟩,fun f h =>
    ⟨fun z => f (z 0),h.differentiableOn.comp (by fun_prop) (fun _ _ => mem_univ _),
      fun z => rfl⟩⟩
  have t := congrFun (show (![z,1] : Space 2) = 0 from e) 1
  simp at t
abbrev OffCenterAxisAlwaysExtends := exercise_4_5_2

theorem exercise_4_5_3 {f g h : ℂ → ℂ} (a : Differentiable ℂ f) (b : Differentiable ℂ g)
    (c : Differentiable ℂ h) (l : f 0 = 0) (m : g 0 = 0) (p : h 0 = 0)
    (r : deriv f 0 = 0) (s : deriv g 0 = 0) (t : deriv h 0 = 0) :
    ∃ F : Space 2 → ℂ, Differentiable ℂ F ∧ ∀ z : ℂ,
      F ![0,z] = f z ∧ F ![z,0] = g z ∧ F ![z,z] = h z := by
  let v := h - f - g
  have v0 : v 0 = 0 := by simp [v,l,m,p]
  have dv : Differentiable ℂ v := (c.sub a).sub b
  have w0 : dslope v 0 0 = 0 := by
    rw [dslope_same,show v = h - f - g from rfl,deriv_sub ((c.sub a) 0) (b 0),
      deriv_sub (c 0) (a 0),r,s,t]; simp
  have smooth {u : ℂ → ℂ} (d : Differentiable ℂ u) : Differentiable ℂ (dslope u 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr d.differentiableOn)
  let j := dslope (dslope v 0) 0
  have dj : Differentiable ℂ j := smooth (smooth dv)
  refine ⟨fun x => f (x 1) + g (x 0) + x 0 * x 1 * j (x 0),by fun_prop,fun z => ?_⟩
  have z₁ : z * j z = dslope v 0 z := by simpa [j] using sub_smul_dslope_of_zero w0 z
  have z₂ : z * dslope v 0 z = v z := by simpa using sub_smul_dslope_of_zero v0 z
  simp [l,m,mul_assoc,z₁,z₂,v] <;> ring
abbrev ThreeLinesBySecondDividedDifference := @exercise_4_5_3

theorem p147_l10 :
    ¬ ∃ F : Space 2 → ℂ, Differentiable ℂ F ∧ ∀ z : ℂ,
      F ![0,z] = 0 ∧ F ![z,0] = 0 ∧ F ![z,z] = z := by
  rintro ⟨F,d,h⟩
  let u : Space 2 := ![1,0]
  let v : Space 2 := ![0,1]
  have e (a : Space 2) :
      deriv (fun z : ℂ => F (z • a)) 0 = fderiv ℂ F 0 a := by
    have w := (d ((0:ℂ) • a)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' (0:ℂ)).smul_const a)
    simpa [comp_def] using w.deriv
  have m (z : ℂ) : z • u = ![z,0] := by funext i; fin_cases i <;> simp [u]
  have l (z : ℂ) : z • v = ![0,z] := by funext i; fin_cases i <;> simp [v]
  have p (z : ℂ) : z • (u+v) = ![z,z] := by funext i; fin_cases i <;> simp [u,v]
  have a := e (u+v)
  rw [map_add,← e,← e] at a
  simp only [m,l,p,fun z => (h z).1,fun z => (h z).2.1,fun z => (h z).2.2] at a
  simp at a
abbrev MatchingValuesDoNotMatchJets := p147_l10

theorem exercise_4_4_23 :
    ∃ A B C : Set (Space 2), ∃ a : Chapter00.p006_l08 A, ∃ b : Chapter00.p006_l08 B,
      ∃ c : Chapter00.p006_l08 C, A ⊂ B ∧ B ⊂ C ∧ Subsingleton (Dolbeault a.1 0 1) ∧
        ¬ Subsingleton (Dolbeault b.1 0 1) ∧ Subsingleton (Dolbeault c.1 0 1) := by
  let a : Space 2 := ![2,0]
  let r : Radius 2 := ⟨fun _ => 1,fun _ => one_pos⟩
  let A := definition_1_1_1 a r
  have h := (exercise_2_1_3 a r).1
  refine ⟨A,puncture,univ,h,puncture_domain,⟨isOpen_univ,isConnected_univ⟩,
    ⟨fun z hz => ⟨mem_univ _,?_⟩,?_⟩,⟨subset_univ _,fun i => (i (mem_univ 0)).2 rfl⟩,
    (first_iff _).mpr (theorem_4_4_5_one (ordinary _ _)),example_4_4_3,
    (first_iff _).mpr (theorem_4_4_5_one (p141_l06 0))⟩
  · intro e
    have t := hz 0
    norm_num [show z = 0 from e,r,a,mem_ball] at t
  intro b
  have t := b ((example_4_5_1.1 (-1)).mpr (by norm_num)) 0
  norm_num [r,a,mem_ball,dist_eq_norm] at t
abbrev NonmonotoneFirstCohomology := exercise_4_4_23

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04

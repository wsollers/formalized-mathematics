import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Boundary

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Filter Metric MeasureTheory Bornology Chapter02 Chapter03
open scoped Real
open scoped Topology ComplexConjugate ENNReal

def crackedDisc := ball (0:ℂ) 2 \ sphere 0 1

lemma circleJordan {r : ℝ} (h : 0 < r) : JordanTrace (sphere 0 r) :=
  ⟨_,_,_,(p056_l47 0 h).1,(p056_l47 0 h).2.1⟩

lemma crackClosure : closure crackedDisc = closedBall (0:ℂ) 2 := by
  have e : ball (0:ℂ) 1 ⊆ crackedDisc := fun z hz =>
    ⟨ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hz,(mem_ball.mp hz).ne⟩
  have g : ball (0:ℂ) 2 ⊆ closure crackedDisc := by
    intro z hz
    by_cases k : z ∈ sphere (0:ℂ) 1
    · exact closure_mono e (by rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall k)
    · exact subset_closure ⟨hz,k⟩
  exact Subset.antisymm (closure_mono (show crackedDisc ⊆ ball (0:ℂ) 2 from sdiff_subset)
    |>.trans closure_ball_subset_closedBall) (by
      rw [← closure_ball _ (by norm_num : (2:ℝ) ≠ 0)]
      exact closure_minimal g isClosed_closure)

theorem exercise_4_7_6_hint : IsOpen crackedDisc ∧ IsBounded crackedDisc ∧
    frontier crackedDisc = sphere 0 2 ∪ sphere 0 1 ∧ Framed crackedDisc ∧
    ¬ frontier crackedDisc ⊆ closure (closure crackedDisc)ᶜ := by
  classical
  have o : IsOpen crackedDisc := isOpen_ball.sdiff isClosed_sphere
  have h : frontier crackedDisc = sphere 0 2 ∪ sphere 0 1 := by
    rw [frontier,o.interior_eq,crackClosure]
    ext z
    simp only [crackedDisc,Set.mem_sdiff,mem_closedBall,mem_ball,mem_sphere,mem_union]
    constructor
    · rintro ⟨l,n⟩
      rcases l.eq_or_lt with e|e
      · exact .inl e
      · exact .inr (by_contra fun k => n ⟨e,k⟩)
    · rintro (e|e) <;> rw [e] <;> norm_num
  refine ⟨o,isBounded_ball.subset sdiff_subset,h,?_,?_⟩
  · have j : Disjoint (sphere (0:ℂ) 2) (sphere 0 1) := by
      rw [disjoint_left]
      intro z a b
      linarith [mem_sphere.mp a,mem_sphere.mp b]
    refine ⟨{sphere 0 2,sphere 0 1},?_,?_,by simpa using h⟩
    · simp [circleJordan one_pos,circleJordan (by norm_num : (0:ℝ) < 2)]
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro _ (rfl|rfl) _ (rfl|rfl) e
      · exact (e rfl).elim
      · exact j
      · exact j.symm
      · exact (e rfl).elim
  · intro k
    have t := k (show (1:ℂ) ∈ frontier crackedDisc by rw [h]; right; simp [mem_sphere])
    rw [crackClosure] at t
    exact (closure_minimal (compl_subset_compl.mpr ball_subset_closedBall)
      isOpen_ball.isClosed_compl t) (by norm_num [mem_ball])
abbrev TwoCircleCrack := exercise_4_7_6_hint

lemma conjugateCircle {r : ℝ} (h : 0 < r) :
    (∮ z in C(0,r), conj z) = (r:ℂ)^2*τ := by
  rw [circleIntegral.integral_congr (g := fun z => (r:ℂ)^2 * (z-0)⁻¹) h.le ?_,
    circleIntegral.integral_const_mul,circleIntegral.integral_sub_center_inv _ h.ne']
  · rfl
  · intro z hz
    have e : ‖z‖ = r := by simpa [mem_sphere] using hz
    have nz : z ≠ 0 := norm_pos_iff.mp (e.symm ▸ h)
    dsimp only
    rw [sub_zero,← e,← Complex.conj_mul',mul_inv_cancel_right₀ nz]

theorem exercise_4_7_6 :
    ContDiff ℝ 1 (conj : ℂ → ℂ) ∧
    ∀ e j : ℂ, (e = 1 ∨ e = -1) → (j = 1 ∨ j = -1) →
      e * (∮ z in C(0,2), conj z) + j * (∮ z in C(0,1), conj z) ≠
        2*I * (∫ w in crackedDisc, Dbar conj w) := by
  have a : volume crackedDisc = volume (ball (0:ℂ) 2) :=
    measure_sdiff_null' (measure_mono_null inter_subset_right (Measure.addHaar_sphere volume _ _))
  have e : (∫ w in crackedDisc, Dbar conj w) = (4:ℂ)*π := by
    simp_rw [fun z => (p032_l32 z).2.2.2.1]
    rw [setIntegral_const,Measure.real,a,Complex.volume_ball]
    norm_num [ENNReal.toReal_mul,ENNReal.toReal_pow,real_smul,NNReal.coe_real_pi]
  refine ⟨conjCLE.contDiff,fun x y hx hy => ?_⟩
  rw [conjugateCircle (by norm_num : (0:ℝ) < 2),conjugateCircle one_pos,e,
    show 2*I*(4*(π:ℂ)) = 4*τ by unfold τ; ring]
  push_cast
  intro t
  have q : (4*x+y-4)*τ = 0 := by linear_combination t
  have u := (mul_eq_zero.mp q).resolve_right tau_ne
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num at u
abbrev CrackViolatesGreen := exercise_4_7_6

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04

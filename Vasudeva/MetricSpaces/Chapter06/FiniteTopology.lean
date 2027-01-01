import Vasudeva.MetricSpaces.Chapter06.FiniteMetrics
import Vasudeva.MetricSpaces.Chapter02.Bases

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter06
open Set Metric Chapter02
variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

theorem proposition_6_2_4 [Fintype ι] (x : ∀ i, X i) {r : ℝ} (positive : 0 < r) :
    ball x r = univ.pi fun i => ball (x i) r :=
  ball_pi x positive
abbrev MaximumBallAsBox := @proposition_6_2_4

theorem corollary_6_2_5 [Fintype ι] (X : ι → Type*) [∀ i, MetricSpace (X i)] :
    definition_2_3_4 {U : Set (∀ i, X i) | ∃ x : ∀ i, X i, ∃ r > 0,
      U = univ.pi fun i => ball (x i) r} := by
  convert proposition_2_3_5 (∀ i, X i) using 1
  ext U
  simp only [mem_setOf_eq, definition_2_1_3]
  exact exists_congr fun x => exists_congr fun r =>
    and_congr_right fun positive => by rw [proposition_6_2_4 x positive]
abbrev EqualRadiusBoxBasis := @corollary_6_2_5

theorem proposition_6_2_6 [Finite ι] {G : ∀ i, Set (X i)} (opened : ∀ i, IsOpen (G i)) :
    IsOpen (univ.pi G) :=
  isOpen_set_pi (finite_univ) fun i _ => opened i
abbrev OpenFiniteBox := @proposition_6_2_6

theorem p211_l30 [Fintype ι] [Nonempty ι] (x : ∀ i, X i) (G : ∀ i, Set (X i))
    (r : ι → ℝ) (positive : ∀ i, 0 < r i) (fits : ∀ i, ball (x i) (r i) ⊆ G i) :
    let radius := Finset.univ.inf' Finset.univ_nonempty r
    0 < radius ∧ ball x radius ⊆ univ.pi G := by
  intro radius
  refine ⟨(Finset.lt_inf'_iff _).mpr fun i _ => positive i, fun y near i _ => fits i ?_⟩
  exact mem_ball.mpr ((dist_le_pi_dist y x i).trans_lt
    ((mem_ball.mp near).trans_le (Finset.inf'_le r (Finset.mem_univ i))))
abbrev CommonRadiusInsideFiniteBox := @p211_l30

theorem figure_6_1 {x : Y} {y : Z} {r s : ℝ} {G : Set Y} {H : Set Z}
    (left : ball x r ⊆ G) (right : ball y s ⊆ H) :
    ball (x,y) (min r s) ⊆ G ×ˢ H := by
  rw [← ball_prod_same]
  exact Set.prod_mono ((ball_subset_ball (min_le_left _ _)).trans left)
    ((ball_subset_ball (min_le_right _ _)).trans right)
abbrev InscribedCommonRadiusBall := @figure_6_1

abbrev definition_6_2_7_open (f : Y → Z) := IsOpenMap f
abbrev OpenMapping := @definition_6_2_7_open

abbrev definition_6_2_7_closed (f : Y → Z) := IsClosedMap f
abbrev ClosedMapping := @definition_6_2_7_closed

theorem proposition_6_2_8 (i : ι) :
    Continuous (p208_l27 (X := X) i) ∧ IsOpenMap (p208_l27 (X := X) i) :=
  ⟨continuous_apply i, isOpenMap_eval i⟩
abbrev ContinuousOpenProjection := @proposition_6_2_8

theorem p212_l01 (i : ι) {G : Set (X i)} (opened : IsOpen G) :
    IsOpen (p209_l40 i G) :=
  opened.preimage (continuous_apply i)
abbrev OpenCoordinateCylinder := @p212_l01

theorem p213_l01 [Fintype ι] (i : ι) (x : ∀ j, X j) {r : ℝ} (positive : 0 < r) :
    p208_l27 i '' ball x r = ball (x i) r := by
  classical
  ext y
  constructor
  · rintro ⟨z, near, rfl⟩
    exact (dist_pi_lt_iff positive).mp near i
  · intro near
    refine ⟨Function.update x i y, (dist_pi_lt_iff positive).mpr ?_, Function.update_self ..⟩
    intro j
    by_cases same : j = i
    · subst j
      simpa using (mem_ball.mp near)
    · simp [Function.update_of_ne same, positive]
abbrev ProjectionOfMaximumBall := @p213_l01

def upperBranch : Set (ℝ × ℝ) := {p | 1 ≤ p.1 * p.2 ∧ 0 < p.1}

theorem figure_6_2 :
    IsClosed upperBranch ∧ Prod.fst '' upperBranch = Ioi 0 := by
  have closedForm : upperBranch =
      {p : ℝ × ℝ | 1 ≤ p.1 * p.2} ∩ {p : ℝ × ℝ | 0 ≤ p.1} := by
    ext p
    change (1 ≤ p.1 * p.2 ∧ 0 < p.1) ↔ (1 ≤ p.1 * p.2 ∧ 0 ≤ p.1)
    constructor
    · exact fun h => ⟨h.1, h.2.le⟩
    · rintro ⟨product, nonnegative⟩
      exact ⟨product, nonnegative.lt_of_ne fun zero => by norm_num [← zero] at product⟩
  constructor
  · rw [closedForm]
    exact (isClosed_le continuous_const (continuous_fst.mul continuous_snd)).inter
      (isClosed_le continuous_const continuous_fst)
  · ext x
    constructor
    · rintro ⟨p, inside, rfl⟩
      exact inside.2
    · intro positive
      exact ⟨(x, x⁻¹), ⟨(mul_inv_cancel₀ (ne_of_gt positive)).ge, positive⟩, rfl⟩
abbrev ClosedHyperbolicRegionProjectsToRay := figure_6_2

theorem remark_6_2_9 : ¬ IsClosedMap (Prod.fst : ℝ × ℝ → ℝ) := by
  intro closed
  have rayClosed := closed upperBranch figure_6_2.1
  rw [figure_6_2.2] at rayClosed
  have zero : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact self_mem_Ici
  rw [rayClosed.closure_eq] at zero
  exact lt_irrefl (0 : ℝ) (mem_Ioi.mp zero)
abbrev FirstProjectionNeedNotBeClosed := remark_6_2_9

theorem proposition_6_2_10 (f : Z → ∀ i, X i) :
    Continuous f ↔ ∀ i, Continuous (p208_l27 i ∘ f) :=
  continuous_pi_iff
abbrev ContinuityByCoordinates := @proposition_6_2_10

theorem p214_l27_counterexample :
    ∃ f : ℝ → ℝ, @Continuous ℝ ℝ ⊥ inferInstance f ∧ IsOpen (Ioi (0 : ℝ)) ∧
      ¬ IsOpen (f ⁻¹' Ioi 0) := by
  let f := fun x : ℝ => if x = 0 then (1:ℝ) else 0
  have singleton : f ⁻¹' Ioi 0 = {0} := by
    ext x
    by_cases zero : x = 0 <;> simp [f, zero]
  refine ⟨f, ?_, isOpen_Ioi, by rw [singleton]; exact not_isOpen_singleton 0⟩
  exact continuous_bot
abbrev WrongAmbientTopologyForPreimages := p214_l27_counterexample

-- Open in the domain `Z`, because of Errata Vasudeva-048.
theorem p214_l27_corrected {f : Z → ∀ i, X i}
    (each : ∀ i, Continuous (p208_l27 i ∘ f)) (i : ι) {G : Set (X i)} (opened : IsOpen G) :
    IsOpen (f ⁻¹' p209_l40 i G : Set Z) :=
  opened.preimage (each i)
abbrev CylinderPreimageOpenInDomain := @p214_l27_corrected

theorem p214_l30 (f : Z → ∀ i, X i) (G : ∀ i, Set (X i)) :
    f ⁻¹' (univ.pi G) = ⋂ i, f ⁻¹' p209_l40 i (G i) := by
  rw [p209_l62, preimage_iInter]
abbrev PreimageOfCoordinateBox := @p214_l30

theorem proposition_6_2_11 (F : ∀ i, Set (X i)) :
    closure (univ.pi F) = univ.pi (fun i => closure (F i)) :=
  closure_pi_set _ _
abbrev ClosureOfProduct := @proposition_6_2_11

theorem proposition_6_2_12 (f : Z → ∀ i, X i) :
    UniformContinuous f ↔ ∀ i, UniformContinuous (p208_l27 i ∘ f) :=
  uniformContinuous_pi
abbrev UniformContinuityByCoordinates := @proposition_6_2_12

theorem p215_l09 [Fintype ι] (i : ι) :
    (∀ x y : ∀ j, X j, dist (x i) (y i) ≤ dist x y) ∧
      UniformContinuous (p208_l27 (X := X) i) :=
  ⟨fun x y => dist_le_pi_dist x y i, Pi.uniformContinuous_proj X i⟩
abbrev FiniteProjectionNonexpansive := @p215_l09

theorem p215_l18_counterexample :
    ∃ f : ℝ → ℝ × ℝ × ℝ,
      (∀ x y, dist x y < 1 → dist (f x).1 (f y).1 < 1 ∧ dist (f x).2.2 (f y).2.2 < 1) ∧
      (∀ x y, dist x y < 1/2 → dist (f x).2.1 (f y).2.1 < 1) ∧
      dist (0 : ℝ) (3/4) < min 1 (min 1 1) ∧ ¬ dist (f 0) (f (3/4)) < 1 := by
  refine ⟨fun x => (x, 2*x, x), fun _ _ near => ⟨near, near⟩, ?_,
    by norm_num [Real.dist_eq], by norm_num [Prod.dist_eq, Real.dist_eq]⟩
  intro x y near
  change dist (2*x) (2*y) < 1
  rw [Real.dist_eq] at near ⊢
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith
abbrev OmittingSecondModulusFails := p215_l18_counterexample

-- Minimum over every factor, because of Errata Vasudeva-049.
theorem p215_l18_corrected [Fintype ι] [Nonempty ι] (f : Z → ∀ i, X i)
    {ε : ℝ} (positive : 0 < ε) (δ : ι → ℝ) (radii : ∀ i, 0 < δ i)
    (each : ∀ i x y, dist x y < δ i → dist (f x i) (f y i) < ε) :
    let common := Finset.univ.inf' Finset.univ_nonempty δ
    0 < common ∧ ∀ x y, dist x y < common → dist (f x) (f y) < ε := by
  intro common
  refine ⟨(Finset.lt_inf'_iff _).mpr fun i _ => radii i, fun x y near =>
    (dist_pi_lt_iff positive).mpr fun i => each i x y ?_⟩
  exact near.trans_le (Finset.inf'_le δ (Finset.mem_univ i))
abbrev MinimumOfAllModuli := @p215_l18_corrected

end Vasudeva.MetricSpaces.Chapter06

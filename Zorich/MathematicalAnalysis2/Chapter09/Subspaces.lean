import Zorich.MathematicalAnalysis2.Chapter09.Balls

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric MeasureTheory
open Zorich.MathematicalAnalysis1.Chapter06
open Zorich.MathematicalAnalysis1.Chapter07

-- PDF 24:4–11. For a space described by representatives, the inclusion
-- maps a point to its representative's class. Keep that map explicit.
def definition_9_1_9 {Y X : Type*} (sub : Y → Y → ℝ) (ambient : X → X → ℝ)
    (inclusion : Y → X) : Prop :=
  Function.Injective inclusion ∧ ∀ x y, sub x y = ambient (inclusion x) (inclusion y)

variable {X : Type*} [MetricSpace X] {E : Set X}

theorem p024_l04 (E : Set X) :
    definition_9_1_1 (dist : E → E → ℝ) ∧
      definition_9_1_9 dist dist (Subtype.val : E → X) :=
  ⟨definition_9_1_1.ofMetricSpace, Subtype.val_injective, fun _ _ => rfl⟩

-- PDF 24:12–24. Preimages under inclusion express intersection
-- without changing the type of the points in the subspace.
theorem p024_l12 (a : E) (r : ℝ) :
    ball a r = Subtype.val ⁻¹' ball (a : X) r ∧
    Subtype.val '' ball a r = E ∩ ball (a : X) r := by
  refine ⟨rfl, ?_⟩
  ext x
  constructor
  · rintro ⟨y, inside, rfl⟩
    exact ⟨y.property, inside⟩
  intro inside
  exact ⟨⟨x, inside.1⟩, inside.2, rfl⟩

theorem p024_l18 (U : Set E) :
    IsOpen U ↔ ∃ G : Set X, IsOpen G ∧ U = Subtype.val ⁻¹' G := by
  constructor
  · intro opened
    let G := {x : X | ∃ a : E, ∃ δ : ℝ, x ∈ ball (a : X) δ ∧ ball a δ ⊆ U}
    refine ⟨G, (definition_9_1_3 _).mpr ?_, ?_⟩
    · rintro x ⟨a, δ, member, below⟩
      obtain ⟨r, positive, inside⟩ :=
        (definition_9_1_3 _).mp (p022_l29 (a : X) δ) x member
      exact ⟨r, positive, fun y near => ⟨a, δ, inside near, below⟩⟩
    ext x
    constructor
    · intro member
      obtain ⟨δ, positive, below⟩ := (definition_9_1_3 _).mp opened x member
      exact ⟨x, δ, mem_ball_self positive, below⟩
    rintro ⟨a, δ, near, below⟩
    exact below (by rw [(p024_l12 a δ).1]; exact near)
  rintro ⟨G, opened, rfl⟩
  apply (definition_9_1_3 _).mpr
  intro x member
  obtain ⟨δ, positive, inside⟩ := (definition_9_1_3 _).mp opened _ member
  exact ⟨δ, positive, by rw [(p024_l12 x δ).1]; exact preimage_mono inside⟩

theorem p024_l22 (V : Set E) :
    IsClosed V ↔ ∃ F : Set X, IsClosed F ∧ V = Subtype.val ⁻¹' F := by
  rw [definition_9_1_4, p024_l18]
  constructor
  · rintro ⟨G, opened, identity⟩
    exact ⟨Gᶜ, opened.isClosed_compl, by rw [preimage_compl, ← identity, compl_compl]⟩
  rintro ⟨F, closed, rfl⟩
  exact ⟨Fᶜ, closed.isOpen_compl, (preimage_compl).symm⟩

-- PDF 24:28–32. The endpoint and the origin test closedness and
-- openness in the plane, respectively.
def p024_l28 := {x : Point 2 | |x 0| < 1 ∧ x 1 = 0}

theorem example_9_1_14 :
    IsClosed (univ : Set p024_l28) ∧ ¬ IsClosed p024_l28 := by
  refine ⟨?_, ?_⟩
  · exact (proposition_9_1_2 _).mpr fun x _ => mem_univ x
  intro closed
  let endpoint : Point 2 := !₂[1, 0]
  have outside : endpoint ∈ p024_l28ᶜ := by simp [endpoint, p024_l28]
  obtain ⟨r, positive, clear⟩ := (definition_9_1_3 _).mp
    ((definition_9_1_4 _).mp closed) endpoint outside
  let δ := min (r/2) (1/2)
  have small : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have forward : 0 < δ := by unfold δ; positivity
  have short : δ ≤ 1/2 := min_le_right _ _
  let x : Point 2 := !₂[1-δ, 0]
  have inside : x ∈ p024_l28 := by
    simp [p024_l28, x, abs_of_pos (show 0 < 1-δ by linarith), forward]
  have near : x ∈ ball endpoint r := by
    simp [mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, x, endpoint,
      Real.sqrt_sq forward.le, small]
  exact clear near inside

theorem p024_l32 : IsOpen (univ : Set p024_l28) ∧ ¬ IsOpen p024_l28 := by
  refine ⟨(p022_l28 (X := p024_l28)).1, ?_⟩
  intro opened
  obtain ⟨r, positive, inside⟩ := (definition_9_1_3 _).mp opened 0 (by simp [p024_l28])
  let x : Point 2 := !₂[0, r/2]
  have near : x ∈ ball (0 : Point 2) r := by
    rw [mem_ball, EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two, x, Real.sqrt_sq (show 0 ≤ r/2 by positivity)]
    linarith
  have impossible := (inside near).2
  simp [x, positive.ne'] at impossible

variable {a b p : ℝ}

-- PDF 24:33–36. Continuity makes each representative Riemann integrable.
def p024_l33 (ab : a < b) (f : SegmentFunction a b) : RiemannClasses a b :=
  Quotient.mk (p021_l19 a b) ⟨onSegment f, corollary_6_1_1 ab (onSegment_continuous f)⟩

theorem example_9_1_15 (ab : a < b) (hp : 1 ≤ p) :
    definition_9_1_9 (fun f g => p020_l40 a b p (onSegment f) (onSegment g))
      (p021_l21 a b p) (p024_l33 ab) := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro f g equal
  apply ((example_9_1_8 ab hp).zero f g).mp
  change p021_l21 a b p (p024_l33 ab f) (p024_l33 ab g) = 0
  exact ((example_9_1_9 a b hp).zero _ _).mpr equal

-- Two functions have the same uniform distance from zero. Their
-- p-th powers differ throughout an interval near the left endpoint.
theorem p024_l34 (ab : a < b) (hp : 1 ≤ p) :
    ¬ definition_9_1_9 dist (p021_l21 a b p) (p024_l33 ab) := by
  intro inclusion
  have positive := lt_of_lt_of_le zero_lt_one hp
  have length := sub_pos.mpr ab
  let ramp : SegmentFunction a b := ⟨fun t => (t.val-a)/(b-a), by fun_prop⟩
  let one : SegmentFunction a b := 1
  let zero : SegmentFunction a b := 0
  let left : Icc a b := ⟨a, left_mem_Icc.mpr ab.le⟩
  let right : Icc a b := ⟨b, right_mem_Icc.mpr ab.le⟩
  have bounded (t : Icc a b) : |ramp t - zero t| ≤ 1 := by
    change |(t.val-a)/(b-a) - 0| ≤ 1
    rw [sub_zero, abs_of_nonneg (div_nonneg (sub_nonneg.mpr t.property.1) length.le)]
    exact (div_le_one length).mpr (sub_le_sub_right t.property.2 a)
  have unit (f : SegmentFunction a b) (small : ∀ t, |f t - zero t| ≤ 1)
      (peak : f right = 1) : dist f zero = 1 := by
    obtain ⟨⟨t, maximum⟩, bound⟩ := p020_l24 ab.le f zero
    refine le_antisymm (maximum ▸ small t) ?_
    have below : |f right - zero right| ≤ dist f zero := bound ⟨right, rfl⟩
    simpa only [peak, zero, ContinuousMap.zero_apply, sub_zero, abs_one] using below
  have first := unit ramp bounded (div_self length.ne')
  have second := unit one (by simp [one, zero]) rfl
  let power := fun (f : SegmentFunction a b) (t : ℝ) =>
    |(onSegment f - onSegment zero) t| ^ p
  have continuous (f) : ContinuousOn (power f) (Icc a b) :=
    ((onSegment_continuous f).sub (onSegment_continuous zero)).abs.rpow_const
      (fun _ _ => Or.inr positive.le)
  have atPoint (f) (t : Icc a b) : power f t = |f t - zero t| ^ p := by
    simp only [power, Pi.sub_apply, onSegment_value]
  have nonneg (t) (_ : t ∈ Icc a b) : 0 ≤ power ramp t :=
    Real.rpow_nonneg (abs_nonneg _) _
  have ordered (t) (member : t ∈ Icc a b) : 0 ≤ power one t - power ramp t := by
    rw [atPoint one ⟨t, member⟩, atPoint ramp ⟨t, member⟩]
    apply sub_nonneg.mpr
    exact Real.rpow_le_rpow (abs_nonneg _) (by simpa [one, zero] using bounded ⟨t, member⟩)
      positive.le
  have different : 0 < power one left - power ramp left := by
    rw [atPoint, atPoint]
    simp [one, zero, left, ramp, Real.zero_rpow positive.ne']
  have gap := (continuous one).sub (continuous ramp)
  have integral := exercise_6_2_1_a (corollary_6_1_1 ab gap) ordered left.property
    (gap _ left.property) different
  simp only [Pi.sub_apply] at integral
  rw [intervalIntegral.integral_sub ((continuous one).intervalIntegrable_of_Icc ab.le)
    ((continuous ramp).intervalIntegrable_of_Icc ab.le)] at integral
  have strict : p021_l21 a b p (p024_l33 ab ramp) (p024_l33 ab zero) <
      p021_l21 a b p (p024_l33 ab one) (p024_l33 ab zero) :=
    Real.rpow_lt_rpow (intervalIntegral.integral_nonneg ab.le nonneg)
      (sub_pos.mp integral) (one_div_pos.mpr positive)
  rw [← inclusion.2, ← inclusion.2, first, second] at strict
  exact lt_irrefl _ strict

abbrev RestrictedMetric := @p024_l04
abbrev MetricSubspace := @definition_9_1_9
abbrev RelativeBall := @p024_l12
abbrev RelativeOpen := @p024_l18
abbrev RelativeClosed := @p024_l22
abbrev OpenAxisSegment := p024_l28
abbrev RelativeClosedSegmentExample := @example_9_1_14
abbrev RelativeOpenSegmentExample := @p024_l32
abbrev ContinuousClass := @p024_l33
abbrev IntegralMetricSubspace := @example_9_1_15
abbrev UniformDistanceMismatch := @p024_l34

end
end Zorich.MathematicalAnalysis2.Chapter09

import Lebl.BasicAnalysis2.Chapter09.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Real Set Chapter08 Lebl.BasicAnalysis1.Chapter05
open scoped Matrix

def angular : Form 2 := fun p =>
  ![-p 1/(p 0^2+p 1^2),p 0/(p 0^2+p 1^2)]
def rotation : Form 2 := fun p => ![-p 1,p 0]
abbrev punctured := ({0}ᶜ : Set (E 2))

theorem radialPositive {p : E 2} (h : p ∈ punctured) : 0 < p 0^2+p 1^2 := by
  rw [← Fin.sum_univ_two (f := fun i => p i ^ 2),← EuclideanSpace.real_norm_sq_eq]
  exact sq_pos_of_pos (norm_pos_iff.mpr h)

theorem example_9_2_8 : OneFormOn angular punctured := by
  intro i
  fin_cases i <;> simp [angular] <;>
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun _ h => (radialPositive h).ne'
abbrev AngularForm := example_9_2_8 -- 74:26-32 Both angular coefficients are continuous away from the origin.

def circle (t : ℝ) := plane (cos t) (sin t)
def tangent (t : ℝ) := plane (-sin t) (cos t)
def turn (r t : ℝ) := circle (r*t)

theorem tangentNorm (t : ℝ) : ‖tangent t‖ = 1 := by
  have e : ‖tangent t‖^2 = 1 := by
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,tangent,plane,sin_sq_add_cos_sq]
  nlinarith [norm_nonneg (tangent t)]

theorem circleD (t : ℝ) : HasDerivAt circle (tangent t) t := by
  rw [← hasDerivWithinAt_univ,vectorWithin]
  intro i; fin_cases i
  · exact (hasDerivAt_cos t).hasDerivWithinAt
  exact (hasDerivAt_sin t).hasDerivWithinAt

theorem turnVelocity (r a b : ℝ) :
    Velocity (turn r) (fun t => r • tangent (r*t)) a b := by
  refine ⟨fun t _ => ?_,(continuousOn_const (c := r) (s := Icc a b)).smul ((continuousCoords (f := fun t => tangent (r*t))).mpr ?_)⟩
  · simpa [turn,Function.comp_def] using!
      ((circleD (r*t)).scomp t ((hasDerivAt_id' t).const_mul r)).hasDerivWithinAt (s := Icc a b)
  intro i; fin_cases i <;> simp [tangent,plane] <;> fun_prop

theorem turnRegular {r a b : ℝ} (z : r ≠ 0) (p : a < b) : Regular (turn r) a b :=
  ⟨p,_,turnVelocity r a b,fun t _ =>
    smul_ne_zero z (norm_ne_zero_iff.mp (by rw [tangentNorm]; norm_num))⟩

@[simp] theorem singleTurn : turn 1 = circle := by ext t; simp [turn]

theorem turnAvoids (r t : ℝ) : turn r t ∈ punctured := by
  intro h
  have A : cos (r*t) = 0 := congrArg (fun z : E 2 => z 0) h
  have B : sin (r*t) = 0 := congrArg (fun z : E 2 => z 1) h
  have := sin_sq_add_cos_sq (r*t)
  norm_num [A,B] at this

theorem turnWork (r : ℝ) {a b : ℝ} (e : a ≤ b) (ω : Form 2)
    (h : ω = angular ∨ ω = rotation) : Work ω (turn r) a b = r*(b-a) := by
  have k (t : ℝ) : pairing ω (turn r t) (r • tangent (r*t)) = r := by
    have j := sin_sq_add_cos_sq (r*t)
    have u : cos (r*t)^2+sin (r*t)^2 = 1 := by linarith
    rcases h with rfl|rfl <;>
      simp [angular,rotation,pairing,Fin.sum_univ_two,turn,circle,tangent,plane,u] <;>
      linear_combination r*j
  have c : ContinuousOn (fun t => pairing ω (turn r t) (r • tangent (r*t))) (Icc a b) :=
    continuousOn_const.congr fun t _ => k t
  exact (p077_l53 e (turnVelocity r a b) c).2.trans
    ((p188_l43 (example_5_1_11 e r).1 (fun t _ => (k t).symm)).2.trans (example_5_1_11 e r).2)

theorem example_9_2_11 :
    Work angular circle 0 (2*π) = 2*π ∧ Work angular (turn (2*π)) 0 1 = 2*π ∧
    Work angular (fun t => circle (-t)) 0 (2*π) = -(2*π) := by
  refine ⟨?_,?_,?_⟩
  · simpa using turnWork 1 two_pi_pos.le angular (.inl rfl)
  · simpa using turnWork (2*π) zero_le_one angular (.inl rfl)
  · have h := turnWork (-1) two_pi_pos.le angular (.inl rfl)
    unfold turn at h
    simpa using h
abbrev AngularIntegralThreeClocks := example_9_2_11 -- 75:23-76:10 The three angular pullbacks have constant densities one, two pi and negative one.

theorem smoothReverseClock {a b : ℝ} (p : a < b) :
    SmoothChange (fun t => a+b-t) a b a b ∧ ¬Preserves (fun t => a+b-t) a b := by
  have r : Regular (fun t => a+b-t) a b :=
    ⟨p,fun _ => -1,⟨fun t _ => ((hasDerivAt_id' t).const_sub (a+b)).hasDerivWithinAt,
      continuousOn_const⟩,by intros; norm_num⟩
  refine ⟨⟨r,?_,?_,?_⟩,?_⟩
  · intro t ht; constructor <;> linarith [ht.1,ht.2]
  · intro x _ y _ e; dsimp at e; linarith
  · intro t ht
    exact ⟨a+b-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by ring⟩
  intro i
  have := i (left_mem_Icc.mpr p.le) (right_mem_Icc.mpr p.le) p
  dsimp at this; linarith

theorem reverseClock {a b : ℝ} (p : a < b) :
    Change (fun t => a+b-t) a b a b ∧ ¬Preserves (fun t => a+b-t) a b := by
  obtain ⟨⟨r,m⟩,h⟩ := smoothReverseClock p
  exact ⟨⟨r.pieces,m⟩,h⟩

theorem p075_l100 :
    (turn (2*π) = circle ∘ clock 0 (2*π)) ∧
    (fun t => circle (-t)) = circle ∘ (fun t => 0+2*π-t) ∧
    SmoothChange (clock 0 (2*π)) 0 1 0 (2*π) ∧ Preserves (clock 0 (2*π)) 0 1 ∧
    SmoothChange (fun t => 0+2*π-t) 0 (2*π) 0 (2*π) ∧ ¬Preserves (fun t => 0+2*π-t) 0 (2*π) := by
  refine ⟨?_,?_,(clockChange two_pi_pos).1,(clockChange two_pi_pos).2.1,smoothReverseClock two_pi_pos⟩
  · funext t; simp [turn,clock,mul_comm]
  funext t
  simp [circle,show 2*π-t = -t+2*π by ring,cos_add_two_pi,sin_add_two_pi]
abbrev CircleOrientationClocks := p075_l100 -- 75:53-76:10 Use the decreasing interval bijection two pi minus time, not a negative time outside the original domain.

theorem example_9_2_13 : Trace circle 0 (2*π) = Trace (turn 2) 0 (2*π) ∧
    Work rotation circle 0 (2*π) = 2*π ∧ Work rotation (turn 2) 0 (2*π) = 4*π := by
  refine ⟨?_,by simpa using turnWork 1 two_pi_pos.le rotation (.inr rfl),
    by rw [turnWork _ two_pi_pos.le rotation (.inr rfl)]; ring⟩
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t/2,⟨by linarith [ht.1],by linarith [ht.2,pi_pos]⟩,by rw [turn,mul_div_cancel₀ _ two_ne_zero]⟩
  rintro ⟨t,ht,rfl⟩
  by_cases j : 2*t ≤ 2*π
  · exact ⟨2*t,⟨by linarith [ht.1],j⟩,rfl⟩
  exact ⟨2*t-2*π,⟨by linarith,by linarith [ht.2]⟩,by simp [turn,circle,cos_sub_two_pi,sin_sub_two_pi]⟩
abbrev DoubleTraversal := example_9_2_13 -- 77:17-52 The same image traversed twice has twice the rotational work.

theorem example_9_2_16 : Trace circle (-(π/2)) (π/2) =
    {p : E 2 | 0 ≤ p 0 ∧ p 0^2+p 1^2 = 1} ∧ Along (fun p => p 0) circle (-(π/2)) (π/2) = 2 := by
  constructor
  · ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨cos_nonneg_of_mem_Icc ht,by simpa [circle,plane,add_comm] using sin_sq_add_cos_sq t⟩
    rintro ⟨p,e⟩
    have s : sin (arcsin (z 1)) = z 1 := sin_arcsin (by nlinarith [sq_nonneg (z 0)])
      (by nlinarith [sq_nonneg (z 0)])
    have c : cos (arcsin (z 1)) = z 0 := by
      rw [cos_arcsin,show 1-z 1^2 = z 0^2 by linarith,sqrt_sq p]
    exact ⟨_,arcsin_mem_Icc _,by rw [circle,s,c,planeEta]⟩
  have p : -(π/2) ≤ π/2 := by linarith [pi_pos]
  have D : Velocity circle tangent (-(π/2)) (π/2) := by
    simpa using turnVelocity 1 (-(π/2)) (π/2)
  have C : ContinuousOn (fun t => density (fun p : E 2 => p 0) (circle t) (tangent t))
      (Icc (-(π/2)) (π/2)) := by simp [density,tangentNorm,circle,plane]; fun_prop
  refine (p077_l53 p D C).2.trans ?_
  simp [density,tangentNorm,circle,plane,everywhere continuous_cos hasDerivAt_sin,
    sin_neg,sin_pi_div_two]; norm_num
abbrev SemicircleFirstMoment := example_9_2_16 -- 79:66-88 The right unit semicircle has unit speed and first-coordinate integral two.

theorem turnLength (r : ℝ) {a b : ℝ} (p : a ≤ b) : length (turn r) a b = |r| * (b-a) := by
  rw [p079_l99 p (turnVelocity r a b)]
  simpa [norm_smul,tangentNorm] using (example_5_1_11 p |r|).2

theorem exercise_9_2_7_b : length (turn (2*π)) 0 1 = 2*π := by
  simp [turnLength _ zero_le_one,abs_of_pos two_pi_pos]
abbrev UnitTimeCircleLength := exercise_9_2_7_b -- 81:21-22 Integrate the constant speed two pi over one time unit.

theorem exercise_9_2_7_c : length circle 0 (2*π) = 2*π := by
  simpa using turnLength 1 two_pi_pos.le
abbrev RadianCircleLength := exercise_9_2_7_c -- 81:23-25 Integrate unit speed over a full turn.

end Lebl.BasicAnalysis2.Chapter09

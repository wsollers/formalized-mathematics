import Zorich.MathematicalAnalysis1.AppendixF.Principle
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

namespace Zorich.MathematicalAnalysis1.AppendixF
noncomputable section
open Function Filter Topology Set Metric ContinuousLinearMap
open scoped NNReal

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F : X × Y → Z} {p : X × Y} {W : Set (X × Y)}

-- A slice derivative, not the restriction of a possibly nonexistent total derivative.
def vertical (F : X × Y → Z) (p : X × Y) :=
  fderiv ℝ (fun y => F (p.1,y)) p.2

structure Regular (F : X × Y → Z) (p : X × Y) : Prop where
  zero : F p = 0
  cont : ContinuousAt F p
  slices : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ (fun y => F (z.1,y)) z.2
  vary : ContinuousAt (vertical F) p
  unit : (vertical F p).IsInvertible

theorem p611_l05 (F : X × Y → Z) (p : X × Y) :
    let H := fun z : X × Y => F (p + z)
    H 0 = F p ∧ (∀ z, H (z-p) = F z) ∧
      ∀ z : X × Y, ‖(z-p).1‖ = dist z.1 p.1 ∧ ‖(z-p).2‖ = dist z.2 p.2 := by
  intro H
  simp [H, dist_eq_norm]
abbrev CenterByTranslation := @p611_l05

def equation_f_10 (F : X × Y → Z) (p : X × Y) (x : X) (y : Y) :=
  y - (vertical F p).inverse (F (x,y))
abbrev FrozenNewtonMap := @equation_f_10

theorem p611_l15 (i : (vertical F p).IsInvertible) (x : X) (y : Y) :
    F (x,y) = 0 ↔ equation_f_10 F p x y = y := by
  rw [equation_f_10, sub_eq_self, i.inverse_apply_eq, map_zero]
abbrev FrozenFixedPointIffZero := @p611_l15

def stepLinear (F : X × Y → Z) (p z : X × Y) : Y →L[ℝ] Y :=
  ContinuousLinearMap.id ℝ Y - (vertical F p).inverse ∘L vertical F z

theorem equation_f_11 (p : X × Y) {z : X × Y}
    (d : DifferentiableAt ℝ (fun y => F (z.1,y)) z.2) :
    HasFDerivAt (equation_f_10 F p z.1) (stepLinear F p z) z.2 :=
  (hasFDerivAt_id z.2).sub ((vertical F p).inverse.hasFDerivAt.comp z.2 d.hasFDerivAt)
abbrev FrozenVerticalDifferential := @equation_f_11

theorem equation_f_12 (h : Regular F p) (w : W ∈ 𝓝 p) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ ball p.1 D, ∀ y ∈ ball p.2 D,
      (x,y) ∈ W ∧ HasFDerivAt (equation_f_10 F p x) (stepLinear F p (x,y)) y ∧
        ‖stepLinear F p (x,y)‖ < 1/2 := by
  have c : ContinuousAt (stepLinear F p) p :=
    continuousAt_const.sub (continuousAt_const.clm_comp h.vary)
  have zero : stepLinear F p p = 0 := by
    rw [stepLinear, h.unit.inverse_comp_self, sub_self]
  have b : ∀ᶠ z in 𝓝 p, ‖stepLinear F p z‖ < 1/2 :=
    c.norm.eventually (gt_mem_nhds (by change ‖stepLinear F p p‖ < _; rw [zero, norm_zero]; norm_num))
  obtain ⟨D, pos, sub⟩ := Metric.eventually_nhds_iff.mp ((b.and h.slices).and w)
  refine ⟨D,pos,fun x hx y hy => ?_⟩
  obtain ⟨⟨k, d⟩, m⟩ := sub (y := (x,y)) (by rw [Prod.dist_eq]; exact max_lt hx hy)
  exact ⟨m, equation_f_11 p (z := (x,y)) d, k⟩
abbrev UniformHalfBoundNearCenter := @equation_f_12

theorem p611_l38 (h : Regular F p) {D ε : ℝ} (hD : 0 < D) (e : 0 < ε) :
    ∃ δ ∈ Ioo 0 D, ∀ x ∈ ball p.1 δ, dist (equation_f_10 F p x p.2) p.2 < ε/2 := by
  have c : ContinuousAt (fun x => equation_f_10 F p x p.2) p.1 :=
    continuousAt_const.sub ((vertical F p).inverse.continuous.continuousAt.comp
      (h.cont.comp (continuousAt_id.prodMk continuousAt_const)))
  have eq : equation_f_10 F p p.1 p.2 = p.2 := (p611_l15 h.unit _ _).mp h.zero
  obtain ⟨r, hr, sub⟩ := Metric.continuousAt_iff.mp c (ε/2) (half_pos e)
  refine ⟨min r (D/2), ⟨lt_min hr (half_pos hD),
    (min_le_right _ _).trans_lt (half_lt_self hD)⟩, fun x hx => ?_⟩
  have b := sub (x := x) ((mem_ball.mp hx).trans_le (min_le_left _ _))
  simpa only [eq] using b
abbrev CenterDisplacement := @p611_l38

theorem p611_l42 {g : Y → Y} {a : Y} {ε : ℝ} (e : 0 < ε)
    (l : LipschitzOnWith (1/2:ℝ≥0) g (closedBall a ε))
    (d : dist (g a) a < ε/2) : MapsTo g (closedBall a ε) (ball a ε) := by
  intro y hy
  have b := l.dist_le_mul y hy a (mem_closedBall_self e.le)
  norm_num at b
  exact mem_ball.mpr (by linarith [dist_triangle (g y) (g a) a, mem_closedBall.mp hy])
abbrev HalfContractionSendsClosedBallInside := @p611_l42

theorem p611_l52_obstruction :
    ((0,1) : ℝ × ℝ) ∉ ball (0:ℝ) 1 ×ˢ ball (0:ℝ) 1 ∧
      (1:ℝ) ∈ closedBall (0:ℝ) 1 := by simp [mem_ball, mem_closedBall]
abbrev BoundaryNotInOpenSection := @p611_l52_obstruction

theorem p611_l52_corrected {δ ε : ℝ} (x : X) (hx : x ∈ ball p.1 δ) :
    {y | (x,y) ∈ ball p.1 δ ×ˢ ball p.2 ε} = ball p.2 ε ∧
      {y | (x,y) ∈ ball p.1 δ ×ˢ closedBall p.2 ε} = closedBall p.2 ε := by
  change dist x p.1 < δ at hx
  simp [hx, ball, closedBall]
abbrev OpenAndClosedFiberSections := @p611_l52_corrected

variable [CompleteSpace Y]

theorem p611_l48 {g : Y → Y} {a : Y} {ε : ℝ} (e : 0 < ε)
    (l : LipschitzOnWith (1/2:ℝ≥0) g (closedBall a ε)) (d : dist (g a) a < ε/2) :
    ∃ z ∈ ball a ε, g z = z ∧ ∀ y ∈ closedBall a ε, g y = y → y = z := by
  have m := p611_l42 e l d
  obtain ⟨z, hz, f, u, -⟩ := equation_f_6_prime isClosed_closedBall.isComplete
    (by norm_num : (1/2:ℝ≥0) < 1) l (fun _ hy => ball_subset_closedBall (m hy))
    a (mem_closedBall_self e.le)
  exact ⟨z, f ▸ m hz, f, u⟩
abbrev UniqueInteriorFixedPoint := @p611_l48

-- Choose once in the large open ball. Every smaller closed-ball construction
-- produces that same point by the large-ball contraction inequality.
theorem equation_f_13 (h : Regular F p) (w : W ∈ 𝓝 p) :
    ∃ (f : X → Y) (D : ℝ), 0 < D ∧ ball p.1 D ×ˢ ball p.2 D ⊆ W ∧
      ∀ ε ∈ Ioo 0 D, ∃ δ ∈ Ioo 0 D, ∀ x ∈ ball p.1 δ,
        f x ∈ ball p.2 ε ∧ ∀ y ∈ ball p.2 D, F (x,y) = 0 ↔ y = f x := by
  classical
  obtain ⟨D, pos, box⟩ := equation_f_12 h w
  let f : X → Y := fun x => if e : ∃ y ∈ ball p.2 D, F (x,y) = 0 then e.choose else p.2
  refine ⟨f, D, pos, fun z hz => (box _ hz.1 _ hz.2).1, ?_⟩
  rintro ε ⟨e, ed⟩
  obtain ⟨δ, hd, center⟩ := p611_l38 h pos e
  refine ⟨δ, hd, fun x hx => ?_⟩
  have big := ball_subset_ball hd.2.le hx
  let g := equation_f_10 F p x
  have l : LipschitzOnWith (1/2:ℝ≥0) g (ball p.2 D) := by
    apply (convex_ball p.2 D).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun y => stepLinear F p (x,y))
    · exact fun y hy => (box x big y hy).2.1.hasFDerivWithinAt
    · intro y hy
      change ‖stepLinear F p (x,y)‖ ≤ ((1/2:ℝ≥0) : ℝ)
      simpa using (box x big y hy).2.2.le
  obtain ⟨z, hz, fix, -⟩ := p611_l48 e (l.mono (closedBall_subset_ball ed)) (center x hx)
  have zD := ball_subset_ball ed.le hz
  have root : F (x,z) = 0 := (p611_l15 h.unit _ _).mpr fix
  have unique (y) (hy : y ∈ ball p.2 D) (r : F (x,y) = 0) : y = z := by
    have gy : g y = y := (p611_l15 h.unit _ _).mp r
    have b := l.dist_le_mul y hy z zD
    rw [gy, fix] at b
    norm_num at b
    exact dist_le_zero.mp (by linarith)
  have ex : ∃ y ∈ ball p.2 D, F (x,y) = 0 := ⟨z,zD,root⟩
  have fx : f x = z := by
    rw [show f x = ex.choose by exact dif_pos ex]
    exact unique _ ex.choose_spec.1 ex.choose_spec.2
  rw [fx]
  exact ⟨hz, fun y hy => ⟨unique y hy, fun ey => ey.symm ▸ root⟩⟩
abbrev OneBranchForAllSmallRadii := @equation_f_13

theorem equation_f_9 (h : Regular F p) (w : W ∈ 𝓝 p) :
    ∃ (f : X → Y) (U : Set X) (V : Set Y), IsOpen U ∧ IsOpen V ∧ p ∈ U ×ˢ V ∧
      U ×ˢ V ⊆ W ∧ MapsTo f U V ∧ f p.1 = p.2 ∧ ContinuousAt f p.1 ∧
      ∀ x y, ((x,y) ∈ U ×ˢ V ∧ F (x,y) = 0) ↔ (x ∈ U ∧ y = f x) := by
  obtain ⟨f, D, pos, sub, small⟩ := equation_f_13 h w
  obtain ⟨δ, hd, graph⟩ := small (D/2) ⟨half_pos pos, half_lt_self pos⟩
  have base : f p.1 = p.2 :=
    (((graph _ (mem_ball_self hd.1)).2 _ (mem_ball_self pos)).mp h.zero).symm
  have maps : MapsTo f (ball p.1 δ) (ball p.2 D) :=
    fun _ hx => ball_subset_ball (half_le_self pos.le) (graph _ hx).1
  refine ⟨f, ball p.1 δ, ball p.2 D, isOpen_ball, isOpen_ball,
    ⟨mem_ball_self hd.1, mem_ball_self pos⟩, (Set.prod_mono (ball_subset_ball hd.2.le)
      (Subset.refl _)).trans sub, maps, base, Metric.continuousAt_iff.mpr ?_, ?_⟩
  · intro ε he
    obtain ⟨r, hr, k⟩ := small (min ε (D/2))
      ⟨lt_min he (half_pos pos), (min_le_right _ _).trans_lt (half_lt_self pos)⟩
    refine ⟨r, hr.1, fun x hx => ?_⟩
    rw [base]
    exact (mem_ball.mp (k x hx).1).trans_le (min_le_left _ _)
  · intro x y
    constructor
    · rintro ⟨⟨hx,hy⟩,r⟩
      exact ⟨hx, ((graph x hx).2 y hy).mp r⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨⟨hx,maps hx⟩, ((graph x hx).2 _ (maps hx)).mpr rfl⟩
abbrev ImplicitGraphByFrozenContractions := @equation_f_9

end
end Zorich.MathematicalAnalysis1.AppendixF

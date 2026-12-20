import Lebl.BasicAnalysis1.Chapter06.Interchange
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02 Chapter05 MeasureTheory
open scoped Topology
variable {a b M : ℝ} {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ}

-- Only the lower rectangles have to be measurable. Half-open cells partition the
-- domain; their heights still use the book's infima on closed cells.
theorem minorant (p : Part a b) (h : Bounds f a b 0 M) :
    ∃ g : ℝ → ℝ, Integrable g ∧ (∫ x, g x) = p.L f ∧
      (∀ x ∈ Ioc a b, 0 ≤ g x ∧ g x ≤ f x) ∧ ∀ x ∉ Ioc a b, g x = 0 := by
  induction p with
  | point x =>
    exact ⟨fun _ => 0,integrable_zero _ _ _,by simp [Part.L,Part.sum],by simp,by simp⟩
  | @cell x y e =>
    refine ⟨(Ioc x y).indicator (fun _ => lo f x y),
      (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (measure_Ioc_lt_top.ne)),
      ?_,fun t ht => ?_,fun _ ht => indicator_of_notMem ht _⟩
    · change (∫ t, (Ioc x y).indicator (fun _ => lo f x y) t) = lo f x y * (y-x)
      rw [integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc_of_le e.le,
        smul_eq_mul,mul_comm]
    · rw [indicator_of_mem ht]
      exact ⟨(h.extrema e.le).1,(Bd.localBounds ⟨0,M,h⟩ t ⟨ht.1.le,ht.2⟩).1⟩
  | @join x y z l r il ir =>
    obtain ⟨u,i,j,k,m⟩ := il (h.sub le_rfl r.le)
    obtain ⟨v,s,t,w,n⟩ := ir (h.sub l.le le_rfl)
    refine ⟨fun x => u x+v x,i.add s,?_,fun a ha => ?_,fun a ha => ?_⟩
    · change (∫ a, u a + v a) = l.L f + r.L f
      rw [integral_add i s,j,t]
    · dsimp only
      rcases le_or_gt a y with e|e
      · rw [n _ (fun b => e.not_gt b.1),add_zero]; exact k _ ⟨ha.1,e⟩
      rw [m _ (fun b => e.not_ge b.2),zero_add]; exact w _ ⟨e,ha.2⟩
    · dsimp only
      rw [m _ (fun b => ha ⟨b.1,b.2.trans r.le⟩),
        n _ (fun b => ha ⟨l.le.trans_lt b.1,b.2⟩),add_zero]

theorem p236_l56 (h : ∀ n, RI (F n) a b) (k : RI f a b)
    (u : PW F f (Icc a b)) (w : ∀ n, supN (Icc a b) (F n) ≤ M) :
    Lim (fun n => area (F n) a b) (area f a b) := by
  let E := fun n x => |F n x-f x|
  have i : ∀ n, ∀ x ∈ Icc a b, |F n x| ≤ M := fun n _ hx =>
    (leNorm (boundRI (h n)) hx).trans (w n)
  have j := exercise_6_1_13 u i
  have v (n) : Bounds (E n) a b 0 (M+M) := fun x hx =>
    ⟨abs_nonneg _,(abs_sub ..).trans (add_le_add (i n x hx) (j x hx))⟩
  choose p hp using fun n => lowerNear (f := E n) k.1 (recPos n)
  choose g ig eq bnd off using fun n => minorant (p n) (v n)
  let major := (Ioc a b).indicator (fun _ => M+M)
  have d : Integrable major :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (measure_Ioc_lt_top.ne))
  have t : Lim (fun n => ∫ x, g n x) 0 := by
    have z := tendsto_integral_of_dominated_convergence (F := g) (f := fun _ => (0:ℝ))
      major (fun n => (ig n).aestronglyMeasurable) d
    rw [integral_zero] at z
    refine z (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs]
      by_cases hx : x ∈ Ioc a b
      · rw [abs_of_nonneg (bnd n x hx).1,show major x = M+M from indicator_of_mem hx _]
        exact (bnd n x hx).2.trans (v n x ⟨hx.1.le,hx.2⟩).2
      · simp [off n x hx,major,hx]
    · by_cases hx : x ∈ Ioc a b
      · have l : Lim (fun n => E n x) 0 := by
          simpa [E] using ((u x ⟨hx.1.le,hx.2⟩).sub_const (f x)).abs
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
          (fun n => (bnd n x hx).1) (fun n => (bnd n x hx).2)
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (off n x hx).symm)
  refine definition_2_1_2.mpr fun ε he => ?_
  have l : Lim (fun n => (∫ x, g n x)+reciprocal n) 0 := by simpa using t.add example_2_1_4
  obtain ⟨N,s⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds he))
  refine ⟨N,fun n hn => ?_⟩
  have r := (exercise_5_2_15 ((h n).sub k).1).2
  rw [((h n).sub k).2,area_of_le (f := E n) k.1] at r
  have q := s n hn
  rw [eq n] at q
  exact r.trans_lt (by change lower (E n) a b < ε; linarith [hp n])
abbrev BoundedPointwiseRiemannConvergence := @p236_l56

end Lebl.BasicAnalysis1.Chapter06

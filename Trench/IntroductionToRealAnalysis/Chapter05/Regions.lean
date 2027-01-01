import Trench.IntroductionToRealAnalysis.Chapter05.Convergence
import Mathlib.Logic.Relation
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Metric Relation
open scoped Topology
variable {n : ℕ} {S A B : Set (E n)}

theorem p305_l10 :
    let D := Ioo (0:ℝ) 1 ∪ Ioo 2 3
    let f := fun x : ℝ => if x < 1 then (1:ℝ) else 0
    ContinuousOn f D ∧ (∀ x ∈ D, HasDerivAt f 0 x) ∧ f '' D = {0,1} := by
  intro D f
  have h : ∀ x ∈ D, HasDerivAt f 0 x := by
    rintro x (hx|hx)
    · apply (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hx.2] with y hy using if_pos hy
    · apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hx.1] with y hy using if_neg (by linarith)
  refine ⟨fun x hx => (h x hx).continuousAt.continuousWithinAt,h,?_⟩
  ext y; constructor
  · rintro ⟨x,_,rfl⟩; unfold f; split <;> simp
  · rintro (rfl|h)
    · exact ⟨5/2,by norm_num [D],by norm_num [f]⟩
    · exact ⟨1/2,by norm_num [D],by norm_num [f,show y = 1 from h]⟩

theorem definition_5_1_19 : IsPreconnected S ↔ ¬ ∃ A B, S = A ∪ B ∧
    A.Nonempty ∧ B.Nonempty ∧ Disjoint (closure A) B ∧ Disjoint A (closure B) := by
  constructor
  · rintro h ⟨A,B,rfl,⟨x,hx⟩,⟨y,hy⟩,a,b⟩
    have u : A ∪ B ⊆ (closure B)ᶜ ∪ (closure A)ᶜ := by
      rintro z (hz|hz)
      · exact Or.inl (Set.disjoint_left.mp b hz)
      · exact Or.inr (Set.disjoint_left.mp a.symm hz)
    obtain ⟨z,hz,k,l⟩ := h _ _ isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl u
      ⟨x,Or.inl hx,Set.disjoint_left.mp b hx⟩ ⟨y,Or.inr hy,Set.disjoint_left.mp a.symm hy⟩
    exact hz.elim (fun p => l (subset_closure p)) (fun p => k (subset_closure p))
  · intro h U V u v c hu hv
    by_contra e
    have a : Disjoint (S ∩ U) V := Set.disjoint_left.mpr fun z hz hV =>
      e ⟨z,hz.1,hz.2,hV⟩
    have b : Disjoint U (S ∩ V) := Set.disjoint_left.mpr fun z hU hz =>
      e ⟨z,hz.1,hU,hz.2⟩
    exact h ⟨S ∩ U,S ∩ V,by rw [← inter_union_distrib_left,inter_eq_self_of_subset_left c],
      hu,hv,(a.closure_left v).mono_right inter_subset_right,(b.closure_right u).mono_left inter_subset_right⟩

theorem example_5_1_8 (x : E n) :
    IsPreconnected (∅ : Set (E n)) ∧ IsPreconnected {x} :=
  ⟨isPreconnected_empty,isPreconnected_singleton⟩

theorem example_5_1_9 (n : ℕ) : IsPreconnected (univ : Set (E n)) := isPreconnected_univ

def p306_l10 (S : Set (E n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ReflTransGen (fun u v => segment ℝ u v ⊆ S) x y

theorem p307_l16 (h : p306_l10 S) : IsPreconnected S := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  have k := h x hx y hy
  clear hy
  induction k with
  | refl => exact ⟨{x},singleton_subset_iff.mpr hx,rfl,rfl,isPreconnected_singleton⟩
  | @tail u v _ huv ih =>
    obtain ⟨K,hK,a,b,c⟩ := ih
    exact ⟨K ∪ segment ℝ u v,union_subset hK huv,Or.inl a,Or.inr (right_mem_segment ..),
      c.union u b (left_mem_segment ..) (convex_segment (𝕜 := ℝ) u v).isPreconnected⟩

/-- The points a polygonal path reaches from `x`, and those it does not, are both open. -/
theorem theorem_5_1_20 (o : IsOpen S) : p306_l10 S ↔ IsPreconnected S := by
  refine ⟨p307_l16,fun c x hx y hy => ?_⟩
  let R := ReflTransGen (fun u v : E n => segment ℝ u v ⊆ S) x
  have near {z : E n} (hz : z ∈ S) : ∃ r > 0, ∀ w ∈ ball z r, w ∈ S ∧ (R z ↔ R w) := by
    obtain ⟨r,p,q⟩ := Metric.isOpen_iff.mp o z hz
    have s {u v : E n} (hu : u ∈ ball z r) (hv : v ∈ ball z r) : segment ℝ u v ⊆ S :=
      ((convex_ball z r).segment_subset hu hv).trans q
    have m := mem_ball_self (x := z) p
    exact ⟨r,p,fun w hw => ⟨q hw,fun h => h.tail (s m hw),fun h => h.tail (s hw m)⟩⟩
  have a : IsOpen {z ∈ S | R z} := Metric.isOpen_iff.mpr fun z hz => by
    obtain ⟨r,p,q⟩ := near hz.1
    exact ⟨r,p,fun w hw => ⟨(q w hw).1,(q w hw).2.mp hz.2⟩⟩
  have b : IsOpen {z ∈ S | ¬R z} := Metric.isOpen_iff.mpr fun z hz => by
    obtain ⟨r,p,q⟩ := near hz.1
    exact ⟨r,p,fun w hw => ⟨(q w hw).1,fun h => hz.2 ((q w hw).2.mpr h)⟩⟩
  exact (c.subset_left_of_subset_union a b (Set.disjoint_left.mpr fun z h k => k.2 h.2)
    (fun z hz => (em (R z)).imp (⟨hz,·⟩) (⟨hz,·⟩)) ⟨x,hx,hx,.refl⟩ hy).2

def definition_5_1_21 {X : Type*} [TopologicalSpace X] (S : Set X) :=
  ∃ U, IsOpen U ∧ IsPreconnected U ∧ U ⊆ S ∧ S ⊆ closure U

theorem p307_l22 {X : Type*} [TopologicalSpace X] {D : Set X} (h : definition_5_1_21 D) :
    IsPreconnected (interior D) ∧ D ⊆ closure (interior D) := by
  obtain ⟨U,o,c,a,b⟩ := h
  have i := interior_maximal a o
  exact ⟨c.subset_closure i (interior_subset.trans b),b.trans (closure_mono i)⟩

theorem example_5_1_10 (x : E n) {r : ℝ} (hr : 0 < r) :
    definition_5_1_21 (ball x r) ∧ definition_5_1_21 (closedBall x r) :=
  ⟨⟨_,isOpen_ball,(convex_ball x r).isPreconnected,Subset.rfl,subset_closure⟩,
    ⟨_,isOpen_ball,(convex_ball x r).isPreconnected,ball_subset_closedBall,
      (closure_ball x hr.ne').symm.subset⟩⟩

theorem exercise_5_1_28 (o : IsOpen (A ∪ B)) (a : Disjoint (closure A) B)
    (b : Disjoint A (closure B)) : IsOpen A ∧ IsOpen B := by
  have h : A = (A ∪ B) \ closure B := by
    ext x
    exact ⟨fun hx => ⟨Or.inl hx,Set.disjoint_left.mp b hx⟩,
      fun h => h.1.resolve_right (fun hb => h.2 (subset_closure hb))⟩
  have g : B = (A ∪ B) \ closure A := by
    ext x
    exact ⟨fun hx => ⟨Or.inr hx,Set.disjoint_left.mp a.symm hx⟩,
      fun h => h.1.resolve_left (fun ha => h.2 (subset_closure ha))⟩
  exact ⟨h.symm ▸ o.sdiff isClosed_closure,g.symm ▸ o.sdiff isClosed_closure⟩

private theorem planeRank : 1 < Module.rank ℝ (E 2) := by
  rw [← Module.finrank_eq_rank]; simp [E,p291_l19]

theorem exercise_5_1_29 :
    IsPreconnected (sphere (0 : E 2) 1) ∧ ¬p306_l10 (sphere (0 : E 2) 1) := by
  refine ⟨isPreconnected_sphere planeRank _ _,?_⟩
  have h : ∀ u v : E 2, segment ℝ u v ⊆ sphere 0 1 → u = v := by
    intro u v huv
    have a := huv (left_mem_segment ..)
    have b := huv (right_mem_segment ..)
    have c := huv (show (1/2:ℝ) • u + (1/2:ℝ) • v ∈ segment ℝ u v from
      ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩)
    rw [← smul_add] at c
    simp only [mem_sphere, dist_zero_right, norm_smul,Real.norm_eq_abs] at a b c
    norm_num at c
    have d : ‖u + v‖ = 2 := by linarith
    apply sub_eq_zero.mp; apply norm_eq_zero.mp
    nlinarith [norm_add_sq_real u v,norm_sub_sq_real u v,norm_nonneg (u-v)]
  intro k
  let x : E 2 := !₂[1,0]
  have hx : x ∈ sphere 0 1 := by
    simp only [mem_sphere,dist_zero_right]; apply lengthOfSquare (by norm_num)
    norm_num [x,Fin.sum_univ_succ]
  have same : ∀ {v}, ReflTransGen (fun u v : E 2 => segment ℝ u v ⊆ sphere 0 1) x v → x=v := by
    intro v r; induction r with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (h _ _ hs)
  have e := same (k x hx (-x) (by simpa [mem_sphere] using hx))
  have := congrArg (fun w : E 2 => w 0) e
  norm_num [x] at this

theorem exercise_5_1_30 {X : Type*} [TopologicalSpace X] {D : Set X}
    (h : definition_5_1_21 D) : IsPreconnected D := by
  obtain ⟨U,_,c,a,b⟩ := h; exact c.subset_closure a b

theorem exercise_5_1_31 (D : Set ℝ) :
    definition_5_1_21 D ↔ D = ∅ ∨ (OrdConnected D ∧ (interior D).Nonempty) := by
  constructor
  · intro h; by_cases e : interior D = ∅
    · left; have k := (p307_l22 h).2; simpa [e] using k
    · exact Or.inr ⟨(exercise_5_1_30 h).ordConnected,nonempty_iff_ne_empty.mpr e⟩
  · rintro (rfl|⟨c,i⟩)
    · exact ⟨∅,isOpen_empty,isPreconnected_empty,Subset.rfl,subset_closure⟩
    have v : Convex ℝ D := c.convex
    exact ⟨_,isOpen_interior,v.interior.isPreconnected,interior_subset,
      by rw [v.closure_interior_eq_closure_of_nonempty_interior i]; exact subset_closure⟩

abbrev LocallyConstantOnSeparatedIntervals := @p305_l10 -- 305:10-28
abbrev NoSeparatedPartition := @definition_5_1_19 -- 305:33-42
abbrev EmptyAndSingletonPreconnected := @example_5_1_8 -- 305:43-44
abbrev WholeSpacePreconnected := @example_5_1_9 -- 305:45-48
abbrev FiniteSegmentChains := @p306_l10 -- 306:10-14
abbrev OpenPolygonalCriterion := @theorem_5_1_20 -- 306:15-307:15
abbrev SegmentChainsImplyConnectedness := @p307_l16 -- 307:16-18
abbrev RegionBetweenCoreAndClosure := @definition_5_1_21 -- 307:21-23
abbrev ConnectedInteriorAndDenseCore := @p307_l22 -- 307:22-23
abbrev OpenAndClosedBallsAreRegions := @example_5_1_10 -- 307:24-25
abbrev OpenSeparatedComponents := @exercise_5_1_28 -- 312:9-11
abbrev NoNontrivialChordInCircle := @exercise_5_1_29 -- 312:12-13
abbrev RegionConnectedness := @exercise_5_1_30 -- 312:14-15
abbrev RegionsOnTheLine := @exercise_5_1_31 -- 312:16-17

end Trench.IntroductionToRealAnalysis.Chapter05

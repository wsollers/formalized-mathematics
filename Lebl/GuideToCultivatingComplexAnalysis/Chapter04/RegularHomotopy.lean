import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Sweep

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Set Metric Filter Chapter03
open scoped Topology

variable {a b : ℝ} {γ η : ℝ → ℂ} {U : Set ℂ}

theorem exercise_4_5_3 (o : IsOpen U) (f : ClosedPath γ a b) (g : ClosedPath η a b)
    (h : FreeHomotopy U (Pieces.lt f.1).le (onInterval (p052_l28 f.1))
      (onInterval (p052_l28 g.1))) :
    ContinuousMap.HomotopicWith (onInterval (p052_l28 f.1)) (onInterval (p052_l28 g.1))
      (RegularSlice U) := by
  classical
  obtain ⟨H⟩ := h
  have ab := Pieces.lt f.1
  have sub : range H ⊆ U := by
    rintro _ ⟨⟨s,t⟩,rfl⟩
    exact (H.prop' s).2 t
  obtain ⟨r,l,m⟩ := (isCompact_range H.continuous).exists_cthickening_subset_open o sub
  let ε := r/40
  have e : 0 < ε := by unfold ε; positivity
  let approximates := fun (s : unitInterval) (α : ℝ → ℂ) =>
    ClosedPath α a b ∧ ∀ t : Icc a b, dist (α t) (H (s,t)) < ε
  have approx (s : unitInterval) : ∃ α, approximates s α := by
    let u := fun t => if j : t ∈ Icc a b then H (s,⟨t,j⟩) else 0
    have i (t : Icc a b) : u t = H (s,t) := by simp only [u,dif_pos t.property]
    have c : ContinuousOn u (Icc a b) := by
      rw [continuousOn_iff_continuous_restrict]
      exact (H.continuous.comp (show Continuous (fun t : Icc a b => (s,t)) by fun_prop)).congr
        (fun t => (i t).symm)
    have j : u a = u b :=
      (i (startAt ab.le)).trans ((H.prop' s).1.trans (i (stopAt ab.le)).symm)
    obtain ⟨α,k,y⟩ := polygonApprox e ab c j
    exact ⟨α,k,fun t => by rw [← i t]; exact y _ t.property⟩
  -- Choose independent regular representatives. Only adjacent pairs are
  -- joined; there is no continuity assumption on this choice.
  let P := fun s t : unitInterval => ∀ α β, ∀ (u : approximates s α) (v : approximates t β),
    ContinuousMap.HomotopicWith (onInterval (p052_l28 u.1.1))
      (onInterval (p052_l28 v.1.1)) (RegularSlice U)
  have step (s t : unitInterval) (d : ∀ x : Icc a b, dist (H (t,x)) (H (s,x)) < ε) :
      P s t := by
    intro α β u v
    apply closeRegularLoops (ε := 3*ε) u.1 v.1
    · intro x hx z hz
      let y : Icc a b := ⟨x,hx⟩
      apply m
      apply closedBall_subset_cthickening (mem_range_self (f := ⇑H) (s,y)) r
      have J : dist (α x) (H (s,y)) < ε := u.2 y
      rw [mem_closedBall] at hz ⊢
      have scale : 40*ε = r := by unfold ε; ring
      linarith [dist_triangle z (α x) (H (s,y))]
    · intro x hx
      let y : Icc a b := ⟨x,hx⟩
      have L : dist (β x) (H (t,y)) < ε := v.2 y
      have R : dist (H (s,y)) (α x) < ε := by rw [dist_comm]; exact u.2 y
      linarith [dist_triangle4 (β x) (H (t,y)) (H (s,y)) (α x),d y]
  obtain ⟨δ,k,D⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H.continuous) ε e
  have chain : P 0 1 := by
    apply isPreconnected_univ.induction₂' P _ _ (mem_univ 0) (mem_univ 1)
    · intro s _
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s k)] with t ht
      have d (x : Icc a b) : dist (H (t,x)) (H (s,x)) < ε := by
        apply D
        rw [Prod.dist_eq,dist_self]
        exact max_lt (mem_ball.mp ht) k
      exact ⟨step s t d,step t s (fun x => by rw [dist_comm]; exact d x)⟩
    · intro s t u _ _ _ i j α β p q
      obtain ⟨ζ,w⟩ := approx t
      exact ContinuousMap.HomotopicWith.trans (i α ζ p w) (j ζ β w q)
  exact chain γ η ⟨f,fun t => by rw [H.apply_zero]; simpa [onInterval] using e⟩
    ⟨g,fun t => by rw [H.apply_one]; simpa [onInterval] using e⟩
abbrev RegularLoopHomotopy := @exercise_4_5_3

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04

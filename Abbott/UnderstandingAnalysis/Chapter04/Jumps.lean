import Abbott.UnderstandingAnalysis.Chapter04.Series

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

noncomputable def steps (u : ℕ → ℝ) := fun n => Ioi (u n)

theorem theorem_P155L035 (u : ℕ → ℝ) (n : ℕ) :
    Monotone (fun x => pulse (steps u) x n) ∧
    discontinuities (fun x => pulse (steps u) x n) = {u n} := by
  constructor
  · intro x y h
    by_cases hx : u n < x
    · simp [pulse,steps,hx,hx.trans_le h]
    · exact (show pulse (steps u) x n = 0 from if_neg hx).le.trans (pulseBounds _ _ _).1
  ext x
  change ¬ ContinuousAt _ _ ↔ x = u n
  constructor
  · intro h
    by_contra ne
    apply h
    rcases ne_iff_lt_or_gt.mp ne with e|e
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [gt_mem_nhds e] with y hy
      simp [pulse,steps,not_lt.mpr e.le,not_lt.mpr hy.le]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [lt_mem_nhds e] with y hy
      simp [pulse,steps,e,hy]
  · rintro rfl h
    have ht : Tendsto (fun y => pulse (steps u) y n) (𝓝[>] (u n)) (𝓝 (weight n)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using (if_pos hy).symm
    have e := tendsto_nhds_unique ht (h.tendsto.mono_left nhdsWithin_le_nhds)
    simp [pulse,steps,(weightPositive n).ne'] at e
abbrev SingleJump := @theorem_P155L035

theorem theorem_P155L043 (u : ℕ → ℝ) : (∀ x, Summable (pulse (steps u) x)) ∧ Monotone (series (steps u)) ∧
    discontinuities (series (steps u)) = range u := by
  let S := steps u
  have hm : ∀ n, Monotone (fun y => pulse S y n) := fun n => (theorem_P155L035 u n).1
  refine ⟨pulseSummable _,fun x y h =>
    (pulseSummable S x).tsum_le_tsum (fun n => hm n h) (pulseSummable S y),?_⟩
  ext x
  constructor
  · intro h
    by_contra hn
    apply h
    apply seriesContinuous
    intro n
    by_contra hc
    have e : x ∈ discontinuities (fun y => pulse (steps u) y n) := hc
    rw [(theorem_P155L035 u n).2] at e
    exact hn ⟨n,(show x = u n from e).symm⟩
  · rintro ⟨n,rfl⟩ hc
    have h : ∀ᶠ y in 𝓝[>] (u n), weight n ≤ series S y - series S (u n) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hxy : u n < y := hy
      have ht := ((pulseSummable S y).sub (pulseSummable S (u n))).le_tsum n
        (fun i _ => sub_nonneg.mpr (hm i hxy.le))
      rw [(pulseSummable S y).tsum_sub (pulseSummable S (u n))] at ht
      have e : pulse S y n - pulse S (u n) n = weight n := by simp [pulse,S,steps,hxy]
      rw [e] at ht
      exact ht
    have t : Tendsto (fun y => series S y - series S (u n)) (𝓝[>] (u n)) (𝓝 0) := by
      simpa using (ContinuousAt.tendsto (show ContinuousAt (series S) (u n) from hc) |>.mono_left
        (nhdsWithin_le_nhds (s := Ioi (u n)))).sub (tendsto_const_nhds (x := series S (u n)))
    exact (weightPositive n).not_ge (ge_of_tendsto t h)
abbrev StepSeries := @theorem_P155L043

theorem theorem_P155L056 {D : Set ℝ} (h : D.Countable) : ∃ f : ℝ → ℝ, Monotone f ∧ discontinuities f = D ∧
    ∀ x ∈ D, jump f x := by
  rcases D.eq_empty_or_nonempty with e|hn
  · subst D
    exact ⟨id,monotone_id,eq_empty_of_forall_notMem (fun _ h => h continuousAt_id),by simp⟩
  obtain ⟨u,rfl⟩ := h.exists_eq_range hn
  obtain ⟨_,hm,he⟩ := theorem_P155L043 u
  exact ⟨_,hm,he,fun _ hx => (exercise_4_6_5 (Or.inl hm)).mp (he.symm ▸ hx)⟩
abbrev CountableJumpConverse := @theorem_P155L056

end Abbott.UnderstandingAnalysis.Chapter04

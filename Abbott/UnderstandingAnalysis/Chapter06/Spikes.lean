import Abbott.UnderstandingAnalysis.Chapter06.Uniform

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
open scoped Classical
noncomputable def pt (n : ℕ) := 1/((n:ℝ)+1)
noncomputable def initial (n : ℕ) : Set ℝ := pt '' Iic n
noncomputable def signal (G : ℝ → ℝ) (n : ℕ) := (initial n).indicator G
noncomputable def moving (n : ℕ) (x : ℝ) := if x = pt n then (1:ℝ) else signal id n x
theorem ptPos (n : ℕ) : 0 < pt n := by unfold pt; positivity
theorem ptDec : StrictAnti pt := by
  intro n m h; exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right h 1)
theorem ptZero : Tendsto pt atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
theorem initialEvent (x : ℝ) : ∀ᶠ n in atTop, x ∈ initial n ↔ x ∈ range pt := by
  by_cases p : x ∈ range pt
  · obtain ⟨k,rfl⟩ := p
    filter_upwards [eventually_ge_atTop k] with n hn
    exact iff_of_true ⟨k,hn,rfl⟩ (mem_range_self k)
  exact Eventually.of_forall fun n => ⟨fun ⟨i,_,e⟩ => ⟨i,e⟩,fun u => (p u).elim⟩
theorem signalLimit (G : ℝ → ℝ) : Pointwise (signal G) ((range pt).indicator G) univ := by
  intro x _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [initialEvent x] with n hn
  simp [signal,indicator,hn]
theorem avoidInitial (n : ℕ) : ∀ᶠ x in 𝓝 (0:ℝ), x ∉ initial n :=
  (((finite_Iic n).image pt).isClosed.isOpen_compl.mem_nhds
    (show (0:ℝ) ∉ initial n from fun ⟨i,_,e⟩ => (ptPos i).ne' e))
theorem signalOrigin (G : ℝ → ℝ) (n : ℕ) : ContinuousAt (signal G n) 0 :=
  (continuousAt_const (y := (0:ℝ))).congr ((avoidInitial n).mono fun _ hx => (indicator_of_notMem hx G).symm)
theorem zeroOutside : (0:ℝ) ∉ range pt := fun ⟨i,e⟩ => (ptPos i).ne' e

theorem exercise_6_2_2_a : Pointwise (signal (fun _ => 1)) ((range pt).indicator (fun _ => 1)) univ ∧
    (∀ n, ContinuousAt (signal (fun _ => 1) n) 0) ∧
    ¬ ContinuousAt ((range pt).indicator (fun _ => (1:ℝ))) 0 ∧
    ¬ TendstoUniformlyOn (signal (fun _ => 1)) ((range pt).indicator (fun _ => 1)) atTop univ := by
  have h : ¬ ContinuousAt ((range pt).indicator (fun _ => (1:ℝ))) 0 := by
    intro h
    have t := h.tendsto.comp ptZero
    rw [indicator_of_notMem zeroOutside] at t
    have e : (0:ℝ) = 1 := tendsto_nhds_unique t
      (tendsto_const_nhds.congr fun n => (indicator_of_mem (mem_range_self n) _).symm)
    norm_num at e
  exact ⟨signalLimit _,signalOrigin _,h,fun u => h ((continuousWithinAt_univ _ _).mp
    (theorem_6_2_6 u trivial (Eventually.of_forall fun n => (signalOrigin _ n).continuousWithinAt)))⟩
abbrev ConstantSpikes := @exercise_6_2_2_a

theorem exercise_6_2_2_b : (∀ n, ContinuousAt (signal id n) 0) ∧
    TendstoUniformlyOn (signal id) ((range pt).indicator id) atTop univ ∧
    ContinuousAt ((range pt).indicator id) 0 := by
  have h : TendstoUniformlyOn (signal id) ((range pt).indicator id) atTop univ := by
    apply byMajorant ptZero
    refine Eventually.of_forall fun n y _ => ?_
    by_cases p : y ∈ initial n
    · have q : y ∈ range pt := image_subset_range _ _ p
      simp [signal,p,q,(ptPos n).le]
    rw [signal,indicator_of_notMem p]
    by_cases q : y ∈ range pt
    · rw [indicator_of_mem q,id_eq,zero_sub,abs_neg]
      obtain ⟨k,rfl⟩ := q
      rw [abs_of_pos (ptPos k)]
      exact ptDec.antitone (le_of_not_ge fun u => p ⟨k,u,rfl⟩)
    simp [q,(ptPos n).le]
  exact ⟨signalOrigin _,h,(continuousWithinAt_univ _ _).mp (theorem_6_2_6 h trivial
    (Eventually.of_forall fun n => (signalOrigin _ n).continuousWithinAt))⟩
abbrev ShrinkingSpikes := @exercise_6_2_2_b

theorem exercise_6_2_2_c : Pointwise moving ((range pt).indicator id) univ ∧ (∀ n, ContinuousAt (moving n) 0) ∧
    ContinuousAt ((range pt).indicator id) 0 ∧
    ¬ TendstoUniformlyOn moving ((range pt).indicator id) atTop univ := by
  refine ⟨fun x hx => (signalLimit id x hx).congr' ?_,fun n => (signalOrigin id n).congr ?_,
    exercise_6_2_2_b.2.2,fun h => ?_⟩
  · by_cases p : x ∈ range pt
    · obtain ⟨k,rfl⟩ := p
      filter_upwards [eventually_gt_atTop k] with n hn using (if_neg (ptDec hn).ne').symm
    exact Eventually.of_forall fun n => (if_neg (show x ≠ pt n from fun e => p ⟨n,e.symm⟩)).symm
  · filter_upwards [avoidInitial n] with y hy
    exact (if_neg (show y ≠ pt n from fun e => hy ⟨n,show n ≤ n from le_rfl,e.symm⟩)).symm
  obtain ⟨n,hn,k⟩ := ((ptZero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
    (Metric.tendstoUniformlyOn_iff.mp h (1/2) (by norm_num))).exists
  have t := k (pt n) trivial
  simp [Real.dist_eq,moving] at t
  linarith [(abs_lt.mp t).1]
abbrev MovingSpikes := @exercise_6_2_2_c

end Abbott.UnderstandingAnalysis.Chapter06

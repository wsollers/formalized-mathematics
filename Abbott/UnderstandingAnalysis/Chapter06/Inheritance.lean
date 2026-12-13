import Abbott.UnderstandingAnalysis.Chapter06.Spikes
import Mathlib.Analysis.Real.Cardinality
import Abbott.UnderstandingAnalysis.Chapter06.Examples
import Abbott.UnderstandingAnalysis.Chapter04.Series

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
open Chapter04 Chapter03
open scoped Classical
def badSet (F : ℝ → ℝ) (A : Set ℝ) := {y ∈ A | ¬ ContinuousWithinAt F A y}
theorem persists (h : TendstoUniformlyOn f F atTop A) (p : x ∈ badSet F A) :
    ∀ᶠ n in atTop, x ∈ badSet (f n) A := by
  by_contra q
  apply p.2
  apply continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt p.1
  intro u hu
  by_contra e
  apply q
  filter_upwards [h u hu] with n hn
  exact ⟨p.1,fun hc => e ⟨A,self_mem_nhdsWithin,f n,hc,hn⟩⟩

theorem exercise_6_2_6_a_pointwise : Pointwise (fun n x => x^n) spike (Icc 0 1) ∧
    (∀ n : ℕ, UniformContinuousOn (fun x : ℝ => x^n) (Icc 0 1)) ∧
    ¬ UniformContinuousOn spike (Icc 0 1) :=
  ⟨example_6_2_2_ii,exercise_6_2_14_b.1,fun h => theorem_P185L017 (h.continuousOn _ (by norm_num))⟩
abbrev LostUniformContinuity := @exercise_6_2_6_a_pointwise

theorem exercise_6_2_6_b_pointwise : Pointwise (fun n x => min (n:ℝ) x) id (Ici 0) ∧
    (∀ n : ℕ, ∀ y ∈ Ici (0:ℝ), |min (n:ℝ) y| ≤ n) ∧ ¬ ∃ M, ∀ y ∈ Ici (0:ℝ), |y| ≤ M := by
  refine ⟨fun y _ => tendsto_const_nhds.congr' ?_,fun n y hy => ?_,?_⟩
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y)] with n hn
    exact (min_eq_right hn).symm
  · rw [abs_of_nonneg (le_min (Nat.cast_nonneg n) hy)]; exact min_le_left _ _
  rintro ⟨M,h⟩
  have t := h (|M|+1) (by simp; positivity)
  linarith [le_abs_self M,le_abs_self (|M|+1)]
abbrev LostBound := @exercise_6_2_6_b_pointwise

theorem exercise_6_2_6_c : (∀ n, (discontinuities (signal id n)).Finite) ∧
    TendstoUniformlyOn (signal id) ((range pt).indicator id) atTop univ ∧
    (discontinuities ((range pt).indicator id)).Infinite := by
  refine ⟨fun n => ((finite_Iic n).image pt).subset ?_,exercise_6_2_2_b.2.1,
    (infinite_range_of_injective ptDec.injective).mono ?_⟩
  · intro y hy
    by_contra hn
    apply hy
    have t : ∀ᶠ z in 𝓝 y, z ∉ initial n := ((finite_Iic n).image pt).isClosed.isOpen_compl.mem_nhds hn
    exact (continuousAt_const (y := (0:ℝ))).congr (t.mono fun _ p => (indicator_of_notMem p id).symm)
  rintro _ ⟨n,rfl⟩ h
  have t : ContinuousAt ((range pt).indicator id) (pt n) := h
  have q := ((countable_range pt).dense_compl ℝ) (pt n)
  haveI := mem_closure_iff_nhdsWithin_neBot.mp q
  have e : (range pt).indicator id (pt n) = 0 := tendsto_nhds_unique
    (t.tendsto.mono_left (nhdsWithin_le_nhds (s := (range pt)ᶜ))) (tendsto_const_nhds.congr'
      (eventually_mem_nhdsWithin.mono fun y hy => (indicator_of_notMem hy id).symm))
  rw [indicator_of_mem (mem_range_self n),id_eq] at e
  exact (ptPos n).ne' e
abbrev InfiniteDiscontinuities := @exercise_6_2_6_c

theorem exercise_6_2_6_d (h : TendstoUniformlyOn f F atTop A) {M : ℕ}
    (k : ∀ n, ∀ S : Finset ℝ, (S : Set ℝ) ⊆ badSet (f n) A → S.card < M)
    (S : Finset ℝ) (hs : (S : Set ℝ) ⊆ badSet F A) : S.card < M := by
  obtain ⟨n,hn⟩ := ((eventually_all_finite S.finite_toSet).mpr fun y hy => persists h (hs hy)).exists
  exact k n S (fun _ p => hn _ p)
abbrev FixedDiscontinuityBound := @exercise_6_2_6_d

theorem exercise_6_2_6_d_pointwise : (∀ n : ℕ, ContinuousOn (fun x : ℝ => x^n) (Icc 0 1)) ∧
    Pointwise (fun n x => x^n) spike (Icc 0 1) ∧ 1 ∈ badSet spike (Icc 0 1) :=
  ⟨fun n => (continuous_id.pow n).continuousOn,example_6_2_2_ii,by norm_num,theorem_P185L017⟩
abbrev LostFixedBound := @exercise_6_2_6_d_pointwise

theorem exercise_6_2_6_e (h : TendstoUniformlyOn f F atTop A) (k : ∀ n, (badSet (f n) A).Countable) :
    (badSet F A).Countable := by
  apply (countable_iUnion k).mono
  intro y hy
  exact mem_iUnion.mpr (persists h hy).exists
abbrev CountableDiscontinuities := @exercise_6_2_6_e

theorem exercise_6_2_6_e_pointwise : ∃ f : ℕ → ℝ → ℝ, Pointwise f dirichlet univ ∧
    (∀ n, (discontinuities (f n)).Finite) ∧ Uncountable (discontinuities dirichlet) := by
  obtain ⟨u,hu⟩ := exists_surjective_nat ℚ
  let S := fun n : ℕ => (fun i => (u i : ℝ)) '' Iic n
  refine ⟨fun n => (S n).indicator (fun _ => 1),fun y _ => ?_,fun n => ?_,?_⟩
  · apply tendsto_const_nhds.congr'
    by_cases p : y ∈ RationalPoints
    · obtain ⟨q,rfl⟩ := p
      obtain ⟨i,rfl⟩ := hu q
      filter_upwards [eventually_ge_atTop i] with n hn
      rw [indicator_of_mem (show (u i : ℝ) ∈ S n from ⟨i,hn,rfl⟩)]
      exact if_pos (mem_range_self _)
    exact Eventually.of_forall fun n => by
      dsimp only
      rw [indicator_of_notMem (show y ∉ S n from fun ⟨i,_,e⟩ => p ⟨u i,e⟩)]
      exact if_neg p
  · have s : (S n).Finite := (finite_Iic n).image _
    apply s.subset
    intro y hy
    by_contra p
    exact hy ((continuousAt_const (y := (0:ℝ))).congr
      ((show ∀ᶠ z in 𝓝 y, z ∉ S n from s.isClosed.isOpen_compl.mem_nhds p).mono
        fun z hz => (indicator_of_notMem hz (fun _ => 1)).symm))
  rw [theorem_P152L009.1]; exact Uncountable.of_equiv ℝ (Equiv.Set.univ ℝ).symm
abbrev LostCountability := @exercise_6_2_6_e_pointwise

end Abbott.UnderstandingAnalysis.Chapter06

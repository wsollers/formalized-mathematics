import Bruckner.ElementaryRealAnalysis.Chapter05.UniformExercisesUnions
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! §5.10, Exercise 7. Uniform extension to the closure does not imply
uniform extension to the line on an arbitrary unbounded domain. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set

abbrev exercise_5_10_7_definition (A B : Set ℝ) (f g : ℝ → ℝ) : Prop :=
  A ⊆ B ∧ EqOn g f A

abbrev IsFunctionExtension := exercise_5_10_7_definition

variable {A : Set ℝ} {f : ℝ → ℝ}

theorem exercise_5_10_7_a (hA : IsClosed A) (hf : ContinuousOn f A) :
    ∃ g : ℝ → ℝ, IsFunctionExtension A univ f g ∧ ContinuousOn g univ := by
  let F : C(A, ℝ) := ⟨A.restrict f, hf.restrict⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA F
  refine ⟨g, ⟨subset_univ _, ?_⟩, g.continuous.continuousOn⟩
  intro x hx
  exact congrArg (fun u : C(A, ℝ) => u ⟨x, hx⟩) hg

abbrev ClosedSetContinuousExtensionToLine := @exercise_5_10_7_a

theorem exercise_5_10_7_b (hf : UniformContinuousOn f A) :
    ∃ g : ℝ → ℝ, IsFunctionExtension A (closure A) f g ∧
      UniformContinuousOn g (closure A) := by
  have hsub : A ⊆ closure A := subset_closure
  have hi := (isUniformEmbedding_set_inclusion hsub).isUniformInducing
  have hd := (denseRange_inclusion_iff hsub).mpr subset_rfl
  let u := (hi.isDenseInducing hd).extend (A.restrict f)
  let g := Function.extend (Subtype.val : closure A → ℝ) u f
  have hg (x : closure A) : g x = u x := Subtype.val_injective.extend_apply u f x
  refine ⟨g, ⟨hsub, ?_⟩, ?_⟩
  · intro x hx
    exact (hg (inclusion hsub ⟨x, hx⟩)).trans (uniformly_extend_of_ind hi hd hf.restrict ⟨x, hx⟩)
  · rw [uniformContinuousOn_iff_restrict, show (closure A).restrict g = u from funext hg]
    exact uniformContinuous_uniformly_extend hi hd hf.restrict

abbrev UniformExtensionToClosure := @exercise_5_10_7_b

-- One fixed mesh works on every translate of the unit interval.
private theorem boundedUnitIncrements {g : ℝ → ℝ} (hg : UniformContinuousOn g univ) :
    ∃ M : ℝ, ∀ x : ℝ, g (x + 1) - g x ≤ M := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp (uniformContinuousOn_univ.mp hg)
    1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨∑ _i ∈ Finset.range (n + 1), (1 : ℝ), fun x => ?_⟩
  let u (k : ℕ) := x + (k : ℝ) / ((n : ℝ) + 1)
  have hstep (k : ℕ) : dist (g (u k)) (g (u (k + 1))) ≤ 1 := by
    have hd : u (k + 1) - u k = 1 / ((n : ℝ) + 1) := by
      simp only [u, Nat.cast_add, Nat.cast_one, add_div]
      ring
    apply le_of_lt
    apply h
    rw [dist_comm, Real.dist_eq, hd, abs_of_pos (by positivity)]
    exact hn
  have hb : dist (g (u 0)) (g (u (n + 1))) ≤ ∑ _i ∈ Finset.range (n + 1), (1 : ℝ) :=
    dist_le_range_sum_of_dist_le (f := fun k => g (u k)) (n + 1)
      (d := fun _ => 1) (fun {k} _ => hstep k)
  have hzero : u 0 = x := by simp [u]
  have hone : u (n + 1) = x + 1 := by
    simp only [u, Nat.cast_add, Nat.cast_one, div_self (show (n : ℝ) + 1 ≠ 0 by positivity)]
  rw [hzero, hone, dist_comm, Real.dist_eq] at hb
  exact (le_abs_self _).trans hb

/-- Part (c) as printed is false. All maps on the natural numbers are
uniformly continuous there, but the square has unbounded unit increments. -/
theorem exercise_5_10_7_c_counterexample :
    (range (fun n : ℕ => (n : ℝ))).Nonempty ∧
    UniformContinuousOn (fun x : ℝ => x ^ 2) (range (fun n : ℕ => (n : ℝ))) ∧
    ¬ ∃ g : ℝ → ℝ, IsFunctionExtension (range (fun n : ℕ => (n : ℝ))) univ
      (fun x => x ^ 2) g ∧ UniformContinuousOn g univ := by
  refine ⟨⟨_, mem_range_self 0⟩, note_5_6_5_unbounded.2.2 _, ?_⟩
  rintro ⟨g, ⟨_, heq⟩, hg⟩
  have hcast (m : ℕ) : g m = (m : ℝ) ^ 2 := heq (mem_range_self m)
  obtain ⟨M, hM⟩ := boundedUnitIncrements hg
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hb := hM n
  rw [← Nat.cast_succ, hcast, hcast, Nat.cast_succ, add_sq] at hb
  linarith [show (0 : ℝ) ≤ n by positivity]

abbrev NoUniformExtensionOfSquaresOnNaturals := exercise_5_10_7_c_counterexample

/-- Corrected (c): on a bounded domain, extend continuously from the
closure, then keep the values constant outside an enclosing interval. -/
theorem exercise_5_10_7_c_corrected (hb : Bornology.IsBounded A) (hf : UniformContinuousOn f A) :
    ∃ g : ℝ → ℝ, IsFunctionExtension A univ f g ∧ UniformContinuousOn g univ := by
  obtain ⟨a, b, hab, hsub⟩ := Chapter04.p269_l20 hb
  obtain ⟨u, ⟨_, hu⟩, huc⟩ := exercise_5_10_7_b hf
  obtain ⟨v, ⟨_, hv⟩, hvc⟩ := exercise_5_10_7_a isClosed_closure huc.continuousOn
  have hvI := theorem_5_48 (hvc.mono (subset_univ (Icc a b)))
  refine ⟨(Icc a b).restrict v ∘ projIcc a b hab.le, ⟨subset_univ _, ?_⟩,
    (hvI.restrict.comp (LipschitzWith.projIcc hab.le).uniformContinuous).uniformContinuousOn⟩
  intro x hx
  rw [Function.comp_apply, projIcc_of_mem hab.le (hsub hx)]
  exact (hv (subset_closure hx)).trans (hu hx)

abbrev BoundedDomainUniformExtensionToLine := @exercise_5_10_7_c_corrected

theorem exercise_5_10_7_d :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ioo 0 1) ∧
      ¬ ∃ g : ℝ → ℝ, IsFunctionExtension (Ioo 0 1) (Icc 0 1) f g ∧
        ContinuousOn g (Icc 0 1) := by
  refine ⟨fun x => 1 / x, example_5_45.1, ?_⟩
  rintro ⟨g, ⟨hsub, heq⟩, hg⟩
  exact example_5_45.2 (((theorem_5_48 hg).mono hsub).congr heq)

abbrev ReciprocalHasNoContinuousClosedIntervalExtension := exercise_5_10_7_d

end Bruckner.ElementaryRealAnalysis.Chapter05

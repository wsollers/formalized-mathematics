import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Extensions

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

variable [MetricSpace X] [CompactSpace X] {S : Set (BoundedContinuousFunction X ℂ)}

theorem exercise_7_19_sequence
    (H : ¬ UniformEquicontinuous (fun f : S => (f.val : X → ℂ))) :
    ∃ u : ℕ → S, ∀ k : ℕ → ℕ, StrictMono k →
      ¬ UniformEquicontinuous (fun n => ((u (k n)).val : X → ℂ)) ∧
      ¬ ∃ f, TendstoUniformly (fun n => ((u (k n)).val : X → ℂ)) f atTop := by
  rw [Metric.uniformEquicontinuous_iff] at H
  push Not at H
  obtain ⟨ε,p,R⟩ := H
  choose x y D u L using fun n : ℕ => R (1/(n+1:ℝ)) (by positivity)
  refine ⟨u,fun k K => ?_⟩
  have A : ¬ UniformEquicontinuous (fun n => ((u (k n)).val : X → ℂ)) := by
    intro E
    obtain ⟨δ,q,B⟩ := Metric.uniformEquicontinuous_iff.mp E ε p
    have T : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => (lt_add_one _).le)
        tendsto_natCast_atTop_atTop)
    obtain ⟨n,N⟩ := ((T.comp K.tendsto_atTop).eventually (gt_mem_nhds q)).exists
    exact (L (k n)).not_gt (B _ _ ((D (k n)).trans N) n)
  exact ⟨A,fun ⟨_,T⟩ => A (theorem_7_24 (fun n => (u (k n)).val.continuous) T)⟩
noncomputable abbrev NoEquicontinuousSubsequence := @exercise_7_19_sequence

theorem exercise_7_19 :
    IsCompact S ↔ IsClosed S ∧ (∀ x, ∃ M : ℝ, ∀ f : S, ‖f.val x‖ < M) ∧
      UniformEquicontinuous (fun f : S => (f.val : X → ℂ)) := by
  constructor
  · intro C
    refine ⟨C.isClosed,fun x => ?_,?_⟩
    · obtain ⟨M,H⟩ := C.exists_bound_of_continuousOn
        (show Continuous (fun f : BoundedContinuousFunction X ℂ => f x) by fun_prop).continuousOn
      exact ⟨M+1,fun f => (H _ f.2).trans_lt (lt_add_one _)⟩
    by_contra h
    obtain ⟨u,U⟩ := exercise_7_19_sequence h
    obtain ⟨f,_,k,K,T⟩ := C.tendsto_subseq (fun n => (u n).2)
    exact (U k K).2 ⟨f,BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp T⟩
  rintro ⟨C,B,E⟩
  obtain ⟨M,H⟩ := theorem_7_25_bound B E
  exact BoundedContinuousFunction.arzela_ascoli₂ _ (isCompact_closedBall (0:ℂ) M) S C
    (fun f x h => by simpa [Metric.mem_closedBall] using (H ⟨f,h⟩ x).le) E.equicontinuous
noncomputable abbrev CompactFamilies := @exercise_7_19
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07

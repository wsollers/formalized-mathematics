import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Continuity
import Mathlib.Topology.Sequences

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

variable [NormedAddCommGroup Y] {u : ℕ → X → Y}

def definition_7_19 (u : ℕ → X → Y) := ∀ x, ∃ M : ℝ, ∀ n, ‖u n x‖ < M
noncomputable abbrev PointwiseBounded := @definition_7_19

def definition_7_19_uniform (u : ℕ → X → Y) := ∃ M : ℝ, ∀ n x, ‖u n x‖ < M
noncomputable abbrev UniformlyBoundedSequence := @definition_7_19_uniform

theorem countable_restriction [ProperSpace Y] (H : PointwiseBounded u) (S : s.Countable) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ x ∈ s, ∃ y, Tendsto (fun n => u (k n) x) atTop (𝓝 y) := by
  choose M B using H
  letI := S.to_subtype
  let K := fun x : s => Metric.closedBall (0:Y) (M x)
  have C : IsCompact (Set.pi univ K) := isCompact_univ_pi fun x => isCompact_closedBall _ _
  let v := fun (n : ℕ) (x : s) => u n x
  obtain ⟨f,_,k,h,T⟩ := C.tendsto_subseq (x := v) (fun n x _ => by
    simpa [K,Metric.mem_closedBall,v] using (B x n).le)
  exact ⟨k,h,fun x hx => ⟨_,tendsto_pi_nhds.mp T ⟨x,hx⟩⟩⟩
noncomputable abbrev CountableRestrictionSelection := @countable_restriction

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07

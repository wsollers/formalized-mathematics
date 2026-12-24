import Tao.Analysis2.Chapter08.NonnegativeMaps
import Tao.Analysis2.Chapter08.SimpleFunctions
import Tao.Analysis2.Chapter08.DyadicLimits

/-! Lemma 8.1.5 and Exercise 8.1.3. An open superlevel set of
the dyadic approximation is a finite union of closed superlevel
sets of the original function. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Filter Topology
open scoped Classical ENNReal

variable {n : ℕ} {Ω : Set (Coordinates n)} {f : Coordinates n → ℝ≥0∞}

theorem p185_l08 (hf : NonnegativeMeasurable Ω f) (k : ℕ) :
    SimpleOn Ω (fun x => dyadicApprox k (f x)) := by
  refine p180_l17.mpr ⟨lemma_7_5_8.mpr ?_,grid k,fun _ _ => (dyadicBounds _ _).1⟩
  intro a
  let S := (grid k).filter fun r => a < r
  let E (r : S) := {x ∈ Ω | ENNReal.ofReal r.val ≤ f x}
  have he : Ω ∩ (fun x => dyadicApprox k (f x)) ⁻¹' Ioi a = ⋃ r, E r := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨hx,hx'⟩
      obtain ⟨hg,ht⟩ := dyadicBounds k (f x)
      exact ⟨⟨_,Finset.mem_filter.mpr ⟨hg,hx'⟩⟩,hx,ht⟩
    · rintro ⟨r,hx,ht⟩
      obtain ⟨hg,hr⟩ := Finset.mem_filter.mp r.property
      exact ⟨hx,hr.trans_le (dyadicGreatest hg ht)⟩
  rw [he]
  exact (lemma_7_4_4_d E fun r => closedSuperlevel hf _).1

abbrev DyadicStagesAreSimple := @p185_l08

theorem lemma_8_1_5 (hf : NonnegativeMeasurable Ω f) :
    ∃ s : ℕ → Coordinates n → ℝ, (∀ k, SimpleOn Ω (s k)) ∧
      ∀ x ∈ Ω, (∀ k, 0 ≤ s k x) ∧ Monotone (fun k => s k x) ∧
        (∀ k, ENNReal.ofReal (s k x) ≤ f x) ∧
        (⨆ k, ENNReal.ofReal (s k x)) = f x ∧
        Tendsto (fun k => ENNReal.ofReal (s k x)) atTop (𝓝 (f x)) :=
  ⟨fun k x => dyadicApprox (k+1) (f x),fun k => p185_l08 hf (k+1),
    fun x _ => ⟨fun _ => gridNonnegative (dyadicBounds _ _).1,
      fun _ _ h => dyadicIncreasing (f x) (Nat.succ_le_succ h),
      fun _ => (dyadicBounds _ _).2,dyadicSup _,p185_l07 _⟩⟩

abbrev IncreasingSimpleApproximants := @lemma_8_1_5
abbrev exercise_8_1_3 := @lemma_8_1_5
abbrev VerifyIncreasingSimpleApproximants := @exercise_8_1_3

end

end Tao.Analysis2.Chapter08

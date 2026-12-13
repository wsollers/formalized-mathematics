import Abbott.UnderstandingAnalysis.Chapter07.Oscillation
import Mathlib.Topology.Connected.LocallyConnected

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

variable {α : ℝ}

theorem exercise_7_6_9_disjoint (h : volume (Chapter06.badSet f (Icc a b)) = 0) (p : 0 < α)
    (e : 0 < ε) : ∃ t : Finset (Set ℝ),
      loud f (Icc a b) α ⊆ ⋃ s ∈ t, s ∧
      (∀ s ∈ t, IsOpen s ∧ OrdConnected s) ∧
      (t : Set (Set ℝ)).PairwiseDisjoint id ∧
      ∑ s ∈ t, volume s < ENNReal.ofReal ε := by
  classical
  let K := loud f (Icc a b) α
  have k : IsCompact K := isCompact_Icc.of_isClosed_subset (exercise_7_6_8 isClosed_Icc)
    (fun _ hz => hz.1)
  have v : volume K = 0 := measure_mono_null (exercise_7_6_7_a p) h
  obtain ⟨U,r,o,w⟩ := K.exists_isOpen_lt_of_lt (ENNReal.ofReal ε)
    (v.trans_lt (ENNReal.ofReal_pos.mpr e))
  let C := connectedComponentIn U
  have c : K ⊆ ⋃ x, C x := fun x hx => mem_iUnion.mpr ⟨x,mem_connectedComponentIn (r hx)⟩
  obtain ⟨s,t⟩ := k.elim_finite_subcover C (fun _ => o.connectedComponentIn) c
  let T := s.image C
  have j : ∀ A ∈ T, IsOpen A ∧ OrdConnected A ∧ A ⊆ U := by
    intro A hA
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hA
    exact ⟨o.connectedComponentIn,isPreconnected_connectedComponentIn.ordConnected,
      connectedComponentIn_subset _ _⟩
  have d : (T : Set (Set ℝ)).PairwiseDisjoint id := by
    intro A ha B hb ne
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    exact disjoint_left.mpr fun z hz hy => ne
      ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hy).symm)
  refine ⟨T,?_,fun A hA => ⟨(j A hA).1,(j A hA).2.1⟩,d,?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (t hx)
    exact mem_iUnion₂.mpr ⟨C y,Finset.mem_image_of_mem C hy,hxy⟩
  · have q : (⋃ A ∈ T, id A) ⊆ U := iUnion₂_subset fun A hA => (j A hA).2.2
    have m := (measure_mono q).trans_lt w
    rw [measure_biUnion_finset d (fun A hA => (j A hA).1.measurableSet)] at m
    exact m
abbrev DisjointLevelCover := @exercise_7_6_9_disjoint

end Abbott.UnderstandingAnalysis.Chapter07

import Abbott.UnderstandingAnalysis.Chapter07.NullSets
import Abbott.UnderstandingAnalysis.Chapter07.Properties
import Bruckner.ElementaryRealAnalysis.Chapter08.Volterra

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

open Bruckner.ElementaryRealAnalysis.Chapter05 (RealCharacteristic)
open Bruckner.ElementaryRealAnalysis.Chapter06
open scoped Classical
theorem transferRI (h : RiemannIntegrable f a b) (k : EqOn g f (Icc a b)) :
    RiemannIntegrable g a b := by
  obtain ⟨r,⟨K,u⟩,_⟩ := riemannFacts h
  apply (theorem_7_6_5 r ⟨K,fun z hz => by rw [k hz]; exact u z hz⟩).mpr
  apply measure_mono_null _ (badNull h)
  intro z hz
  exact ⟨hz.1,fun v => hz.2 (v.congr (fun _ hy => k hy) (k hz.1))⟩

theorem exercise_7_3_4_b : ∃ f g : ℝ → ℝ, StrictMonoOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
    RiemannIntegrable g 0 1 ∧ ¬ RiemannIntegrable (g ∘ f) 0 1 := by
  have w : ∀ z : ℝ, ∃ u ∈ cantorSet, z ∈ Icc (0:ℝ) 1 → CantorFunction u = z := by
    intro z
    by_cases e : z ∈ Icc (0:ℝ) 1
    · obtain ⟨u,hu,t⟩ := (show z ∈ CantorFunction '' cantorSet by rw [exercise_6_5_11_d.1]; exact e)
      exact ⟨u,hu,fun _ => t⟩
    obtain ⟨u,hu,_⟩ := (show (0:ℝ) ∈ CantorFunction '' cantorSet by rw [exercise_6_5_11_d.1]; simp)
    exact ⟨u,hu,fun p => (e p).elim⟩
  choose v hv t using w
  let S := cantorSet ∩ CantorFunction ⁻¹' RationalPoints
  have q (z) := cantorSet_subset_unitInterval (hv z)
  have s : volume (closure S) = 0 :=
    measure_mono_null (closure_minimal inter_subset_left isClosed_cantorSet) exercise_7_6_4
  refine ⟨v,RealCharacteristic S,?_,fun z _ => q z,⟨_,charRI s zero_lt_one⟩,fun h => example_7_3_3 (transferRI h ?_)⟩
  · intro x hx y hy l
    by_contra! e
    have k := exercise_6_5_11_b (q y) (q x) e
    rw [t y hy,t x hx] at k
    exact l.not_ge k
  intro x hx
  have r : v x ∈ S ↔ x ∈ RationalPoints := by simp [S,hv,t x hx]
  by_cases e : x ∈ RationalPoints
  · exact (indicator_of_mem e (fun _ => (1:ℝ))).trans (indicator_of_mem (r.mpr e) (fun _ => (1:ℝ))).symm
  exact (indicator_of_notMem e (fun _ => (1:ℝ))).trans (indicator_of_notMem (mt r.mp e) (fun _ => (1:ℝ))).symm
abbrev IncreasingInnerFailure := @exercise_7_3_4_b

theorem exercise_7_3_4_c : ∃ f g : ℝ → ℝ, RiemannIntegrable f 0 1 ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
    Monotone g ∧ ¬ RiemannIntegrable (g ∘ f) 0 1 := by
  let w := RealCharacteristic (Ioi (0:ℝ))
  refine ⟨Chapter04.thomae,w,⟨_,theorem_P235L001⟩,fun z _ => popcornBounds z,?_,
    fun h => example_7_3_3 (transferRI h ?_)⟩
  · intro x y h
    simp only [w,RealCharacteristic,Bruckner.ElementaryRealAnalysis.Chapter05.p318_l29,indicator,mem_Ioi]
    split_ifs <;> linarith
  intro z _
  by_cases k : z ∈ RationalPoints
  · obtain ⟨q,rfl⟩ := k
    have p : (q:ℝ) ∈ RationalPoints := mem_range_self q
    exact (indicator_of_mem p (fun _ => (1:ℝ))).trans (indicator_of_mem
      (show Chapter04.thomae q ∈ Ioi 0 from (Chapter04.theorem_P125L054 q).1) (fun _ => (1:ℝ))).symm
  exact (indicator_of_notMem k (fun _ => (1:ℝ))).trans (indicator_of_notMem
    (show Chapter04.thomae z ∉ Ioi 0 by rw [popcornZero z k]; simp) (fun _ => (1:ℝ))).symm
abbrev IncreasingOuterFailure := @exercise_7_3_4_c

theorem exercise_7_3_4_a : ∃ f g : ℝ → ℝ, RiemannIntegrable f 0 1 ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
    RiemannIntegrable g 0 1 ∧ ¬ RiemannIntegrable (g ∘ f) 0 1 := by
  obtain ⟨u,v,h,k,m,w⟩ := exercise_7_3_4_c
  exact ⟨u,v,h,k,exercise_7_2_7 zero_lt_one (m.monotoneOn _),w⟩
abbrev CompositionFailure := @exercise_7_3_4_a

theorem exercise_7_6_13_b (h : RiemannIntegrable g a b) (k : ContinuousOn f (g '' Icc a b))
    (s : GloballyBoundedOn (f ∘ g) (Icc a b)) : RiemannIntegrable (f ∘ g) a b := by
  apply (theorem_7_6_5 (riemannFacts h).1 s).mpr
  apply measure_mono_null _ (badNull h)
  intro z hz
  exact ⟨hz.1,fun u => hz.2 ((k _ (mem_image_of_mem _ hz.1)).comp u (mapsTo_image _ _))⟩
abbrev ContinuousComposition := @exercise_7_6_13_b

theorem exercise_7_6_13_b_exception : ∃ g : ℝ → ℝ, RiemannIntegrable g 0 1 ∧ ContinuousOn (fun z => 1/z) (g '' Icc 0 1) ∧
    ¬ RiemannIntegrable (fun z => 1/g z) 0 1 := by
  obtain ⟨u,h,k,p⟩ := exercise_8_6_3
  refine ⟨u,h,continuousOn_const.div continuousOn_id ?_,p⟩
  rintro _ ⟨z,hz,rfl⟩; exact k z hz
abbrev UnboundedComposition := @exercise_7_6_13_b_exception

theorem exercise_7_6_13_a (h : RiemannIntegrable f a b) (k : RiemannIntegrable g a b) :
    RiemannIntegrable (fun z => f z*g z) a b := exercise_8_6_2 h k
abbrev ProductViaContinuity := @exercise_7_6_13_a

end Abbott.UnderstandingAnalysis.Chapter07

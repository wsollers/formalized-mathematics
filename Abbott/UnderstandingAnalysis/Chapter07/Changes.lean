import Abbott.UnderstandingAnalysis.Chapter07.Spikes
import Abbott.UnderstandingAnalysis.Chapter07.Properties

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

theorem finiteChange {S : Set ℝ} (s : S.Finite) (k : ∀ z ∉ S, g z = f z)
    (h : RiemannIntegrable f a b) :
    RiemannIntegrable g a b ∧ (∫ z in a..b, g z) = (∫ z in a..b, f z) := by
  let w := fun z => g z-f z
  have u : GloballyBoundedOn w (Icc a b) := by
    obtain ⟨m,hm⟩ := (s.image (fun z => |w z|)).bddAbove
    refine ⟨max m 0,fun z _ => ?_⟩
    by_cases e : z ∈ S
    · exact (hm (mem_image_of_mem _ e)).trans (le_max_left _ _)
    simp [w,k z e]
  have v (z : ℝ) (hz : z ∉ S) : w z = 0 := sub_eq_zero.mpr (k z hz)
  have t := sparseRI (riemannFacts h).1 s.isClosed (s.countable.measure_zero _) u v
  have q := theorem_7_4_2_i t h
  rw [nullSupport (s.countable.measure_zero _) v a b,zero_add] at q
  simpa [w] using q

theorem exercise_7_3_7_a {S : Set ℝ} (s : S.Finite) (k : ∀ z ∉ S, g z = f z)
    (h : RiemannIntegrable f a b) : RiemannIntegrable g a b := (finiteChange s k h).1
abbrev FiniteModification := @exercise_7_3_7_a

noncomputable def hole (z : ℝ) : ℝ := if z = 1 then 0 else 1
noncomputable def raised (z : ℝ) : ℝ := if z = 1 then 2 else 1
theorem changeOne (h : ∀ z ≠ 1, f z = 1) (r : a < b) : HasRiemannIntegral f a b (b-a) := by
  obtain ⟨v,t⟩ := finiteChange (f := fun _ => 1) (finite_singleton 1) h (theorem_7_2_9 r continuousOn_const)
  exact (riemannIntegral_iff v).mpr (by simpa using t.symm)

theorem example_7_3_1 : HasRiemannIntegral hole 0 2 2 := by
  simpa using changeOne (f := hole) (fun z hz => if_neg hz) (by norm_num : (0:ℝ)<2)
abbrev IsolatedHole := @example_7_3_1

theorem raisedValue : HasRiemannIntegral raised 0 1 1 := by
  simpa using changeOne (f := raised) (fun z hz => if_neg hz) zero_lt_one

theorem exercise_7_3_1_a (h : IntervalPartition 0 1 n p) : LowerSum raised n p = 1 := by
  have k (i : ℕ) (hi : i < n) : p i < 1 := by
    have u (j : ℕ) (hj : i < j) (v : j ≤ n) : p i < p j := by
      induction j with
      | zero => omega
      | succ j ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|w
        · exact h.2.2.2 _ v
        exact (ih w (by omega)).trans (h.2.2.2 _ v)
    exact (u n hi le_rfl).trans_eq h.2.2.1
  calc
    _ = ∑ i ∈ Finset.range n, (p (i+1)-p i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have v := Finset.mem_range.mp hi
      have l : IsLeast (raised '' Icc (p i) (p (i+1))) 1 := by
        refine ⟨⟨_,left_mem_Icc.mpr (h.2.2.2 i v).le,if_neg (k i v).ne⟩,?_⟩
        rintro _ ⟨z,_,rfl⟩; unfold raised; split <;> norm_num
      rw [l.csInf_eq,mul_one]
    _ = _ := by rw [Finset.sum_range_sub,h.2.1,h.2.2.1,sub_zero]
abbrev RaisedLower := @exercise_7_3_1_a

theorem exercise_7_3_1_c (e : 0 < ε) : ∃ n p, IntervalPartition 0 1 n p ∧ UpperSum raised n p < 1+ε := by
  have t : RiemannIntegrable raised 0 1 := ⟨_,raisedValue⟩
  obtain ⟨n,p,hp,k⟩ := (theorem_7_2_8 zero_lt_one (riemannFacts t).2.1).mp t ε e
  exact ⟨n,p,hp,by linarith [exercise_7_3_1_a hp]⟩
abbrev RaisedUpper := @exercise_7_3_1_c

theorem exercise_7_3_1_b : ∃ n p, IntervalPartition 0 1 n p ∧ UpperSum raised n p < 1+1/10 :=
  exercise_7_3_1_c (by norm_num)
abbrev RaisedTenth := @exercise_7_3_1_b

theorem exercise_7_5_2_c : (∀ y : ℝ, (∫ z in (0:ℝ)..y, raised z) = y) ∧ ¬ ContinuousAt raised 1 := by
  constructor
  · intro y
    have t : (∫ z in (0:ℝ)..y, raised z) = ∫ _z in (0:ℝ)..y, (1:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [show ∀ᵐ z : ℝ ∂volume, z ≠ 1 from ae_iff.mpr (by simp)] with z hz
      exact fun _ => if_neg hz
    simpa using t
  intro h
  have t : Tendsto raised (𝓝[≠] 1) (𝓝 1) :=
    tendsto_const_nhds.congr' ((show ∀ᶠ z in 𝓝[≠] (1:ℝ), z ≠ 1 from self_mem_nhdsWithin).mono fun z hz => (show raised z = 1 from if_neg hz).symm)
  have := tendsto_nhds_unique t (h.tendsto.mono_left nhdsWithin_le_nhds)
  norm_num [raised] at this
abbrev PrimitiveMasksJump := @exercise_7_5_2_c

theorem exercise_7_5_4_b : (∀ y : ℝ, (∫ z in (0:ℝ)..y, raised z-1) = 0) ∧ raised 1-1 ≠ 0 :=
  ⟨fun y => nullSupport (measure_singleton 1) (fun z hz => sub_eq_zero.mpr (if_neg hz)) 0 y,by norm_num [raised]⟩
abbrev NullPrimitiveExample := @exercise_7_5_4_b

end Abbott.UnderstandingAnalysis.Chapter07

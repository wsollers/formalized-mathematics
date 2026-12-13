import Abbott.UnderstandingAnalysis.Chapter07.Composition
import Abbott.UnderstandingAnalysis.Chapter04.Jumps

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

open Bruckner.ElementaryRealAnalysis.Chapter05 (RealCharacteristic)
open Bruckner.ElementaryRealAnalysis.Chapter06
open scoped Classical
variable {u : ℕ → ℝ}
noncomputable def enumerated (u : ℕ → ℝ) (n : ℕ) := RealCharacteristic (u '' Iic n)

theorem theorem_P256L005 (h : range u = RationalPoints) :
    (∀ n, HasRiemannIntegral (enumerated u n) 0 1 0) ∧
    Chapter06.Pointwise (enumerated u) (RealCharacteristic RationalPoints) univ := by
  constructor
  · intro n
    have k := (finite_Iic n).image u
    exact charRI (by rw [k.isClosed.closure_eq]; exact k.countable.measure_zero _) zero_lt_one
  intro z _
  unfold enumerated RealCharacteristic Bruckner.ElementaryRealAnalysis.Chapter05.p318_l29
  apply tendsto_const_nhds.congr'
  by_cases k : z ∈ RationalPoints
  · rw [indicator_of_mem k]
    rw [← h] at k
    obtain ⟨j,rfl⟩ := k
    filter_upwards [eventually_ge_atTop j] with i hi
    exact (indicator_of_mem (show u j ∈ u '' Iic i from ⟨j,hi,rfl⟩) (fun _ => (1:ℝ))).symm
  filter_upwards with i
  have v : z ∉ u '' Iic i := fun w => k (by rw [← h]; exact image_subset_range _ _ w)
  exact (indicator_of_notMem k (fun _ => (1:ℝ))).trans (indicator_of_notMem v (fun _ => (1:ℝ))).symm
abbrev RationalPrefixes := @theorem_P256L005

theorem exercise_7_3_5_a : ∃ v : ℕ → ℝ → ℝ, (∀ n, (Chapter04.discontinuities (v n)).Finite) ∧
    Chapter06.Pointwise v (RealCharacteristic RationalPoints) univ ∧
    ¬ RiemannIntegrable (RealCharacteristic RationalPoints) 0 1 := by
  obtain ⟨v,hv⟩ := (show RationalPoints.Countable from countable_range _).exists_eq_range
    (range_nonempty _)
  refine ⟨enumerated v,?_,(theorem_P256L005 hv.symm).2,example_7_3_3⟩
  intro n
  have k := (finite_Iic n).image v
  apply k.subset
  intro z hz
  by_contra e
  exact hz (continuousAt_const.congr ((k.isClosed.isOpen_compl.eventually_mem e).mono
    fun y hy => (show enumerated v n y = 0 from indicator_of_notMem hy (fun _ => (1:ℝ))).symm))
abbrev FiniteJumpsPointwise := @exercise_7_3_5_a

theorem exercise_7_3_5_b {v : ℕ → ℝ → ℝ} (r : a < b) (h : ∀ n, GloballyBoundedOn (v n) (Icc a b))
    (k : ∀ n, (Chapter04.discontinuities (v n)).Finite)
    (t : TendstoUniformlyOn v f atTop (Icc a b)) : RiemannIntegrable f a b := by
  apply exercise_7_2_5 _ t
  intro i
  apply corollary_8_19 r (h i)
  exact (k i).countable.mono fun z hz w => hz.2 (ContinuousAt.continuousWithinAt w)
abbrev UniformFiniteJumps := @exercise_7_3_5_b

theorem exercise_7_3_5_c : ∃ v : ℕ → ℝ → ℝ, (∀ n, ¬ RiemannIntegrable (v n) 0 1) ∧
    TendstoUniformlyOn v 0 atTop univ ∧ RiemannIntegrable (fun _ => 0) 0 1 := by
  let D := RealCharacteristic RationalPoints
  refine ⟨fun n z => 1/(n+1:ℝ)*D z,?_,Chapter06.byMajorant tendsto_one_div_add_atTop_nhds_zero_nat ?_,
    theorem_7_2_9 zero_lt_one continuousOn_const⟩
  · intro n hn
    have k := (theorem_7_4_2_ii hn (n+1)).1
    apply example_7_3_3
    simpa [← mul_assoc,show (n:ℝ)+1 ≠ 0 by positivity] using k
  filter_upwards with n z _
  simp only [Pi.zero_apply,sub_zero,abs_mul,abs_of_pos (by positivity : 0 < 1/(n+1:ℝ))]
  exact mul_le_of_le_one_right (by positivity) (charBound _ _)
abbrev VanishingDirichlet := @exercise_7_3_5_c

theorem exercise_7_3_6_a (h : Function.Injective u) (k : range u = RationalPoints ∩ Icc 0 1) :
    ¬ RiemannIntegrable (fun z => ∑' n, RealCharacteristic {u n} z) 0 1 := by
  intro r
  apply example_7_3_3
  apply transferRI r
  intro z hz
  dsimp only [RealCharacteristic,Bruckner.ElementaryRealAnalysis.Chapter05.p318_l29]
  by_cases e : z ∈ RationalPoints
  · have v : z ∈ RationalPoints ∩ Icc 0 1 := ⟨e,hz⟩; rw [← k] at v
    obtain ⟨j,rfl⟩ := v
    rw [tsum_eq_single j]
    · simp [e]
    intro i hi; simp [hi.symm,h.eq_iff]
  rw [indicator_of_notMem e]
  symm
  have v (i) : z ≠ u i := fun w => e (show z ∈ RationalPoints ∩ Icc 0 1 from by rw [← k]; exact ⟨i,w.symm⟩).1
  simp [v]
abbrev EnumeratedDirichlet := @exercise_7_3_6_a

theorem exercise_7_3_6_b (h : Function.Injective u) :
    RiemannIntegrable (fun z => ∑' n, RealCharacteristic {u n} z/(n+1:ℝ)) 0 1 := by
  let w := fun z => ∑' n, RealCharacteristic {u n} z/(n+1:ℝ)
  have v (i : ℕ) : w (u i) = 1/(i+1:ℝ) := by
    unfold w
    rw [tsum_eq_single i]
    · simp [RealCharacteristic,Bruckner.ElementaryRealAnalysis.Chapter05.p318_l29]
    intro j hj
    simp [RealCharacteristic,Bruckner.ElementaryRealAnalysis.Chapter05.p318_l29,h.eq_iff,Ne.symm hj]
  have z (x) (hx : x ∉ range u) : w x = 0 := by
    unfold w
    simp [RealCharacteristic,Bruckner.ElementaryRealAnalysis.Chapter05.p318_l29,
      show ∀ i, x ≠ u i from fun i e => hx ⟨i,e.symm⟩]
  refine corollary_8_19 zero_lt_one ⟨1,?_⟩ ?_
  · intro x _
    change |w x| ≤ 1
    by_cases e : x ∈ range u
    · obtain ⟨i,rfl⟩ := e
      rw [v,abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by simp)
    simp [z x e]
  apply (countable_range u).mono
  rw [← Chapter04.exercise_4_6_2 u w v z]
  exact fun x hx c => hx.2 (ContinuousAt.continuousWithinAt c)
abbrev WeightedEnumeration := @exercise_7_3_6_b

theorem exercise_7_3_8 (u : ℕ → ℝ) : RiemannIntegrable (Chapter04.series (Chapter04.steps u)) 0 1 ∧
    Chapter04.discontinuities (Chapter04.series (Chapter04.steps u)) = range u :=
  ⟨exercise_7_2_7 zero_lt_one ((Chapter04.theorem_P155L043 u).2.1.monotoneOn _),
    (Chapter04.theorem_P155L043 u).2.2⟩
abbrev DenseStepSum := @exercise_7_3_8

end Abbott.UnderstandingAnalysis.Chapter07

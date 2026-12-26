import Wilansky.TopologyForAnalysis.Chapter11.Precompact
import Wilansky.TopologyForAnalysis.Chapter10.Summable
import Wilansky.TopologyForAnalysis.Chapter09.Transfers

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace
open scoped Uniformity
variable {X Y : Type*}

def problem_11_3_203_def [UniformSpace X] (S : Set X) :=
  ∀ U ∈ 𝓤 X, ∃ F : Set X, F.Finite ∧ ∃ n : ℕ, S ⊆ (Expansion U)^[n+1] F
abbrev ChainBounded := @problem_11_3_203_def -- 239:22-26

theorem problem_11_3_203_a [PseudoMetricSpace X] {S : Set X} (bounded : ChainBounded S) :
    Bornology.IsBounded S := by
  obtain ⟨F,finite,n,covered⟩ := bounded _ (Metric.uniformity_basis_dist.mem_of_mem one_pos)
  have step (k : ℕ) {x : X} (reached : x ∈ (Expansion (DistanceStrip 1))^[k] F) :
      ∃ a ∈ F, dist a x ≤ k := by
    induction k generalizing x with
    | zero => exact ⟨x,reached,by simp⟩
    | succ k previous =>
      rw [Function.iterate_succ_apply'] at reached
      obtain ⟨y,access,close⟩ := expanded.mp reached
      obtain ⟨a,center,short⟩ := previous access
      refine ⟨a,center,?_⟩
      rw [Nat.cast_succ]
      exact (dist_triangle a y x).trans (add_le_add short (show dist y x < 1 from close).le)
  obtain ⟨diameter,bound⟩ := Metric.isBounded_iff.mp finite.isBounded
  refine Metric.isBounded_iff.mpr ⟨diameter + 2*((n+1 : ℕ):ℝ),fun x hx y hy => ?_⟩
  obtain ⟨a,ha,first⟩ := step (n+1) (covered hx)
  obtain ⟨b,hb,second⟩ := step (n+1) (covered hy)
  linarith [bound ha hb,dist_triangle x a y,dist_triangle a b y,dist_comm x a]
abbrev ChainBoundedImpliesMetricBounded := @problem_11_3_203_a -- 239:26-27

theorem problem_11_3_203_b :
    ∃ d : PseudoMetricSpace ℝ, letI := d
      Bornology.IsBounded (univ : Set ℝ) ∧ ¬ ChainBounded (univ : Set ℝ) := by
  have same := problem_11_2_101 (X := ℝ)
  have unbounded : ¬ ChainBounded (univ : Set ℝ) :=
    mt problem_11_3_203_a Chapter09.problem_9_1_103_note_counterexample.2.2.2
  let capped := Chapter02.asSpace (Chapter02.problem_2_3_102_b
    (Chapter02.distSemimetric (X := ℝ))).1
  refine ⟨capped,Metric.isBounded_iff.mpr ⟨1,fun _ _ _ _ => min_le_right _ _⟩,?_⟩
  change ¬ @ChainBounded ℝ capped.toUniformSpace univ
  rw [same]
  exact unbounded
abbrev CappedLineNotChainBounded := problem_11_3_203_b -- 239:27

section
variable [UniformSpace X] [UniformSpace Y] {S : Set X}

theorem problem_11_3_204 (bounded : ChainBounded S) : ChainBounded (closure S) := by
  intro U member
  obtain ⟨F,finite,n,covered⟩ := bounded U member
  refine ⟨F,finite,n+1,?_⟩
  rw [Function.iterate_succ_apply']
  exact (closure_mono covered).trans (withinExpansion _ member)
abbrev ChainBoundedClosure := @problem_11_3_204 -- 239:28

theorem problem_11_3_205_a (precompact : TotallyBounded S) : ChainBounded S := by
  intro U member
  obtain ⟨F,finite,covered⟩ := theorem_11_3_5_iii.mp precompact U member
  exact ⟨F,finite,0,covered⟩
abbrev PrecompactImpliesChainBounded := @problem_11_3_205_a -- 239:29

theorem problem_11_3_206 {f : X → Y} (uniform : UniformContinuous f) (bounded : ChainBounded S) :
    ChainBounded (f '' S) := by
  intro V member
  let U := Prod.map f f ⁻¹' V
  obtain ⟨F,finite,n,covered⟩ := bounded U ((problem_11_2_5 f).mp uniform V member)
  have liftStep (k : ℕ) {x : X} (reached : x ∈ (Expansion U)^[k] F) :
      f x ∈ (Expansion V)^[k] (f '' F) := by
    induction k generalizing x with
    | zero => exact mem_image_of_mem f reached
    | succ k previous =>
      rw [Function.iterate_succ_apply'] at reached ⊢
      obtain ⟨y,access,close⟩ := expanded.mp reached
      exact expanded.mpr ⟨f y,previous access,close⟩
  refine ⟨f '' F,finite.image _,n,?_⟩
  rintro _ ⟨x,hit,rfl⟩
  exact liftStep (n+1) (covered hit)
abbrev UniformImageChainBounded := @problem_11_3_206 -- 239:30

theorem problem_11_3_207_forward (bounded : ChainBounded S) (f : X → ℝ)
    (uniform : UniformContinuous f) : Bornology.IsBounded (f '' S) :=
  problem_11_3_203_a (problem_11_3_206 uniform bounded)
abbrev ChainBoundedPassesEveryUniformRealTest := @problem_11_3_207_forward -- 239:31-32

theorem problem_11_3_208_a [CompactSpace X] : CompleteSpace X :=
  (theorem_11_3_7.mp inferInstance).2
abbrev CompactUniformSpacesComplete := @problem_11_3_208_a -- 239:33
end

theorem problem_11_3_205_b :
    ∃ S : Set (Chapter10.SummableSpace ℕ), ChainBounded S ∧ ¬ TotallyBounded S := by
  let spoke := fun i : ℕ => lp.single (E := fun _ : ℕ => ℝ) 1 i
  let tip := fun i => spoke i 1
  refine ⟨range tip,fun U member => ?_,fun precompact => ?_⟩
  · obtain ⟨δ,positive,inside⟩ := Metric.uniformity_basis_dist.mem_iff.mp member
    obtain ⟨n,large⟩ := exists_nat_gt (1/δ)
    let step : ℝ := ((n:ℝ)+1)⁻¹
    have short : step < δ := by
      rw [show step = 1 / ((n:ℝ)+1) by simp [step],div_lt_iff₀ (by positivity)]
      nlinarith [(div_lt_iff₀ positive).mp large]
    refine ⟨{0},finite_singleton _,n,?_⟩
    rintro _ ⟨i,rfl⟩
    have reached (k : ℕ) : spoke i (k * step) ∈ (Expansion U)^[k] {0} := by
      induction k with
      | zero => simp [spoke,lp.single_zero]
      | succ k previous =>
        rw [Function.iterate_succ_apply']
        refine expanded.mpr ⟨_,previous,inside ?_⟩
        change dist (spoke i (k * step)) (spoke i ((k.succ:ℝ)*step)) < δ
        have isometry : Isometry (spoke i) := lp.isometry_single i
        rw [isometry.dist_eq,Real.dist_eq,Nat.cast_succ,add_mul,one_mul,
          show k*step - (k*step + step) = -step by ring,
          abs_neg,abs_of_pos (show 0 < step by unfold step; positivity)]
        exact short
    have last := reached (n+1)
    rw [Nat.cast_add,Nat.cast_one,show ((n:ℝ)+1)*step = 1 by unfold step; field_simp] at last
    exact last
  · obtain ⟨F,subset,finite,covered⟩ := theorem_11_3_5_ii.mp precompact _
      (Metric.uniformity_basis_dist.mem_of_mem one_pos)
    have all (i : ℕ) : tip i ∈ F := by
      obtain ⟨x,center,close⟩ := expanded.mp (covered (mem_range_self i))
      obtain ⟨j,rfl⟩ := subset center
      by_cases equal : i = j
      · exact equal.symm ▸ center
      have estimate := lp.norm_apply_le_norm one_ne_zero (tip j - tip i) i
      have short : dist (tip j) (tip i) < 1 := close
      rw [dist_eq_norm] at short
      have contradiction := estimate.trans_lt short
      simp [tip,spoke,Pi.single_eq_of_ne equal] at contradiction
    have injective : Function.Injective tip := by
      intro i j same
      by_contra unequal
      have conflict := congrArg (fun x : Chapter10.SummableSpace ℕ => x i) same
      simp [tip,spoke,Pi.single_eq_of_ne unequal] at conflict
    exact (infinite_range_of_injective injective) (finite.subset (range_subset_iff.mpr all))
abbrev SummableSpokesChainBoundedNotPrecompact := problem_11_3_205_b -- 239:29
end Wilansky.TopologyForAnalysis.Chapter11

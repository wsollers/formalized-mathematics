import Wilansky.TopologyForAnalysis.Chapter13.Ascoli

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Filter Topology TopologicalSpace

theorem example_13_3_1_a : Equicontinuous shrinkingLine := by
  intro x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε positive
  refine ⟨ε,positive,fun y near n => ?_⟩
  rw [dist_comm] at near
  rw [Real.dist_eq] at near ⊢
  unfold shrinkingLine
  rw [← sub_div,abs_div,abs_of_pos (by positivity : (0 : ℝ) < n+1)]
  exact lt_of_le_of_lt (div_le_self (abs_nonneg _) (by simp)) near
abbrev ShrinkingLinesEquicontinuous := example_13_3_1_a -- 308:41-48 | All positive reciprocal slopes share the identity modulus.

theorem example_13_3_1_b (x : ℝ) :
    ¬ EquicontinuousAt (fun (n : ℕ) (y : ℝ) => (n+1 : ℝ)*y) x := by
  intro common
  have approach : Tendsto (fun n : ℕ => x + 1 / (n+1 : ℝ)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,small⟩ := (approach.eventually
    (Metric.equicontinuousAt_iff_right.mp common 1 zero_lt_one)).exists
  specialize small n
  rw [Real.dist_eq,mul_add,mul_one_div_cancel (by positivity : (n:ℝ)+1 ≠ 0)] at small
  simpa using small
abbrev GrowingSlopesFailAtEveryPoint := example_13_3_1_b -- 308:41-48 | An input change by a reciprocal integer changes the matching output by one.

def ramp (n : ℕ) (x : ℝ) := min 1 (max 0 (x-(n+1)))
theorem example_13_3_2_common : Equicontinuous ramp := by
  intro x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε positive
  refine ⟨ε,positive,fun y near n => ?_⟩
  rw [Real.dist_eq,abs_lt] at near ⊢
  unfold ramp
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith
abbrev TranslatedRampsEquicontinuous := example_13_3_2_common -- 309:31-37 | Truncating the translated identity to the unit interval preserves the common Lipschitz estimate.
theorem example_13_3_2_moving {u : ℕ → ℝ} {x : ℝ} (limit : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => ramp n (u n)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [limit.eventually (gt_mem_nhds (lt_add_one x)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)] with n upper lower
  simp [ramp,max_eq_left (by linarith : u n - (n+1 : ℝ) ≤ 0)]
abbrev TranslatedRampsVanishOnConvergingInputs := @example_13_3_2_moving -- 309:38-40 | At every converging argument sequence the translated ramps eventually vanish.
theorem example_13_3_2_point : Tendsto ramp atTop (𝓝 (fun _ => 0)) :=
  tendsto_pi_nhds.mpr fun _ => example_13_3_2_moving tendsto_const_nhds
abbrev TranslatedRampPointLimit := example_13_3_2_point -- 309:37-38 | The translated ramps tend pointwise to zero.

def tent (n : ℕ) (x : ℝ) := max 0 (1 - |(n+1 : ℝ)*x - 1|)
theorem example_13_3_3_members (n : ℕ) : Continuous (tent n) := by
  unfold tent; fun_prop
abbrev NarrowTentsAreContinuous := example_13_3_3_members -- 309:41-45 | A positive-part formula gives continuous triangular peaks.
theorem example_13_3_3_point : Tendsto tent atTop (𝓝 (fun _ => 0)) := by
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_const_nhds.congr'
  rcases le_or_gt x 0 with nonpositive | positive
  · exact Eventually.of_forall fun n => by
      have bound := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n+1 : ℝ) by positivity) nonpositive
      change (0 : ℝ) = tent n x
      rw [tent,abs_of_nonpos (by linarith),max_eq_left (by linarith)]
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 / x))] with n large
  have bound := (div_le_iff₀ positive).mp large
  change (0 : ℝ) = tent n x
  rw [tent,abs_of_nonneg (by linarith),max_eq_left (by linarith)]
abbrev NarrowTentPointLimit := example_13_3_3_point -- 309:45 | Fixed arguments eventually avoid the shrinking supports or stay at the zero endpoint.
theorem example_13_3_3_moving :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ ¬ Tendsto (fun n => tent n (u n)) atTop (𝓝 0) := by
  refine ⟨_,tendsto_one_div_add_atTop_nhds_zero_nat,fun limit => ?_⟩
  have one : ∀ n : ℕ, tent n (1 / (n+1 : ℝ)) = 1 := by
    intro n
    rw [tent,mul_one_div_cancel (by positivity : (n:ℝ)+1 ≠ 0)]
    simp
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr
    (fun n => (one n).symm)) limit)
abbrev NarrowTentMovingFailure := example_13_3_3_moving -- 309:45-46 | Following the peak preserves height one while the argument tends to zero.
theorem example_13_3_3_failure : ¬ Equicontinuous tent := by
  intro common
  obtain ⟨u,approach,fails⟩ := example_13_3_3_moving
  apply fails
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  filter_upwards [approach.eventually (Metric.equicontinuousAt_iff_right.mp
    (common 0) ε positive)] with n near
  rw [dist_comm]
  simpa [show tent n 0 = 0 by simp [tent]] using near n
abbrev NarrowTentsNotEquicontinuous := example_13_3_3_failure -- 309:45-46 | The common-neighborhood condition fails at zero.

theorem example_13_3_4_point : Tendsto shrinkingLine atTop (𝓝 (fun _ => 0)) := by
  apply tendsto_pi_nhds.mpr
  intro x
  simpa [shrinkingLine,div_eq_mul_inv] using (tendsto_const_nhds (x := x)).mul
    tendsto_one_div_add_atTop_nhds_zero_nat
abbrev ShrinkingLinesPointLimit := example_13_3_4_point -- 310:3-5 | The divided identity tends pointwise to zero.
theorem example_13_3_4_compact {K : Set ℝ} (compact : IsCompact K) :
    TendstoUniformlyOn shrinkingLine (fun _ => 0) atTop K := by
  obtain ⟨r,bound⟩ := compact.isBounded.subset_closedBall (0 : ℝ)
  have limit : Tendsto (fun n : ℕ => r / (n+1 : ℝ)) atTop (𝓝 0) :=
    tendsto_pi_nhds.mp example_13_3_4_point r
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε positive
  filter_upwards [limit.eventually (gt_mem_nhds positive)] with n small x member
  have estimate : |x| ≤ r := by simpa [Metric.mem_closedBall,Real.dist_eq] using bound member
  simp only [Real.dist_eq,zero_sub,sub_zero,abs_neg,shrinkingLine,abs_div,
    abs_of_pos (by positivity : 0 < (n : ℝ)+1)]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right estimate (by positivity)) small
abbrev ShrinkingLinesCompactConvergence := @example_13_3_4_compact -- 310:5-8 | Every compact interval bound gives uniform decay on the corresponding test.
abbrev example_13_3_4_global := problem_13_2_106_limit
abbrev ShrinkingLinesNotGloballyUniform := example_13_3_4_global -- 310:7-8 | Uniform decay on compacta cannot be extended to the full line. | =DividedIdentityNotUniformlyNull

theorem problem_13_3_5_counterexample :
    let tests := {S : Set ℝ | S.Finite}
    let family := insert (fun _ : ℝ => (0 : ℝ)) (range tent)
    DirectedOn (· ⊆ ·) tests ∧ ⋃₀ tests = univ ∧
      (∀ f ∈ family, Continuous f) ∧
      @IsCompact _ (TestTopology id tests) family ∧ ¬ family.Equicontinuous := by
  refine ⟨directedOn_of_sup_mem (fun _ _ => Finite.union),
    eq_univ_iff_forall.mpr fun x => mem_sUnion_of_mem (mem_singleton x) (finite_singleton _),
    ?_,?_,fun common => example_13_3_3_failure
      (common.comp fun n => ⟨tent n,Or.inr (mem_range_self _)⟩)⟩
  · rintro f (rfl | ⟨n,rfl⟩)
    · exact continuous_const
    · exact example_13_3_3_members _
  · rw [TestTopology,p303_l54,finiteConvergence,uniformSpace_comap_id]
    exact example_13_3_3_point.isCompact_insert_range
abbrev FiniteTestsDoNotEnsureEquicontinuity := problem_13_3_5_counterexample -- 311:35-36 | A pointwise compact family of continuous tents fails equicontinuity although finite tests cover the domain.

-- Each point has a neighborhood among the test sets because of Errata Wilansky-086.
theorem problem_13_3_5_corrected {X Y F : Type*} [TopologicalSpace X] [UniformSpace Y]
    {read : F → X → Y} {tests : Set (Set X)} (members : ∀ f, Continuous (read f))
    (localTests : ∀ x, ∃ S ∈ tests, S ∈ 𝓝 x)
    {A : Set F} (compact : @IsCompact _ (TestTopology read tests) A) :
    Equicontinuous (fun f : A => read f.val) := by
  letI := TestTopology read tests
  have joint : Continuous (fun p : F × X => read p.1 p.2) := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨f,x⟩ U near
    obtain ⟨S,member,nearS⟩ := localTests x
    obtain ⟨V,entourage,inside⟩ := UniformSpace.mem_nhds_iff.mp near
    obtain ⟨W,small,square⟩ := comp_mem_uniformity_sets entourage
    have control := theorem_13_2_1.mp (show Tendsto id (𝓝 f)
      (@nhds _ (TestTopology read tests) f) from tendsto_id) S member W small
    rw [mem_map]
    filter_upwards [prod_mem_nhds control (inter_mem nearS
      ((members f).continuousAt (x := x) (UniformSpace.ball_mem_nhds _ small)))] with p hit
    exact inside (square ⟨read f p.2,hit.2.2,hit.1 p.2 hit.2.1⟩)
  exact problem_13_3_3 (read := read) joint compact
abbrev NeighborhoodTestsYieldEquicontinuity := @problem_13_3_5_corrected -- 311:35-36 | When every point is interior to some test the joint neighborhoods extend to the full domain.

end Wilansky.TopologyForAnalysis.Chapter13

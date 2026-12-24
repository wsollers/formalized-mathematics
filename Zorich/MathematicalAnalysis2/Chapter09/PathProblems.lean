import Zorich.MathematicalAnalysis2.Chapter09.GlobalContinuity
import Mathlib.Analysis.Normed.Module.Connected

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric Topology

variable {X : Type*} [TopologicalSpace X]

-- PDF 51:6–9. Keep the pairwise quantifier, which also permits the empty space.
def p051_l06 (X : Type*) [TopologicalSpace X] := ∀ x y : X, Joined x y

-- The unit interval suffices. For an arbitrary closed interval,
-- precompose with the line segment from the left to the right endpoint.
theorem p051_l08 (X : Type*) [TopologicalSpace X] : p051_l06 X ↔
    ∀ x y : X, ∃ (a b : ℝ) (order : a ≤ b) (f : Icc a b → X),
      Continuous f ∧ f ⟨a, left_mem_Icc.mpr order⟩ = x ∧ f ⟨b, right_mem_Icc.mpr order⟩ = y := by
  constructor
  · intro paths x y
    obtain ⟨γ⟩ := paths x y
    exact ⟨0, 1, zero_le_one, γ, γ.continuous, γ.source, γ.target⟩
  intro paths x y
  obtain ⟨a, b, order, f, continuous, rfl, rfl⟩ := paths x y
  have joined : JoinedIn (Icc a b) a b :=
    JoinedIn.of_segment_subset ((convex_Icc a b).segment_subset
      (left_mem_Icc.mpr order) (right_mem_Icc.mpr order))
  exact ⟨joined.joined_subtype.somePath.map continuous⟩

-- PDF 51:10. Pull a clopen set back along a path with one endpoint in it.
theorem exercise_9_6_4_a (paths : p051_l06 X) : definition_9_4_1 X := by
  intro U both
  rcases U.eq_empty_or_nonempty with empty | ⟨x, inside⟩
  · exact Or.inl empty
  right
  apply eq_univ_of_forall
  intro y
  obtain ⟨γ⟩ := paths x y
  have clopen : IsClopen (γ ⁻¹' U) :=
    ⟨(theorem_9_6_1 γ).2.mp γ.continuous U both.isClosed,
      (theorem_9_6_1 γ).1.mp γ.continuous U both.isOpen⟩
  have connected : definition_9_4_2 (Icc (0 : ℝ) 1) := p036_l37 ordConnected_Icc
  have starts : 0 ∈ γ ⁻¹' U := by simpa using inside
  have full := (connected _ clopen).resolve_left (show (γ ⁻¹' U).Nonempty from ⟨0, starts⟩).ne_empty
  have ends : 1 ∈ γ ⁻¹' U := by rw [full]; trivial
  simpa using ends

section VectorSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

-- PDF 51:11. Join any two points by their segment.
theorem exercise_9_6_4_b (convex : Convex ℝ U) : p051_l06 U := by
  intro x y
  exact (JoinedIn.of_segment_subset (convex.segment_subset x.property y.property)).joined_subtype

-- PDF 51:12. Reachability by paths is locally constant because an open
-- ball about any point of the set supplies segments to all nearby points.
theorem exercise_9_6_4_c (connected : definition_9_4_2 U) (opened : IsOpen U) : p051_l06 U := by
  intro x y
  have nearby (u : U) : ∀ᶠ v in 𝓝 u, Joined u v := by
    obtain ⟨r, pos, inside⟩ := Metric.isOpen_iff.mp opened u.val u.property
    filter_upwards [Metric.ball_mem_nhds u pos] with v close
    have segment := (convex_ball u.val r).segment_subset
      (mem_ball_self pos) (show v.val ∈ ball u.val r from close)
    exact (JoinedIn.of_segment_subset (segment.trans inside)).joined_subtype
  let reached := {z : U | Joined x z}
  have clopen : IsClopen reached := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_eventually.mpr
      intro z outside
      filter_upwards [nearby z] with v joined
      exact fun path => outside (Joined.trans path joined.symm)
    apply isOpen_iff_eventually.mpr
    intro z path
    filter_upwards [nearby z] with v joined
    exact Joined.trans path joined
  have full := (connected reached clopen).resolve_left
    (show reached.Nonempty from ⟨x, Joined.refl x⟩).ne_empty
  exact show y ∈ reached by rw [full]; trivial

-- PDF 51:13–14. In dimension at least two, join the displacement
-- vectors off the origin. Project the path radially back to the sphere.
theorem exercise_9_6_4_d_corrected (dimension : 1 < Module.finrank ℝ E)
    (a : E) {r : ℝ} (nonnegative : 0 ≤ r) : p051_l06 (sphere a r) := by
  rcases nonnegative.eq_or_lt with rfl | positive
  · rw [sphere_zero]
    intro x y
    exact (Subsingleton.elim x y) ▸ Joined.refl x
  let project : E → E := fun z => a + (r * ‖z‖⁻¹) • z
  have continuous : ContinuousOn project {0}ᶜ := by
    intro z different
    apply (continuousAt_const.add _).continuousWithinAt
    exact (continuousAt_const.mul (ContinuousAt.inv₀ continuousAt_id.norm
      (norm_ne_zero_iff.mpr different))).smul continuousAt_id
  have lands : project '' {0}ᶜ ⊆ sphere a r := by
    rintro _ ⟨z, different, rfl⟩
    have nonzero : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr different
    simp [project, norm_smul, abs_of_nonneg positive.le, mul_assoc, inv_mul_cancel₀ nonzero]
  have fixes (x : sphere a r) : (x.val - a) ∈ ({0}ᶜ : Set E) ∧ project (x.val - a) = x.val := by
    have norm := mem_sphere_iff_norm.mp x.property
    exact ⟨norm_ne_zero_iff.mp (norm.trans_ne positive.ne'),
      by simp [project, norm, mul_inv_cancel₀ positive.ne']⟩
  intro x y
  have punctured := isPathConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank dimension) (0 : E)
  have path := punctured.joinedIn _ (fixes x).1 _ (fixes y).1
  have projected := (path.map_continuousOn continuous).mono lands
  rw [(fixes x).2, (fixes y).2] at projected
  exact projected.joined_subtype

end VectorSpace

-- PDF 51:13. In dimension one a path between the two points would pass through zero.
theorem exercise_9_6_4_d_obstruction :
    ¬ definition_9_4_2 (sphere (0 : ℝ) 1) ∧ ¬ p051_l06 (sphere (0 : ℝ) 1) := by
  have split : ¬ definition_9_4_2 (sphere (0 : ℝ) 1) := by
    intro connected
    have impossible := p036_l31 connected (-1) (by norm_num) 1 (by norm_num)
      0 (by norm_num) (by norm_num)
    norm_num at impossible
  exact ⟨split, fun paths => split (exercise_9_6_4_a paths)⟩

-- PDF 51:14. An example in a discrete metric topology.
theorem p051_l14 : ¬ definition_9_4_2 (sphere (1 : ℕ) 1) := by
  let x : sphere (1 : ℕ) 1 := ⟨0, by norm_num [mem_sphere, Nat.dist_eq]⟩
  let y : sphere (1 : ℕ) 1 := ⟨2, by norm_num [mem_sphere, Nat.dist_eq]⟩
  intro connected
  have full := (connected {x} ⟨isClosed_singleton, isOpen_discrete _⟩).resolve_left
    (singleton_nonempty x).ne_empty
  have same : y = x := show y ∈ ({x} : Set (sphere (1 : ℕ) 1)) by rw [full]; trivial
  exact (by decide : (2 : ℕ) ≠ 0) (congrArg Subtype.val same)

-- PDF 51:15–16. If the path missed the boundary, the preimages of
-- the closure and the interior would coincide and be clopen.
theorem exercise_9_6_4_e {a b : ℝ} (order : a ≤ b) {U : Set X} {f : Icc a b → X}
    (continuous : Continuous f) (inside : f ⟨a, left_mem_Icc.mpr order⟩ ∈ interior U)
    (outside : f ⟨b, right_mem_Icc.mpr order⟩ ∈ interior Uᶜ) :
    ∃ t, f t ∈ frontier U := by
  by_contra missing
  have same : f ⁻¹' closure U = f ⁻¹' interior U := by
    apply Subset.antisymm
    · intro t inClosure
      by_contra notInside
      exact missing ⟨t, inClosure, notInside⟩
    exact preimage_mono (interior_subset.trans subset_closure)
  have both : IsClopen (f ⁻¹' interior U) :=
    ⟨by rw [← same]; exact isClosed_closure.preimage continuous,
      isOpen_interior.preimage continuous⟩
  have connected : definition_9_4_2 (Icc a b) := p036_l37 ordConnected_Icc
  have full := (connected _ both).resolve_left
    (show (f ⁻¹' interior U).Nonempty from ⟨_, inside⟩).ne_empty
  have last : (⟨b, right_mem_Icc.mpr order⟩ : Icc a b) ∈ f ⁻¹' interior U := by
    rw [full]
    trivial
  exact interior_subset outside (interior_subset last)

abbrev PathConnectedSpaceByPairs := @p051_l06
abbrev PathOnArbitrarySegment := @p051_l08
abbrev PathConnectedImpliesConnected := @exercise_9_6_4_a
abbrev ConvexSetsArePathConnected := @exercise_9_6_4_b
abbrev ConnectedOpenSetsArePathConnected := @exercise_9_6_4_c
abbrev SphereOnLineIsDisconnected := exercise_9_6_4_d_obstruction
abbrev HigherDimensionalSphereIsPathConnected := @exercise_9_6_4_d_corrected
abbrev DiscreteSphereIsDisconnected := p051_l14
abbrev InteriorToExteriorCrossesBoundary := @exercise_9_6_4_e

end
end Zorich.MathematicalAnalysis2.Chapter09

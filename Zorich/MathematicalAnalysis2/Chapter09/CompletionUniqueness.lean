import Zorich.MathematicalAnalysis2.Chapter09.CompletionDefinitions

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

-- PDF 42:12–13,24–27. Both spaces satisfy Definition 5 as
-- printed. Only one of them satisfies the completeness used at line 40.
theorem proposition_9_5_1_obstruction :
    definition_9_5_5 (id : ℚ → ℚ) ∧ definition_9_5_5 (fun q : ℚ => (q : ℝ)) ∧
      ¬ definition_9_5_6 ℚ ℝ := by
  refine ⟨⟨isometry_id,denseRange_id⟩,p041_l26.1,?_⟩
  rintro ⟨e⟩
  exact example_9_5_7 (e.completeSpace_iff.mpr example_9_5_1)

-- PDF 42:15–22, (9.15). Use the two broken paths in turn.
theorem p042_l15 (a b u v : X) :
    |dist a b - dist u v| ≤ dist a u + dist b v := by
  have path (x y p q : X) : dist x y ≤ dist x p + dist p q + dist y q := by
    rw [dist_comm y q]
    exact (dist_triangle x q y).trans (add_le_add (dist_triangle x p q) le_rfl)
  have forward := path a b u v
  have reverse := path u v a b
  rw [dist_comm u a,dist_comm v b] at reverse
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {i : X → Y} {j : X → Z}

-- A constant sequence identifies the two copies of a source point.
def CorrespondingLimits (i : X → Y) (j : X → Z) (y : Y) (z : Z) : Prop :=
  ∃ u : ℕ → X, Tendsto (i ∘ u) atTop (𝓝 y) ∧ Tendsto (j ∘ u) atTop (𝓝 z)

omit [MetricSpace X] in
lemma p042_l28 (i : X → Y) (j : X → Z) (x : X) :
    CorrespondingLimits i j (i x) (j x) :=
  ⟨fun _ => x,tendsto_const_nhds,tendsto_const_nhds⟩

lemma p042_l29 (first : Isometry i) (second : Isometry j) (a b : X) :
    dist (j a) (j b) = dist (i a) (i b) :=
  (second.dist_eq a b).trans (first.dist_eq a b).symm

-- PDF 42:34–44. The Cauchy condition is unchanged by either
-- inclusion. The second space supplies the missing limit.
theorem p042_l34 (first : definition_9_5_5 i) (second : CompleteExtension j)
    (y : Y) : ∃ z, CorrespondingLimits i j y z := by
  obtain ⟨u,limit⟩ := denseApproximation first.2 y
  have cauchy := (cauchyUnderIsometry first.1 u).mp (p038_l24 ⟨y,limit⟩)
  have imageCauchy := (cauchyUnderIsometry second.1.1 u).mpr cauchy
  obtain ⟨z,other⟩ := (definition_9_5_3 Z).mp second.2 _ imageCauchy
  exact ⟨z,u,limit,other⟩

-- PDF 43:3–18, (9.17) and (9.18). Distances in X have
-- the limit computed in either ambient space, by (9.15).
theorem p043_l03 (preserves : Isometry i) {u v : ℕ → X} {y y' : Y}
    (left : Tendsto (i ∘ u) atTop (𝓝 y)) (right : Tendsto (i ∘ v) atTop (𝓝 y')) :
    Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 (dist y y')) := by
  apply Metric.tendsto_atTop.mpr
  intro ε positive
  obtain ⟨N,near⟩ := Metric.tendsto_atTop.mp left (ε / 2) (half_pos positive)
  obtain ⟨M,close⟩ := Metric.tendsto_atTop.mp right (ε / 2) (half_pos positive)
  refine ⟨max N M,fun n after => ?_⟩
  have bound := add_lt_add (near n ((le_max_left N M).trans after))
    (close n ((le_max_right N M).trans after))
  rw [add_halves] at bound
  rw [Real.dist_eq,← preserves.dist_eq]
  exact (p042_l15 _ _ y y').trans_lt bound

theorem p043_l14 (preserves : Isometry j) {u v : ℕ → X} {z z' : Z}
    (left : Tendsto (j ∘ u) atTop (𝓝 z)) (right : Tendsto (j ∘ v) atTop (𝓝 z')) :
    Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 (dist z z')) :=
  p043_l03 preserves left right

-- PDF 42:45–48 and 43:19–22, (9.16). Compare the two limits.
theorem p042_l45 (first : Isometry i) (second : Isometry j) {y y' : Y} {z z' : Z}
    (left : CorrespondingLimits i j y z) (right : CorrespondingLimits i j y' z') :
    dist z z' = dist y y' := by
  obtain ⟨u,uy,uz⟩ := left
  obtain ⟨v,vy,vz⟩ := right
  exact tendsto_nhds_unique (p043_l14 second uz vz) (p043_l03 first uy vy)

-- The same comparison with y' = y proves independence of
-- the approximating sequence, even if two different ones were chosen.
lemma p042_l41 (first : Isometry i) (second : Isometry j) {y : Y} {z z' : Z}
    (left : CorrespondingLimits i j y z) (right : CorrespondingLimits i j y z') :
    z = z' :=
  dist_eq_zero.mp ((p042_l45 first second left right).trans (dist_self _))

theorem p042_l42 (first : CompleteExtension i) (second : CompleteExtension j) :
    ∃ e : Y ≃ᵢ Z, ∀ x, e (i x) = j x := by
  choose f relates using p042_l34 first.1 second
  have preserves : Isometry f := isometry_iff_dist_eq.mpr fun y y' =>
    p042_l45 first.1.1 second.1.1 (relates y) (relates y')
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨y,u,uz,uy⟩ := p042_l34 second.1 first z
    exact ⟨y,p042_l41 first.1.1 second.1.1 (relates y) ⟨u,uy,uz⟩⟩
  exact ⟨⟨Equiv.ofBijective f ⟨preserves.injective,onto⟩,preserves⟩,fun x =>
    p042_l41 first.1.1 second.1.1 (relates (i x)) (p042_l28 i j x)⟩

theorem proposition_9_5_1_corrected (first : CompleteExtension i)
    (second : CompleteExtension j) : definition_9_5_6 Y Z :=
  (p042_l42 first second).elim fun e _ => ⟨e⟩

-- PDF 43:23–28. Replace the designated inclusion by an
-- isometric copy and use its image in the reverse direction.
def definition_9_5_5_prime (X Y : Type*) [MetricSpace X] [MetricSpace Y] : Prop :=
  ∃ A : Set Y, Dense A ∧ definition_9_5_6 X A

theorem p043_l23 : definition_9_5_5_prime X Y ↔ ∃ i : X → Y, definition_9_5_5 i := by
  constructor
  · rintro ⟨A,dense,⟨e⟩⟩
    let i : X → Y := fun x => (e x).val
    refine ⟨i,isometry_subtype_coe.comp e.isometry,fun y => ?_⟩
    apply closure_mono _ (dense y)
    intro a member
    obtain ⟨x,eq⟩ := e.surjective ⟨a,member⟩
    exact ⟨x,congrArg Subtype.val eq⟩
  rintro ⟨i,preserves,dense⟩
  exact ⟨range i,dense,⟨preserves.isometryEquivOnRange⟩⟩

abbrev IncompatibleDenseExtensions := @proposition_9_5_1_obstruction
abbrev FourPointDistanceBound := @p042_l15
abbrev ConstantApproximants := @p042_l28
abbrev CommonSubspaceDistances := @p042_l29
abbrev TransferOfApproximatingSequence := @p042_l34
abbrev DistancesInFirstExtension := @p043_l03
abbrev DistancesInSecondExtension := @p043_l14
abbrev CorrespondencePreservesDistance := @p042_l45
abbrev IndependentOfApproximants := @p042_l41
abbrev IsometryFixingSource := @p042_l42
abbrev UniquenessOfCompletion := @proposition_9_5_1_corrected
abbrev DenseIsometricCopy := @definition_9_5_5_prime
abbrev DenseCopyAndDenseEmbedding := @p043_l23

end
end Zorich.MathematicalAnalysis2.Chapter09

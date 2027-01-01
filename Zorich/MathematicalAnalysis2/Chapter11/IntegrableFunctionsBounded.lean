import Zorich.MathematicalAnalysis2.Chapter11.RiemannSums

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Filter
noncomputable section

variable {n : ℕ} {I : CoordinateInterval n}

-- PDF 126:17–19. Membership in ℛ(I) means existence of a finite limit.
def definition_11_1_8 (I : CoordinateInterval n) : Set (I.points → ℝ) :=
  {f | ∃ A : ℝ, HasRiemannIntegral f A}

abbrev RiemannIntegrableFunctions := @definition_11_1_8

-- Nondegeneracy, as specified in footnote 2 on the following page,
-- ensures the factor multiplying a change of tag is strictly positive.
def CoordinateInterval.Nondegenerate (K : CoordinateInterval n) : Prop :=
  ∀ i, K.lower i < K.upper i

theorem IntervalPartition.cellVolumePositive (P : IntervalPartition I)
    (proper : I.Nondegenerate) (j : P.Index) : 0 < (P.cell j).volume :=
  Finset.prod_pos fun i _ =>
    sub_pos.mpr ((P i).strict (proper i) Fin.castSucc_lt_succ)

private theorem unboundedOnOneCell (P : IntervalPartition I) (f : I.points → ℝ)
    (unbounded : ¬ ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    ∃ j : P.Index, ∀ M : ℝ, ∃ x : I.points, x.val ∈ (P.cell j).points ∧ M < |f x| := by
  by_contra! allBounded
  choose bound estimate using allBounded
  let cells : Finset P.Index := Finset.univ
  have nonempty : cells.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  apply unbounded
  refine ⟨cells.sup' nonempty bound, fun x => ?_⟩
  have covered := (Set.ext_iff.mp P.unionCells x.val).mp x.property
  obtain ⟨j, inside⟩ := mem_iUnion.mp covered
  exact (estimate j x inside).trans (Finset.le_sup' bound (Finset.mem_univ j))

-- PDF 126:25–29. Keep all but one distinguished point fixed.
private theorem changeOneTag (Q : TaggedPartition I) (f : I.points → ℝ)
    (j : Q.partition.Index) (x : I.points) (inside : x.val ∈ (Q.partition.cell j).points) :
    ∃ R : TaggedPartition I, R.partition = Q.partition ∧
      |RiemannSum f R - RiemannSum f Q| =
        |f x - f (Q.point j)| * (Q.partition.cell j).volume := by
  classical
  let R : TaggedPartition I := {
    partition := Q.partition
    tag := Function.update Q.tag j x.val
    member := by
      intro i
      by_cases same : i = j
      · subst i
        simpa using inside
      · rw [Function.update_of_ne same]
        exact Q.member i }
  have changed : R.point j = x := by
    apply Subtype.ext
    simp [R, TaggedPartition.point]
  have unchanged (i : Q.partition.Index) (other : i ≠ j) :
      R.point i = Q.point i := Subtype.ext (Function.update_of_ne other _ _)
  refine ⟨R, rfl, ?_⟩
  rw [realRiemannSum, realRiemannSum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · have nonnegative : 0 ≤ (Q.partition.cell j).volume :=
      Finset.prod_nonneg fun i _ => sub_nonneg.mpr ((Q.partition.cell j).ordered i)
    rw [changed, ← sub_mul, abs_mul, abs_of_nonneg nonnegative]
  · intro i _ other
    rw [unchanged i other, sub_self]

-- PDF 126:22–34. On a fine partition the Cauchy estimate bounds
-- the difference of any two sums by 2. An unbounded cell would
-- violate this estimate by a change of one distinguished point.
theorem proposition_11_1_1_corrected (proper : I.Nondegenerate) {f : I.points → ℝ}
    (integrable : f ∈ RiemannIntegrableFunctions I) : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
  obtain ⟨A, limit⟩ := integrable
  obtain ⟨d, positive, estimate⟩ := (p125_l42 f A).mp limit 1 zero_lt_one
  obtain ⟨Q, fine⟩ := arbitrarilyFinePartitions I positive
  by_contra unbounded
  obtain ⟨j, large⟩ := unboundedOnOneCell Q.partition f unbounded
  have volume := Q.partition.cellVolumePositive proper j
  obtain ⟨x, inside, larger⟩ := large (2 / (Q.partition.cell j).volume + |f (Q.point j)|)
  obtain ⟨R, same, difference⟩ := changeOneTag Q f j x inside
  have tooLarge : 2 < |RiemannSum f R - RiemannSum f Q| := by
    rw [difference, ← div_lt_iff₀ volume]
    exact lt_of_lt_of_le (lt_sub_iff_add_lt.mpr larger) (abs_sub_abs_le_abs_sub _ _)
  have alsoFine : R.partition.mesh < d := same.symm ▸ fine
  have first := estimate R alsoFine
  have second := estimate Q fine
  rw [Real.norm_eq_abs] at first second
  have triangle := abs_sub_le (RiemannSum f R) A (RiemannSum f Q)
  rw [abs_sub_comm A] at triangle
  linarith

abbrev IntegrableOnNondegenerateIntervalIsBounded := @proposition_11_1_1_corrected

-- If one side collapses then that coordinate is constant in each
-- cell, and the product of the side lengths is zero for every cell.
theorem zeroIntegralOnFlatInterval {i : Fin n} (flat : I.lower i = I.upper i)
    (f : I.points → ℝ) : HasRiemannIntegral f 0 := by
  have vanishes (Q : TaggedPartition I) : RiemannSum f Q = 0 := by
    rw [realRiemannSum]
    apply Finset.sum_eq_zero
    intro j _
    let K := Q.partition.cell j
    have lower : K.lower ∈ I.points :=
      Q.partition.cellSubset j (fun k => ⟨le_rfl, K.ordered k⟩)
    have upper : K.upper ∈ I.points :=
      Q.partition.cellSubset j (fun k => ⟨K.ordered k, le_rfl⟩)
    have same : K.upper i = K.lower i :=
      le_antisymm ((upper i).2.trans (flat.ge.trans (lower i).1)) (K.ordered i)
    have volume : K.volume = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr same)
    exact mul_eq_zero_of_right _ volume
  unfold HasRiemannIntegral definition_11_1_7
  rw [show RiemannSum f = fun _ => 0 from funext vanishes]
  exact tendsto_const_nhds

-- The printed assertion lacks nondegeneracy. Take [0,1] × {0}
-- and the reciprocal of its first coordinate, with value 0 at 0.
theorem proposition_11_1_1_obstruction :
    ∃ K : CoordinateInterval 2, ∃ f ∈ RiemannIntegrableFunctions K,
      ¬ ∃ M : ℝ, ∀ x, |f x| ≤ M := by
  let K : CoordinateInterval 2 :=
    ⟨fun _ => 0, fun i => if i = 0 then 1 else 0, fun i => by split <;> simp⟩
  let f := fun x : K.points => (x.val 0)⁻¹
  have flat : K.lower 1 = K.upper 1 := by simp [K]
  refine ⟨K, f, ⟨0, zeroIntegralOnFlatInterval flat f⟩, ?_⟩
  rintro ⟨M, bound⟩
  let t := |M| + 1
  have atLeastOne : 1 ≤ t := le_add_of_nonneg_left (abs_nonneg _)
  have positive : 0 < t := zero_lt_one.trans_le atLeastOne
  let x := fun i : Fin 2 => if i = 0 then t⁻¹ else 0
  have member : x ∈ K.points := by
    intro i
    change 0 ≤ x i ∧ x i ≤ if i = 0 then 1 else 0
    by_cases first : i = 0
    · simpa [x, first] using And.intro (inv_nonneg.mpr positive.le)
        (inv_le_one_of_one_le₀ atLeastOne)
    · simp [x, first]
  have value : f ⟨x, member⟩ = t := by simp [f, x]
  have contradiction := bound ⟨x, member⟩
  rw [value, abs_of_pos positive] at contradiction
  exact (lt_add_of_le_of_pos (le_abs_self M) zero_lt_one).not_ge contradiction

abbrev UnboundedIntegrableFunctionOnFlatRectangle := proposition_11_1_1_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter11

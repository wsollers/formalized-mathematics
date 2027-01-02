import Zorich.MathematicalAnalysis2.Chapter11.OscillationCellCover
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IsLUB

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Filter Topology
noncomputable section

variable {n : ℕ} {I : CoordinateInterval n}

namespace IntervalPartition
variable (P : IntervalPartition I)

-- PDF 131:10–13. A cell is nonempty. Its infimum or supremum
-- may be infinite since Definition 10 does not assume boundedness.
def cellValues (f : I.points → ℝ) (i : P.Index) : Set EReal :=
  (fun x => (f x : EReal)) '' P.cellDomain i

theorem cellValues_nonempty (f : I.points → ℝ) (i : P.Index) : (P.cellValues f i).Nonempty := by
  have corner : (P.cell i).lower ∈ (P.cell i).points := fun k => ⟨le_rfl, (P.cell i).ordered k⟩
  let x : I.points := ⟨(P.cell i).lower, P.cellSubset i corner⟩
  exact ⟨f x, x, corner, rfl⟩

def cellInfimum (f : I.points → ℝ) (i : P.Index) := sInf (P.cellValues f i)
def cellSupremum (f : I.points → ℝ) (i : P.Index) := sSup (P.cellValues f i)

def weightedSum (v : P.Index → EReal) : EReal :=
  ∑ i, v i * ((P.cell i).volume : EReal)

theorem weightedSum_mono : Monotone P.weightedSum := by
  intro u v le
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (le i) (EReal.coe_nonneg.mpr (P.cell i).volume_nonneg)

-- Each admissible vector picks one actual function value per cell.
def samples (f : I.points → ℝ) : Set (P.Index → EReal) := univ.pi (P.cellValues f)

theorem weightedSum_real (v : P.Index → ℝ) :
    P.weightedSum (fun i => v i) = ((∑ i, v i * (P.cell i).volume : ℝ) : EReal) := by
  let inclusion : ℝ →+ EReal := ⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩
  exact (map_sum inclusion (fun i => v i * (P.cell i).volume) Finset.univ).symm

theorem taggedValues (f : I.points → ℝ) :
    P.weightedSum '' P.samples f =
      {s | ∃ T : TaggedPartition I, T.partition = P ∧ ((RiemannSum f T : ℝ) : EReal) = s} := by
  ext s
  constructor
  · rintro ⟨v, member, rfl⟩
    choose x inside values using fun i => member i (mem_univ i)
    let T : TaggedPartition I := ⟨P, fun i => (x i).val, inside⟩
    refine ⟨T, rfl, ?_⟩
    rw [realRiemannSum, ← show (fun i => (f (x i) : EReal)) = v from funext values]
    exact (P.weightedSum_real (fun i => f (x i))).symm
  · rintro ⟨T, rfl, rfl⟩
    refine ⟨fun i => f (T.point i), fun i _ => ⟨T.point i, T.member i, rfl⟩, ?_⟩
    rw [realRiemannSum]
    exact T.partition.weightedSum_real (fun i => f (T.point i))

-- At the lower endpoints every partial sum avoids +∞. At the
-- upper endpoints it avoids -∞. Thus addition is continuous there.
private theorem continuousWeight (v : P.Index → EReal)
    (oneSide : (∀ i, v i ≠ ⊤) ∨ (∀ i, v i ≠ ⊥)) :
    ContinuousAt P.weightedSum v := by
  let term := fun i => v i * ((P.cell i).volume : EReal)
  have partialSum (s : Finset P.Index) :
      ContinuousAt (fun w : P.Index → EReal => ∑ i ∈ s, w i * ((P.cell i).volume : EReal)) v := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (continuousAt_const : ContinuousAt (fun _ : P.Index → EReal => (0 : EReal)) v)
    | @insert i s absent ih =>
      simp only [Finset.sum_insert absent]
      have single : ContinuousAt (fun w : P.Index → EReal => w i * ((P.cell i).volume : EReal)) v :=
        EReal.Tendsto.mul_const (continuous_apply i).continuousAt
          (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
      have same : ((term i ≠ ⊤ ∨ ∑ j ∈ s, term j ≠ ⊥) ∧
          (term i ≠ ⊥ ∨ ∑ j ∈ s, term j ≠ ⊤)) := by
        rcases oneSide with below | above
        · have finiteAbove (k) : term k ≠ ⊤ := by
            have bounded : ∃ r : ℝ, v k ≤ r := by
              obtain ⟨r, le, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr (below k))
              exact ⟨r, le.le⟩
            obtain ⟨r, le⟩ := bounded
            have h := mul_le_mul_of_nonneg_right le (EReal.coe_nonneg.mpr (P.cell k).volume_nonneg)
            rw [← EReal.coe_mul] at h
            exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h
          refine ⟨.inl (finiteAbove i), .inr ?_⟩
          clear ih absent
          induction s using Finset.induction_on with
          | empty => simp
          | insert j t hj ht => rw [Finset.sum_insert hj]; exact EReal.add_ne_top (finiteAbove j) ht
        · have finiteBelow (k) : term k ≠ ⊥ := by
            obtain ⟨r, _, le⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr (above k))
            have h := mul_le_mul_of_nonneg_right le.le (EReal.coe_nonneg.mpr (P.cell k).volume_nonneg)
            rw [← EReal.coe_mul] at h
            exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h
          refine ⟨.inr ?_, .inl (finiteBelow i)⟩
          clear ih absent
          induction s using Finset.induction_on with
          | empty => simp
          | insert j t hj ht =>
            rw [Finset.sum_insert hj]
            exact EReal.add_ne_bot_iff.mpr ⟨finiteBelow j, ht⟩
      exact (EReal.continuousAt_add (p := (term i, ∑ j ∈ s, term j)) same.1 same.2).tendsto.comp
        (single.prodMk_nhds ih)
  exact partialSum Finset.univ

end IntervalPartition

-- PDF 131:10–13. The two extrema on a single cell.
def p131_l10 (f : I.points → ℝ) (P : IntervalPartition I) (i : P.Index) : EReal × EReal :=
  (P.cellInfimum f i, P.cellSupremum f i)

abbrev CellExtrema := @p131_l10

-- PDF 131:14–23. A factor of zero makes even an unbounded
-- cell contribute zero to both sums.
def definition_11_1_10 (f : I.points → ℝ) (P : IntervalPartition I) : EReal × EReal :=
  (P.weightedSum (fun i => (CellExtrema f P i).1), P.weightedSum (fun i => (CellExtrema f P i).2))

abbrev DarbouxSums := @definition_11_1_10

-- PDF 131:24–26, 35–37. Approximate all the individual extrema
-- simultaneously. The weighted sum of the limits lies in the
-- closure of the tagged sums, even when no tag attains an extremum.
theorem lemma_11_1_5_a (f : I.points → ℝ) (P : IntervalPartition I) :
    let sums := {s : EReal | ∃ T : TaggedPartition I, T.partition = P ∧
      ((RiemannSum f T : ℝ) : EReal) = s}
    IsGLB sums (DarbouxSums f P).1 ∧ IsLUB sums (DarbouxSums f P).2 := by
  dsimp only
  rw [← P.taggedValues f]
  have lowerLimit : P.cellInfimum f ∈ closure (P.samples f) :=
    mem_closure_pi.mpr fun i _ => (isGLB_sInf _).mem_closure (P.cellValues_nonempty f i)
  have upperLimit : P.cellSupremum f ∈ closure (P.samples f) :=
    mem_closure_pi.mpr fun i _ => (isLUB_sSup _).mem_closure (P.cellValues_nonempty f i)
  have below (i) : P.cellInfimum f i ≠ ⊤ := by
    obtain ⟨_, x, member, rfl⟩ := P.cellValues_nonempty f i
    exact ne_top_of_le_ne_top (EReal.coe_ne_top (f x))
      (sInf_le (show (f x : EReal) ∈ P.cellValues f i from ⟨x, member, rfl⟩))
  have above (i) : P.cellSupremum f i ≠ ⊥ := by
    obtain ⟨_, x, member, rfl⟩ := P.cellValues_nonempty f i
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot (f x))
      (le_sSup (show (f x : EReal) ∈ P.cellValues f i from ⟨x, member, rfl⟩))
  constructor
  · constructor
    · rintro _ ⟨v, actual, rfl⟩
      exact P.weightedSum_mono (fun i => sInf_le (actual i (mem_univ i)))
    · intro b bound
      have limit := mem_closure_image (P.continuousWeight _ (.inl below)) lowerLimit
      exact closure_minimal (show P.weightedSum '' P.samples f ⊆ Ici b from
        fun _ member => bound member) isClosed_Ici limit
  · constructor
    · rintro _ ⟨v, actual, rfl⟩
      exact P.weightedSum_mono (fun i => le_sSup (actual i (mem_univ i)))
    · intro b bound
      have limit := mem_closure_image (P.continuousWeight _ (.inr above)) upperLimit
      exact closure_minimal (show P.weightedSum '' P.samples f ⊆ Iic b from
        fun _ member => bound member) isClosed_Iic limit

abbrev DarbouxSumsAreExtremaOfTaggedSums := @lemma_11_1_5_a

theorem taggedSumBetweenDarbouxSums (f : I.points → ℝ) (T : TaggedPartition I) :
    (DarbouxSums f T.partition).1 ≤ ((RiemannSum f T : ℝ) : EReal) ∧
      ((RiemannSum f T : ℝ) : EReal) ≤ (DarbouxSums f T.partition).2 := by
  obtain ⟨lower, upper⟩ := lemma_11_1_5_a f T.partition
  exact ⟨lower.1 ⟨T, rfl, rfl⟩, upper.1 ⟨T, rfl, rfl⟩⟩

end
end Zorich.MathematicalAnalysis2.Chapter11

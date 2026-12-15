import Tao.Analysis1.Chapter08.Families
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

noncomputable section
namespace Tao.Analysis1.Chapter08
open Chapter07 Finset Function
variable {f : ℕ × ℕ → ℝ}

-- 206:51-52 The inverse listing of a finite set of pairs has a common natural bound.
theorem p206_l51_hint (s : Finset (ℕ × ℕ)) :
    ∃ e : ℕ ≃ ℕ × ℕ, ∃ k, ∀ p ∈ s, e.symm p ≤ k := by
  obtain ⟨e⟩ := ListNaturalPairs
  exact ⟨e,BoundSelectedIndices e s⟩
abbrev BoundFinitePairLabels := p206_l51_hint

-- 206:49-52 Every finite subsum of a nonnegative array is bounded by its total.
theorem p206_l49 (h : Summable f) (p : ∀ i, 0 ≤ f i) (s : Finset (ℕ × ℕ)) :
    ∑ i ∈ s, f i ≤ ∑' i, f i := h.sum_le_tsum s fun i _ => p i
abbrev FiniteArrayBound := @p206_l49

-- 206:52-56 Fix the row n; its prefixes through M are bounded and its series converges.
theorem p206_l53 (h : Summable f) (p : ∀ i, 0 ≤ f i) (n : ℕ) :
    (∀ M, ∑ m ∈ range (M+1), f (n,m) ≤ ∑' i, f i) ∧
      SumsTo (fun m => f (n,m)) (∑' m, f (n,m)) := by
  refine ⟨fun M => ?_,(h.prod_factor n).hasSum.tendsto_sum_nat⟩
  simpa [sum_product] using p206_l49 h p ({n} ×ˢ range (M+1))
abbrev BoundedRowPrefixes := @p206_l53

def box (N M : ℕ) := range (N+1) ×ˢ range (M+1)

-- 206:57-69 The inclusive rectangle gives the double prefix exactly.
theorem p206_l57 (h : Summable f) (p : ∀ i, 0 ≤ f i) (N M : ℕ) :
    (∑ n ∈ range (N+1), ∑ m ∈ range (M+1), f (n,m)) = ∑ i ∈ box N M, f i ∧
    ∑ i ∈ box N M, f i ≤ ∑' i, f i :=
  ⟨(sum_product ..).symm,p206_l49 h p _⟩
abbrev ClosedRectangleTotal := @p206_l57

-- 206:69-207:11 Pass the column cutoff to the limit by induction on the last row.
theorem p207_l04_hint (h : Summable f) (N : ℕ) :
    Chapter06.Approaches (fun k => ∑ n ∈ range (N+1), Prefix (fun m => f (n,m)) k)
      (∑ n ∈ range (N+1), ∑' m, f (n,m)) := by
  induction N with
  | zero => simpa using (show SumsTo (fun m => f (0,m)) (∑' m, f (0,m)) from
      (h.prod_factor 0).hasSum.tendsto_sum_nat)
  | succ N ih =>
    have row : SumsTo (fun m => f (N+1,m)) (∑' m, f (N+1,m)) :=
      (h.prod_factor (N+1)).hasSum.tendsto_sum_nat
    simpa only [sum_range_succ] using ih.add row
abbrev RectangleLimitByInduction := @p207_l04_hint

-- 206:69-207:23 The rows sum to a convergent series; all its prefixes and its limit are bounded.
theorem p207_l04 (h : Summable f) (p : ∀ i, 0 ≤ f i) :
    (∀ N, ∑ n ∈ range (N+1), ∑' m, f (n,m) ≤ ∑' i, f i) ∧
    SeriesConverges (fun n => ∑' m, f (n,m)) ∧ (∑' n, ∑' m, f (n,m)) ≤ ∑' i, f i := by
  refine ⟨fun N => ?_,⟨_,h.prod.hasSum.tendsto_sum_nat⟩,h.tsum_prod.ge⟩
  rw [h.tsum_prod]
  exact h.prod.sum_le_tsum _ fun n _ => tsum_nonneg fun m => p (n,m)
abbrev RowPrefixAndLimitBound := @p207_l04

-- 207:24-32 Any strict gap contradicts the estimate for half that gap.
theorem p207_l32 (L x : ℝ) (h : ∀ ε > 0, L - ε ≤ x) : L ≤ x := by
  by_contra! lt
  linarith [h ((L-x)/2) (by linarith)]
abbrev CloseLowerGap := p207_l32

-- 207:33-35 Approximate the total from below by a finite subsum.
theorem p207_l35 (h : Summable f) {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset (ℕ × ℕ), (∑' i, f i) - ε ≤ ∑ i ∈ s, f i := by
  obtain ⟨s,hs⟩ := (h.hasSum.eventually_const_lt (sub_lt_self _ he)).exists
  exact ⟨s,hs.le⟩
abbrev ApproximateByFiniteArray := @p207_l35

-- 207:35-37 Enlarge both endpoints when adding a point to a finite selection.
theorem p207_l37 (s : Finset (ℕ × ℕ)) : ∃ N M, s ⊆ box N M := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,empty_subset _⟩
  | @insert i s _ ih =>
    obtain ⟨N,M,h⟩ := ih
    refine ⟨max N i.1,max M i.2,insert_subset_iff.mpr ⟨?_,?_⟩⟩
    · simp [box, Nat.lt_succ_iff]
    · intro j hj
      have k := h hj
      simp only [box,mem_product,mem_range] at k ⊢
      omega
abbrev FiniteRectangleCover := p207_l37

-- 207:38-73 The rectangle captures the desired mass; completing rows and columns can only add.
theorem p207_l50 (h : Summable f) (p : ∀ i, 0 ≤ f i) (ε : ℝ) (he : 0 < ε) :
    ∃ N M, (∑' i, f i) - ε ≤ ∑ i ∈ box N M, f i ∧
      (∑ i ∈ box N M, f i) ≤ ∑ n ∈ range (N+1), ∑' m, f (n,m) ∧
      (∑ n ∈ range (N+1), ∑' m, f (n,m)) ≤ ∑' n, ∑' m, f (n,m) := by
  obtain ⟨s,hs⟩ := p207_l35 h he
  obtain ⟨N,M,hb⟩ := p207_l37 s
  refine ⟨N,M,hs.trans (sum_le_sum_of_subset_of_nonneg hb fun i _ _ => p i),?_,
    h.prod.sum_le_tsum _ fun n _ => tsum_nonneg fun m => p (n,m)⟩
  rw [← (p206_l57 h p N M).1]
  exact sum_le_sum fun n _ => (h.prod_factor n).sum_le_tsum _ fun m _ => p (n,m)
abbrev CaptureMassInRectangle := @p207_l50

-- 207:74 Nonnegative Fubini from the two bounds.
theorem p207_l74 (h : Summable f) (p : ∀ i, 0 ≤ f i) :
    (∑' n, ∑' m, f (n,m)) = ∑' i, f i := by
  refine le_antisymm (p207_l04 h p).2.2 (p207_l32 _ _ fun ε he => ?_)
  obtain ⟨_,_,a,b,c⟩ := p207_l50 h p ε he
  exact a.trans (b.trans c)
abbrev FubiniNonnegative := @p207_l74

-- 207:75-78 Nonpositive terms reduce by negation.
theorem p207_l76 (h : Summable f) (p : ∀ i, f i ≤ 0) :
    (∑' n, ∑' m, f (n,m)) = ∑' i, f i := by
  simpa [tsum_neg] using p207_l74 (f := fun i => -f i) h.neg (fun i => neg_nonneg.mpr (p i))
abbrev FubiniNonpositive := @p207_l76

-- 207:78-89 Split into positive and signed negative parts, both summable.
theorem p207_l79 (h : Summable f) :
    (∀ i, f i = max (f i) 0 + min (f i) 0) ∧
    Summable (fun i => max (f i) 0) ∧ Summable (fun i => min (f i) 0) := by
  have a : Summable (fun i => max (f i) 0) := by
    refine h.abs.of_nonneg_of_le (fun i => le_max_right _ _) fun i => ?_
    exact max_le (le_abs_self _) (abs_nonneg _)
  have b (i) : f i = max (f i) 0 + min (f i) 0 := by
    rcases le_total (f i) 0 with hi | hi <;> simp [max_eq_left,max_eq_right,min_eq_left,min_eq_right,hi]
  refine ⟨b,a,(h.sub a).congr fun i => ?_⟩
  change f i - max (f i) 0 = min (f i) 0
  linarith [b i]
abbrev SignedArrayParts := @p207_l79

-- 207:87-89 Add the two one-sign identities, first within each row and then over rows.
theorem p207_l88 (h : Summable f) : (∑' n, ∑' m, f (n,m)) = ∑' p, f p := by
  obtain ⟨eq,a,b⟩ := SignedArrayParts h
  have rows (n : ℕ) : (∑' m, f (n,m)) =
      (∑' m, max (f (n,m)) 0) + ∑' m, min (f (n,m)) 0 := by
    rw [← (a.prod_factor n).tsum_add (b.prod_factor n)]
    exact tsum_congr fun m => eq (n,m)
  simp_rw [rows]
  rw [a.prod.tsum_add b.prod,FubiniNonnegative a (fun _ => le_max_right _ _),
    FubiniNonpositive b (fun _ => min_le_right _ _),← a.tsum_add b]
  exact tsum_congr fun p => (eq p).symm
abbrev AddOneSignIdentities := @p207_l88

-- 206:34-38 Swapping the pair coordinates preserves the joint total.
theorem p206_l35 (f : ℕ × ℕ → ℝ) :
    (∑' p : ℕ × ℕ, f p.swap) = ∑' p, f p := (Equiv.prodComm ℕ ℕ).tsum_eq f
abbrev ArrayTransposeSum := p206_l35

-- 205:49-206:33 Both iterated sums converge from zero and agree with the joint sum.
theorem theorem_8_2_2 (h : ListAbsolute f) :
    (∀ n, Absolute (fun m => f (n,m))) ∧ (∀ m, Absolute (fun n => f (n,m))) ∧
    Absolute (fun n => ∑' m, f (n,m)) ∧ Absolute (fun m => ∑' n, f (n,m)) ∧
    SumsTo (fun n => ∑' m, f (n,m)) (∑' p, f p) ∧
    (∑' p, f p) = (∑' p : ℕ × ℕ, f p.swap) ∧
    SumsTo (fun m => ∑' n, f (n,m)) (∑' p, f p) := by
  have k := (ListedSummability corollary_8_1_13).mp h
  refine ⟨fun n => (AbsoluteSummabilityBridge _).mpr (k.prod_factor n),
    fun m => (AbsoluteSummabilityBridge _).mpr (k.prod_symm.prod_factor m),
    (AbsoluteSummabilityBridge _).mpr k.prod,(AbsoluteSummabilityBridge _).mpr k.prod_symm.prod,
    ?_,(p206_l35 f).symm,?_⟩
  · rw [k.tsum_prod]
    exact k.prod.hasSum.tendsto_sum_nat
  · rw [← p206_l35 f,k.prod_symm.tsum_prod]
    exact k.prod_symm.prod.hasSum.tendsto_sum_nat
abbrev AbsoluteDoubleSeries := @theorem_8_2_2

-- 206:31-33 The Chapter 1 matrix has converging iterates but fails joint absolute convergence.
theorem p206_l33 : ¬ ListAbsolute (uncurry Chapter01.LowerBidiagonalMatrix) := by
  intro h
  have k := (ListedSummability corollary_8_1_13).mp h
  exact Chapter01.UnequalIteratedMatrixSums.2.2.2.2 k.tsum_comm.symm
abbrev BidiagonalNotJointlySummable := p206_l33

end Tao.Analysis1.Chapter08

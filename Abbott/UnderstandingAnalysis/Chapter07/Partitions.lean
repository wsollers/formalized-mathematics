import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
Partitions, sums and the two integrals of Section 7.2. A sum over a partition is
the integral of a step function, so comparing two sums, even over different
partitions, only needs a comparison of step values on overlapping cells.
-/

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology

noncomputable section
variable {a b z M : ℝ} {f : ℝ → ℝ} {n m : ℕ} {p q t v w : ℕ → ℝ}

abbrev GloballyBoundedOn (f : ℝ → ℝ) (A : Set ℝ) : Prop := ∃ M : ℝ, ∀ x ∈ A, |f x| ≤ M

abbrev IntervalPartition (a b : ℝ) (n : ℕ) (p : ℕ → ℝ) : Prop :=
  0 < n ∧ p 0 = a ∧ p n = b ∧ ∀ i < n, p i < p (i+1)

abbrev TagsOn (n : ℕ) (p t : ℕ → ℝ) : Prop := ∀ i < n, t i ∈ Icc (p i) (p (i+1))
abbrev MeshBelow (n : ℕ) (p : ℕ → ℝ) (δ : ℝ) : Prop := ∀ i < n, p (i+1)-p i < δ
abbrev TaggedSum (f : ℝ → ℝ) (n : ℕ) (p t : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (p (i+1)-p i)*f (t i)

def UpperSum (f : ℝ → ℝ) (n : ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (p (i+1)-p i)*sSup (f '' Icc (p i) (p (i+1)))
def LowerSum (f : ℝ → ℝ) (n : ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (p (i+1)-p i)*sInf (f '' Icc (p i) (p (i+1)))

/-- The integral as a limit of tagged sums over partitions of small mesh. -/
def HasRiemannIntegral (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  a < b ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (p t : ℕ → ℝ),
    IntervalPartition a b n p → MeshBelow n p δ → TagsOn n p t → |TaggedSum f n p t-I| < ε
abbrev RiemannIntegrable (f : ℝ → ℝ) (a b : ℝ) : Prop := ∃ I, HasRiemannIntegral f a b I

/-- The partition `q` contains every point of `p`. -/
abbrev PartitionRefines (m : ℕ) (q : ℕ → ℝ) (n : ℕ) (p : ℕ → ℝ) : Prop :=
  ∀ i ≤ n, ∃ j ≤ m, q j = p i
abbrev PartitionSumValues (F : ℕ → (ℕ → ℝ) → ℝ) (a b : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (p : ℕ → ℝ), IntervalPartition a b n p ∧ F n p = r}

def UpperIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ := sInf (PartitionSumValues (UpperSum f) a b)
def LowerIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ := sSup (PartitionSumValues (LowerSum f) a b)
def DarbouxIntegrable (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ GloballyBoundedOn f (Icc a b) ∧ LowerIntegral f a b = UpperIntegral f a b

theorem pointsMonotone (h : IntervalPartition a b n p) {i j : ℕ} (k : i ≤ j) (l : j ≤ n) :
    p i ≤ p j := by
  induction j, k using Nat.le_induction with
  | base => exact le_rfl
  | succ j k ih => exact (ih (by omega)).trans (h.2.2.2 j l).le

theorem cellSubset (h : IntervalPartition a b n p) {i : ℕ} (k : i < n) :
    Icc (p i) (p (i+1)) ⊆ Icc a b := by
  rw [← h.2.1,← h.2.2.1]
  exact Icc_subset_Icc (pointsMonotone h (Nat.zero_le i) k.le) (pointsMonotone h k le_rfl)

theorem partitionLength (h : IntervalPartition a b n p) :
    ∑ i ∈ Finset.range n, (p (i+1)-p i) = b-a := by
  rw [Finset.sum_range_sub,h.2.1,h.2.2.1]

theorem finePartition (r : a < b) {δ : ℝ} (d : 0 < δ) :
    ∃ n p, IntervalPartition a b n p ∧ MeshBelow n p δ := by
  obtain ⟨n,k⟩ := exists_nat_gt ((b-a)/δ)
  have pos : (0:ℝ) < n := (div_pos (sub_pos.mpr r) d).trans k
  have s (i : ℕ) : a+((i+1:ℕ):ℝ)*((b-a)/n)-(a+(i:ℝ)*((b-a)/n)) = (b-a)/n := by push_cast; ring
  refine ⟨n,fun i => a+i*((b-a)/n),⟨by exact_mod_cast pos,by simp,?_,fun i _ => ?_⟩,fun i _ => ?_⟩
  · field_simp; ring
  · exact sub_pos.mp ((s i).symm ▸ div_pos (sub_pos.mpr r) pos)
  · exact (s i).trans_lt ((div_lt_comm₀ pos d).mpr k)

/-! ### Step functions -/

def stepFunction (n : ℕ) (p v : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (Ioo (p i) (p (i+1))).indicator (fun _ => v i) z

theorem halfOpenCell (h : IntervalPartition a b n p) (k : z ∈ Ico a b) :
    ∃ i < n, z ∈ Ico (p i) (p (i+1)) := by
  classical
  have e : ∃ i, z < p i := ⟨n,h.2.2.1.symm ▸ k.2⟩
  obtain ⟨i,hi⟩ : ∃ i, Nat.find e = i+1 := Nat.exists_eq_succ_of_ne_zero fun c => by
    have := Nat.find_spec e
    rw [c,h.2.1] at this; exact this.not_ge k.1
  refine ⟨i,?_,not_lt.mp (Nat.find_min e (hi ▸ i.lt_succ_self)),hi ▸ Nat.find_spec e⟩
  have := Nat.find_min' e (h.2.2.1.symm ▸ k.2)
  omega

theorem findCell (h : IntervalPartition a b n p) (k : z ∈ Ioo a b) (l : z ∉ range p) :
    ∃ i < n, z ∈ Ioo (p i) (p (i+1)) := by
  obtain ⟨i,hi,u,v⟩ := halfOpenCell h (Ioo_subset_Ico_self k)
  exact ⟨i,hi,u.lt_of_ne fun c => l ⟨i,c⟩,v⟩

theorem stepsOnCell (h : IntervalPartition a b n p) {i : ℕ} (k : i < n)
    (l : z ∈ Ioo (p i) (p (i+1))) : stepFunction n p v z = v i := by
  rw [stepFunction,Finset.sum_eq_single i,indicator_of_mem l]
  · intro j hj ne
    refine indicator_of_notMem (fun c => ?_) _
    rcases ne.lt_or_gt with s|s
    · exact ((l.1.trans c.2).trans_le (pointsMonotone h s k.le)).false
    · exact ((c.1.trans l.2).trans_le (pointsMonotone h s (Finset.mem_range.mp hj).le)).false
  · exact fun c => (c (Finset.mem_range.mpr k)).elim

theorem stepsOutside (h : IntervalPartition a b n p) (k : z ∉ Ioo a b) : stepFunction n p v z = 0 :=
  Finset.sum_eq_zero fun _ hi => indicator_of_notMem (fun c => k
    ⟨(cellSubset h (Finset.mem_range.mp hi) (left_mem_Icc.mpr (c.1.trans c.2).le)).1.trans_lt c.1,
      c.2.trans_le (cellSubset h (Finset.mem_range.mp hi) (right_mem_Icc.mpr (c.1.trans c.2).le)).2⟩) _

theorem stepsMeasurable (n : ℕ) (p v : ℕ → ℝ) : Measurable (stepFunction n p v) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.indicator measurableSet_Ioo

theorem stepsIntegrable (n : ℕ) (p v : ℕ → ℝ) : Integrable (stepFunction n p v) :=
  integrable_finsetSum _ fun _ _ =>
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo

theorem stepsIntegral (h : IntervalPartition a b n p) (v : ℕ → ℝ) :
    ∫ z, stepFunction n p v z = ∑ i ∈ Finset.range n, (p (i+1)-p i)*v i := by
  unfold stepFunction
  rw [integral_finsetSum _ fun _ _ =>
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_indicator_const _ measurableSet_Ioo,Real.volume_real_Ioo_of_le
    (h.2.2.2 i (Finset.mem_range.mp hi)).le,smul_eq_mul]

theorem offPoints (p : ℕ → ℝ) : ∀ᵐ z, z ∉ range p := (countable_range p).ae_notMem _

/-- Two partition sums compare when their values do on overlapping cells. -/
theorem compareSums (h : IntervalPartition a b n p) (k : IntervalPartition a b m q)
    (H : ∀ i < n, ∀ j < m, ∀ z ∈ Ioo (p i) (p (i+1)), z ∈ Ioo (q j) (q (j+1)) → v i ≤ w j) :
    ∑ i ∈ Finset.range n, (p (i+1)-p i)*v i ≤ ∑ j ∈ Finset.range m, (q (j+1)-q j)*w j := by
  rw [← stepsIntegral h,← stepsIntegral k]
  refine integral_mono_ae (stepsIntegrable ..) (stepsIntegrable ..) ?_
  filter_upwards [offPoints p,offPoints q] with z r s
  by_cases l : z ∈ Ioo a b
  · obtain ⟨i,hi,u⟩ := findCell h l r
    obtain ⟨j,hj,x⟩ := findCell k l s
    rw [stepsOnCell h hi u,stepsOnCell k hj x]
    exact H i hi j hj z u x
  · rw [stepsOutside h l,stepsOutside k l]

/-! ### Lower and upper sums -/

theorem valueBounds {c d : ℝ} (h : GloballyBoundedOn f (Icc a b)) (s : Icc c d ⊆ Icc a b)
    (k : z ∈ Icc c d) : sInf (f '' Icc c d) ≤ f z ∧ f z ≤ sSup (f '' Icc c d) := by
  obtain ⟨M,h⟩ := h
  exact ⟨csInf_le ⟨-M,forall_mem_image.mpr fun y i => (abs_le.mp (h y (s i))).1⟩ ⟨z,k,rfl⟩,
    le_csSup ⟨M,forall_mem_image.mpr fun y i => (abs_le.mp (h y (s i))).2⟩ ⟨z,k,rfl⟩⟩

theorem taggedBetween (h : GloballyBoundedOn f (Icc a b)) (k : IntervalPartition a b n p)
    (l : TagsOn n p t) : TaggedSum f n p t ∈ Icc (LowerSum f n p) (UpperSum f n p) := by
  constructor <;> refine Finset.sum_le_sum fun i hi => ?_ <;>
    have r := Finset.mem_range.mp hi <;> have s := sub_nonneg.mpr (k.2.2.2 i r).le
  · exact mul_le_mul_of_nonneg_left (valueBounds h (cellSubset k r) (l i r)).1 s
  · exact mul_le_mul_of_nonneg_left (valueBounds h (cellSubset k r) (l i r)).2 s

theorem lowerBelowUpper (h : GloballyBoundedOn f (Icc a b)) (k : IntervalPartition a b n p)
    (l : IntervalPartition a b m q) : LowerSum f n p ≤ UpperSum f m q :=
  compareSums k l fun _ i _ j _ u v =>
    (valueBounds h (cellSubset k i) (Ioo_subset_Icc_self u)).1.trans
      (valueBounds h (cellSubset l j) (Ioo_subset_Icc_self v)).2

theorem refinedCell (_ : IntervalPartition a b n p) (l : IntervalPartition a b m q)
    (r : PartitionRefines m q n p) {i j : ℕ} (hi : i < n) (hj : j < m)
    (u : z ∈ Ioo (p i) (p (i+1))) (v : z ∈ Ioo (q j) (q (j+1))) :
    Icc (q j) (q (j+1)) ⊆ Icc (p i) (p (i+1)) := by
  obtain ⟨c,hc,e⟩ := r i hi.le
  obtain ⟨d,hd,g⟩ := r (i+1) hi
  refine Icc_subset_Icc (e ▸ pointsMonotone l ?_ hj.le) (g ▸ pointsMonotone l ?_ hd)
  · by_contra! s
    exact ((u.1.trans v.2).trans_le (pointsMonotone l s hc)).ne e.symm
  · by_contra! s
    exact ((v.1.trans u.2).trans_le' (pointsMonotone l (Nat.lt_succ_iff.mp s) hj.le)).ne g

theorem refinedSums (h : GloballyBoundedOn f (Icc a b)) (k : IntervalPartition a b n p)
    (l : IntervalPartition a b m q) (r : PartitionRefines m q n p) :
    LowerSum f n p ≤ LowerSum f m q ∧ UpperSum f m q ≤ UpperSum f n p := by
  have ne (j) (hj : j < m) := (nonempty_Icc.mpr (l.2.2.2 j hj).le).image f
  constructor
  · refine compareSums k l fun i hi j hj z u v => le_csInf (ne j hj) (forall_mem_image.mpr
      fun y hy => (valueBounds h (cellSubset k hi) (refinedCell k l r hi hj u v hy)).1)
  · refine compareSums l k fun j hj i hi z v u => csSup_le (ne j hj) (forall_mem_image.mpr
      fun y hy => (valueBounds h (cellSubset k hi) (refinedCell k l r hi hj u v hy)).2)

theorem integralBounds (r : a < b) (h : GloballyBoundedOn f (Icc a b)) :
    IsLUB (PartitionSumValues (LowerSum f) a b) (LowerIntegral f a b) ∧
    IsGLB (PartitionSumValues (UpperSum f) a b) (UpperIntegral f a b) := by
  obtain ⟨n,p,k,_⟩ := finePartition r one_pos
  constructor
  · refine isLUB_csSup ⟨_,n,p,k,rfl⟩ ⟨UpperSum f n p,?_⟩
    rintro _ ⟨m,q,l,rfl⟩; exact lowerBelowUpper h l k
  · refine isGLB_csInf ⟨_,n,p,k,rfl⟩ ⟨LowerSum f n p,?_⟩
    rintro _ ⟨m,q,l,rfl⟩; exact lowerBelowUpper h k l

theorem lowerIntegralLe (r : a < b) (h : GloballyBoundedOn f (Icc a b)) :
    LowerIntegral f a b ≤ UpperIntegral f a b := by
  refine (integralBounds r h).1.2 ?_
  rintro _ ⟨n,p,k,rfl⟩
  refine (integralBounds r h).2.2 ?_
  rintro _ ⟨m,q,l,rfl⟩; exact lowerBelowUpper h k l

/-- Equal integrals give lower and upper sums as close as we like. -/
theorem closeSums (h : DarbouxIntegrable f a b) {ε : ℝ} (e : 0 < ε) :
    ∃ n p m q, IntervalPartition a b n p ∧ IntervalPartition a b m q ∧
      UpperSum f m q-LowerSum f n p < ε := by
  obtain ⟨r,k,l⟩ := h
  obtain ⟨_,⟨n,p,u,rfl⟩,s,_⟩ := (integralBounds r k).1.exists_between
    (sub_lt_self (LowerIntegral f a b) (half_pos e))
  obtain ⟨_,⟨m,q,v,rfl⟩,_,t⟩ := (integralBounds r k).2.exists_between
    (lt_add_of_pos_right (UpperIntegral f a b) (half_pos e))
  exact ⟨n,p,m,q,u,v,by linarith⟩

theorem equalOfGaps (r : a < b) (h : GloballyBoundedOn f (Icc a b))
    (k : ∀ ε : ℝ, 0 < ε → ∃ n p, IntervalPartition a b n p ∧ UpperSum f n p-LowerSum f n p < ε) :
    LowerIntegral f a b = UpperIntegral f a b := by
  refine le_antisymm (lowerIntegralLe r h) (le_of_forall_pos_le_add fun ε e => ?_)
  obtain ⟨n,p,l,s⟩ := k ε e
  linarith [(integralBounds r h).1.1 ⟨n,p,l,rfl⟩,(integralBounds r h).2.1 ⟨n,p,l,rfl⟩]

end
end Abbott.UnderstandingAnalysis.Chapter07

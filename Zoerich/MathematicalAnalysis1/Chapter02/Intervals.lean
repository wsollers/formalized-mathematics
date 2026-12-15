import Zoerich.MathematicalAnalysis1.Chapter02.Models
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Set.Infinite

namespace Zoerich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set Filter Topology

-- 92:7-10 definition IndexedSequence | Index zero stores the first term.
abbrev definition_2_3_1 (X : Type*) := ℕ → X

-- 92:11-12 definition NestedSequence | Successive inclusion is equivalent to global reverse inclusion.
theorem definition_2_3_2 {X : Type*} (s : ℕ → Set X) :
    Antitone s ↔ ∀ n, s (n+1) ⊆ s n :=
  ⟨fun h n => h (Nat.le_succ _),antitone_nat_of_succ_le⟩

universe u
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def CC (K : Type*) [LinearOrder K] := ∀ a b : ℕ → K, (∀ n, a n ≤ b n) →
  Antitone (fun i => Icc (a i) (b i)) → ∃ c, ∀ n, c ∈ Icc (a n) (b n)

lemma crossBounds {ι : Type*} (a b : ι → K) (h : ∀ i, a i ≤ b i)
    (t : ∀ i j, Icc (a i) (b i) ⊆ Icc (a j) (b j) ∨ Icc (a j) (b j) ⊆ Icc (a i) (b i))
    (i j : ι) : a i ≤ b j := by
  rcases t i j with l|l
  · exact (l (left_mem_Icc.mpr (h i))).2
  · exact (l (right_mem_Icc.mpr (h j))).1

lemma nestedOfSep (h : definition_2_1_1 K) : CC K := by
  intro a b k t
  have c := crossBounds a b k fun i j => (le_total j i).imp (fun e => t e) (fun e => t e)
  obtain ⟨x,l,u⟩ := h (range a) (range b) (range_nonempty a) (range_nonempty b)
    (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact c i j)
  exact ⟨x,fun n => ⟨l (mem_range_self n),u (mem_range_self n)⟩⟩

-- 92:13-30 lemma NestedIntervals | Common point; arbitrarily short members force uniqueness.
theorem lemma_2_3_1 (a b : ℕ → ℝ) (k : ∀ i, a i ≤ b i)
    (t : Antitone fun i => Icc (a i) (b i)) :
    ∃ c, (∀ i, c ∈ Icc (a i) (b i)) ∧
      ((∀ ε : ℝ, 0 < ε → ∃ i, b i-a i < ε) → ∀ d, (∀ i, d ∈ Icc (a i) (b i)) → d = c) := by
  obtain ⟨c,h⟩ := nestedOfSep completeness_2_1 a b k t
  refine ⟨c,h,fun p d q => ?_⟩
  by_contra e
  obtain ⟨i,r⟩ := p |d-c| (abs_pos.mpr (sub_ne_zero.mpr e))
  exact r.not_ge (abs_le.mpr ⟨by linarith [(h i).2,(q i).1],by linarith [(h i).1,(q i).2]⟩)

-- 92:25-27 counterexample EndpointDistance | The endpoints themselves attain the length.
theorem p092_l26_obstruction : (0 : ℝ) ∈ Icc 0 1 ∧ (1 : ℝ) ∈ Icc 0 1 ∧
    ¬ (1 : ℝ)-0 < 1-0 := by norm_num

-- 92:25-27 claim ClosedDistance | The weak bound suffices.
theorem p092_l26_corrected {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    y-x ≤ b-a := sub_le_sub hy.2 hx.1

-- 92:33-38 definition CoverSubsystem | Cover and subsystem predicates.
abbrev definition_2_3_3 {α : Type*} (S T : Set (Set α)) (Y : Set α) := (Y ⊆ ⋃₀ S,T ⊆ S)

def HB (K : Type u) [LinearOrder K] := ∀ (a b : K) (ι : Type u) (l r : ι → K),
  Icc a b ⊆ ⋃ i, Ioo (l i) (r i) → ∃ t : Finset ι, Icc a b ⊆ ⋃ i ∈ t, Ioo (l i) (r i)

-- 93:4-21 lemma BorelLebesgue | A finite subfamily of the given open intervals covers the closed interval.
theorem lemma_2_3_2 {ι : Type*} (a b : ℝ) (l u : ι → ℝ)
    (h : Icc a b ⊆ ⋃ i, Ioo (l i) (u i)) :
    ∃ t : Finset ι, Icc a b ⊆ ⋃ i ∈ t, Ioo (l i) (u i) :=
  isCompact_Icc.elim_finite_subcover _ (fun _ => isOpen_Ioo) h

-- 93:11-14 counterexample BisectionIndex | At index one the printed factor incorrectly halves the initial positive length.
theorem p093_l13_obstruction : (1 : ℝ) ≠ 1*2^(-1 : ℤ) := by norm_num

-- 93:11-20 claim BisectionLength | With zero-based labels the nth length is the original times two to minus n.
theorem p093_l13_corrected (d : ℕ → ℝ) (h : ∀ n, d (n+1) = d n / 2) (n : ℕ) :
    d n = d 0*(1/2)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [h,ih,pow_succ]; ring

-- 93:26-27 definition IntervalLimitPoint | Every interval about the point meets the set infinitely often.
def definition_2_3_4 (S : Set K) (p : K) :=
  ∀ a b, a < p → p < b → (Ioo a b ∩ S).Infinite

def BW (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :=
  ∀ S : Set K, BddAbove S → BddBelow S → S.Infinite → ∃ p, definition_2_3_4 S p

-- 93:28-29 exercise PuncturedTest | Equivalence to Mathlib accumulation and the punctured interval criterion.
theorem p093_l28 (S : Set ℝ) (p : ℝ) :
    (definition_2_3_4 S p ↔ AccPt p (𝓟 S)) ∧
    (definition_2_3_4 S p ↔ ∀ a b, a < p → p < b → ∃ x ∈ Ioo a b ∩ S, x ≠ p) := by
  have a : definition_2_3_4 S p → ∀ a b, a < p → p < b → ∃ x ∈ Ioo a b ∩ S, x ≠ p :=
    fun h l u s t => (h l u s t).exists_notMem_finite (finite_singleton p)
  have b : (∀ a b, a < p → p < b → ∃ x ∈ Ioo a b ∩ S, x ≠ p) → AccPt p (𝓟 S) := by
    intro h
    apply accPt_iff_nhds.mpr
    intro U hu
    obtain ⟨l,u,k,e⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
    obtain ⟨x,⟨hx,hy⟩,ne⟩ := h _ _ k.1 k.2
    exact ⟨x,⟨e hx,hy⟩,ne⟩
  have c : AccPt p (𝓟 S) → definition_2_3_4 S p := by
    intro h l u s t
    apply Set.Infinite.of_accPt (x := p)
    apply accPt_iff_nhds.mpr
    intro V hv
    obtain ⟨x,⟨⟨vx,hx⟩,sx⟩,ne⟩ := accPt_iff_nhds.mp h _ (inter_mem hv (Ioo_mem_nhds s t))
    exact ⟨x,⟨vx,hx,sx⟩,ne⟩
  exact ⟨⟨b ∘ a,c⟩,⟨a,c ∘ b⟩⟩

-- 93:31-32 example ReciprocalAccumulation | Zero is the only accumulation point of the positive reciprocals.
theorem p093_l31 (p : ℝ) :
    definition_2_3_4 (range fun n : ℕ => 1/((n : ℝ)+1)) p ↔ p = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy p 0 with e|e|e
    · obtain ⟨x,hx,⟨n,rfl⟩⟩ := (h (p-1) 0 (by linarith) e).nonempty
      exact (hx.2.not_ge (by positivity)).elim
    · exact e
    · obtain ⟨n,hn,_,k⟩ := arch_2_2_7 (half_pos e)
      have t := h (p/2) (p+1) (by linarith) (by linarith)
      apply False.elim
      apply t
      apply ((finite_Iio n).image (fun i : ℕ => 1/((i : ℝ)+1))).subset
      rintro _ ⟨hx,⟨i,rfl⟩⟩
      refine ⟨i,?_,rfl⟩
      change i < n
      by_contra! hi
      have m : (n : ℝ) ≤ i := by exact_mod_cast hi
      exact hx.1.not_ge ((one_div_le_one_div_of_le (by positivity : (0 : ℝ) < n)
        (by linarith : (n : ℝ) ≤ i+1)).trans k.le)
  · rintro rfl
    apply (p093_l28 _ _).2.mpr
    intro a b ha hb
    obtain ⟨n,hn,p,h⟩ := arch_2_2_7 hb
    cases n with
    | zero => omega
    | succ n =>
      push_cast at p h
      exact ⟨_,⟨⟨ha.trans p,h⟩,mem_range_self n⟩,p.ne'⟩

-- 93:33-34 example OpenIntervalAccumulation | Both endpoints are included, with no other exterior points.
theorem p093_l33_corrected (a b p : ℝ) (h : a < b) : definition_2_3_4 (Ioo a b) p ↔ p ∈ Icc a b := by
  constructor
  · intro k
    constructor
    · by_contra! e
      obtain ⟨x,s,t⟩ := (k (p-1) a (by linarith) e).nonempty
      exact s.2.not_ge t.1.le
    · by_contra! e
      obtain ⟨x,s,t⟩ := (k b (p+1) e (by linarith)).nonempty
      exact s.1.not_ge t.2.le
  · rintro ⟨l,u⟩ x y hx hy
    rw [Ioo_inter_Ioo]
    exact Ioo_infinite (max_lt (lt_min (hx.trans hy) (hx.trans_le u))
      (lt_min (l.trans_lt hy) h))

-- 93:33-34 counterexample DegenerateLimitPoint | The singleton endpoint does not accumulate on the empty open interval.
theorem p093_l33_obstruction : (0 : ℝ) ∈ Icc 0 0 ∧ ¬ definition_2_3_4 (Ioo (0 : ℝ) 0) 0 := by
  refine ⟨by simp,fun h => ?_⟩
  exact h (-1) 1 (by norm_num) zero_lt_one (by simp)

-- 93:35-36 example RationalAccumulation | Every real has a distinct rational on its right in every neighborhood.
theorem p093_l35 (p : ℝ) : definition_2_3_4 (range (Rat.cast : ℚ → ℝ)) p := by
  apply (p093_l28 _ _).2.mpr
  intro a b ha hb
  obtain ⟨q,l,r⟩ := exists_rat_btwn hb
  exact ⟨_,⟨⟨ha.trans l,r⟩,mem_range_self q⟩,l.ne'⟩

lemma coverToLimit (h : HB K) : BW K := by
  classical
  rintro S ⟨b,hb⟩ ⟨a,ha⟩ s
  by_contra! e
  have small (x : K) : ∃ l u, l < x ∧ x < u ∧ (Ioo l u ∩ S).Finite := by
    by_contra t
    exact e x fun l u a b f => t ⟨l,u,a,b,f⟩
  choose l u k using small
  obtain ⟨t,p⟩ := h a b K l u fun x _ => mem_iUnion.mpr ⟨x,(k x).1,(k x).2.1⟩
  apply s
  apply (t.finite_toSet.biUnion (t := fun x => Ioo (l x) (u x) ∩ S)
    (fun x _ => (k x).2.2)).subset
  intro y hy
  obtain ⟨x,hx,r⟩ := mem_iUnion₂.mp (p ⟨ha hy,hb hy⟩)
  exact mem_iUnion₂.mpr ⟨x,hx,r,hy⟩

lemma compactCover [TopologicalSpace K] [OrderTopology K] [CompactIccSpace K] : HB K := by
  intro a b ι l r h
  exact isCompact_Icc.elim_finite_subcover _ (fun _ => isOpen_Ioo) h

-- 94:4-17 lemma BolzanoWeierstrass | A bounded infinite set has a limit point by the finite subcover argument.
theorem lemma_2_3_3 : BW ℝ := coverToLimit compactCover

-- 94:19-33 exercise ArbitraryNestedSystem | Arbitrary inhabited chains, including singleton intervals, intersect in the closed interval of exact bounds.
theorem exercise_2_3_1_a_corrected {ι : Type*} [Nonempty ι] (a b : ι → ℝ) (h : ∀ i, a i ≤ b i)
    (t : ∀ i j, Icc (a i) (b i) ⊆ Icc (a j) (b j) ∨ Icc (a j) (b j) ⊆ Icc (a i) (b i)) :
    sSup (range a) ≤ sInf (range b) ∧
    Icc (sSup (range a)) (sInf (range b)) = ⋂ i, Icc (a i) (b i) := by
  obtain ⟨u,v,k⟩ := exercise_2_2_16_b (range_nonempty a) (range_nonempty b)
    (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact crossBounds a b h t i j)
  refine ⟨k,?_⟩
  ext x
  rw [mem_iInter]
  exact ⟨fun h i => ⟨(le_csSup u (mem_range_self i)).trans h.1,
    h.2.trans (csInf_le v (mem_range_self i))⟩,fun h =>
      ⟨csSup_le (range_nonempty a) (forall_mem_range.mpr fun i => (h i).1),
       le_csInf (range_nonempty b) (forall_mem_range.mpr fun i => (h i).2)⟩⟩

-- 94:19-33 counterexample EmptyIntervalSystem | The empty chain intersects to the entire line and has no pair of finite real endpoints.
theorem exercise_2_3_1_a_obstruction (a b : ℝ) :
    (⋂ _ : Empty, Icc (0 : ℝ) 1) ≠ Icc a b := by
  intro h
  have t : b+1 ∈ Icc a b := by rw [← h]; simp
  linarith [t.2]

-- 94:34-38 exercise EmptyOpenIntersection | Use the suggested open reciprocal intervals.
theorem exercise_2_3_1_b :
    let U := fun n : ℕ => Ioo (0 : ℝ) (1/(n+1 : ℝ))
    Antitone U ∧ (∀ n, (U n).Nonempty) ∧ (⋂ n, U n) = ∅ := by
  intro U
  refine ⟨fun i j h => Ioo_subset_Ioo le_rfl
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)),
    fun n => nonempty_Ioo.mpr (by positivity),eq_empty_of_forall_notMem fun x hx => ?_⟩
  have e := mem_iInter.mp hx
  obtain ⟨n,hn,_,k⟩ := arch_2_2_7 (e 0).1
  cases n with
  | zero => omega
  | succ n => push_cast at k; exact k.not_ge (e n).2.le

private lemma singletonCover (S : Set ℝ) (h : S.Infinite) :
    S ⊆ ⋃ x : ℝ, Icc x x ∧ ¬ ∃ t : Finset ℝ, S ⊆ ⋃ x ∈ t, Icc x x := by
  simp only [Icc_self]
  refine ⟨fun x _ => mem_iUnion.mpr ⟨x,rfl⟩,?_⟩
  rintro ⟨t,e⟩
  exact h (t.finite_toSet.subset fun x hx => by simpa using e hx)

-- 94:40-41 exercise ClosedCoverFailure | Singleton closed intervals cover the closed unit interval but no finite selection suffices.
theorem exercise_2_3_2_a :
    Icc (0 : ℝ) 1 ⊆ ⋃ x : ℝ, Icc x x ∧
    ¬ ∃ t : Finset ℝ, Icc (0 : ℝ) 1 ⊆ ⋃ x ∈ t, Icc x x :=
  singletonCover _ (Icc_infinite zero_lt_one)

-- 94:42-43 exercise OpenCoverFailure | Open intervals with positive left endpoints approaching zero.
theorem exercise_2_3_2_b :
    let U := fun x : Ioo (0 : ℝ) 1 => Ioo (x : ℝ) 1
    Ioo (0 : ℝ) 1 ⊆ ⋃ x, U x ∧ ¬ ∃ t : Finset (Ioo (0 : ℝ) 1), Ioo (0 : ℝ) 1 ⊆ ⋃ x ∈ t, U x := by
  intro U
  constructor
  · rintro x ⟨h,k⟩
    exact mem_iUnion.mpr ⟨⟨x/2,by constructor <;> linarith⟩,show x/2 < x ∧ x < 1 from
      ⟨by linarith,k⟩⟩
  · rintro ⟨t,h⟩
    obtain ⟨x,hx,_⟩ := mem_iUnion₂.mp (h (show (1/2 : ℝ) ∈ Ioo 0 1 by norm_num))
    obtain ⟨a,ha,l⟩ := t.exists_min_image Subtype.val ⟨x,hx⟩
    obtain ⟨y,hy,k⟩ := mem_iUnion₂.mp (h a.property)
    exact k.1.not_ge (l y hy)

-- 94:44-45 exercise ClosedOverOpen | The singleton obstruction also works on the open unit interval.
theorem exercise_2_3_2_c : Ioo (0 : ℝ) 1 ⊆ ⋃ x : ℝ, Icc x x ∧
    ¬ ∃ t : Finset ℝ, Ioo (0 : ℝ) 1 ⊆ ⋃ x ∈ t, Icc x x :=
  singletonCover _ (Ioo_infinite zero_lt_one)

abbrev IndexedSequence := @definition_2_3_1
abbrev NestedSequence := @definition_2_3_2
abbrev NestedIntervals := @lemma_2_3_1
abbrev EndpointDistance := @p092_l26_obstruction
abbrev ClosedDistance := @p092_l26_corrected
abbrev CoverSubsystem := @definition_2_3_3
abbrev BorelLebesgue := @lemma_2_3_2
abbrev BisectionIndex := @p093_l13_obstruction
abbrev BisectionLength := @p093_l13_corrected
abbrev IntervalLimitPoint := @definition_2_3_4
abbrev PuncturedTest := @p093_l28
abbrev ReciprocalAccumulation := @p093_l31
abbrev OpenIntervalAccumulation := @p093_l33_corrected
abbrev DegenerateLimitPoint := @p093_l33_obstruction
abbrev RationalAccumulation := @p093_l35
abbrev BolzanoWeierstrass := @lemma_2_3_3
abbrev ArbitraryNestedSystem := @exercise_2_3_1_a_corrected
abbrev EmptyIntervalSystem := @exercise_2_3_1_a_obstruction
abbrev EmptyOpenIntersection := @exercise_2_3_1_b
abbrev ClosedCoverFailure := @exercise_2_3_2_a
abbrev OpenCoverFailure := @exercise_2_3_2_b
abbrev ClosedOverOpen := @exercise_2_3_2_c

end
end Zoerich.MathematicalAnalysis1.Chapter02

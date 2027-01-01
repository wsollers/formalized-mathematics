import Abbott.UnderstandingAnalysis.Chapter03.OpenClosed
import Abbott.UnderstandingAnalysis.Chapter07.IntegralAlgebra

/-!
Examples built from the indicator of the rationals. Every partition has rational tags
with sum `b-a` and irrational tags with sum `0`, so no limit of tagged sums exists.
-/

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Chapter03 (RationalPoints)

noncomputable section
variable {a b : ℝ} {f : ℝ → ℝ} {n : ℕ} {p : ℕ → ℝ}

abbrev RealCharacteristic (E : Set ℝ) : ℝ → ℝ := E.indicator fun _ => 1

theorem indicatorBounded (E A : Set ℝ) : GloballyBoundedOn (RealCharacteristic E) A :=
  ⟨1,fun x _ => by by_cases h : x ∈ E <;> simp [h]⟩

theorem indicatorTags (h : IntervalPartition a b n p) :
    (∃ t, TagsOn n p t ∧ (∀ i < n, t i ∈ RationalPoints) ∧
      TaggedSum (RealCharacteristic RationalPoints) n p t = b-a) ∧
    (∃ t, TagsOn n p t ∧ (∀ i < n, Irrational (t i)) ∧
      TaggedSum (RealCharacteristic RationalPoints) n p t = 0) := by
  constructor
  · obtain ⟨t,k,l⟩ := chooseTags (n := n) (p := p) (fun _ z => z ∈ RationalPoints) fun i hi =>
      let ⟨q,u,v⟩ := exists_rat_btwn (h.2.2.2 i hi)
      ⟨q,⟨u.le,v.le⟩,q,rfl⟩
    refine ⟨t,k,l,?_⟩
    rw [← partitionLength h]
    exact Finset.sum_congr rfl fun i hi => by
      rw [RealCharacteristic,indicator_of_mem (l i (Finset.mem_range.mp hi)),mul_one]
  · obtain ⟨t,k,l⟩ := chooseTags (n := n) (p := p) (fun _ z => Irrational z) fun i hi =>
      let ⟨q,w,u,v⟩ := exists_irrational_btwn (h.2.2.2 i hi)
      ⟨q,⟨u.le,v.le⟩,w⟩
    refine ⟨t,k,l,Finset.sum_eq_zero fun i hi => ?_⟩
    rw [RealCharacteristic,indicator_of_notMem (l i (Finset.mem_range.mp hi)),mul_zero]

theorem indicatorNotIntegrable (r : a < b) :
    ¬ RiemannIntegrable (RealCharacteristic RationalPoints) a b := by
  rintro ⟨I,_,h⟩
  have pos := half_pos (sub_pos.mpr r)
  obtain ⟨δ,d,H⟩ := h _ pos
  obtain ⟨n,p,k,l⟩ := finePartition r d
  obtain ⟨⟨t,ht,_,e⟩,⟨u,hu,_,e'⟩⟩ := indicatorTags k
  have A := abs_lt.mp (H n p t k l ht)
  have B := abs_lt.mp (H n p u k l hu)
  rw [e] at A; rw [e'] at B
  linarith [A.2,B.1]

theorem absoluteValueHides :
    ∃ g : ℝ → ℝ, (∀ x, |g x| = 1) ∧ RiemannIntegrable (fun x => |g x|) 0 1 ∧
      ¬ RiemannIntegrable g 0 1 := by
  let g (x : ℝ) := 2*RealCharacteristic RationalPoints x-1
  have e (x : ℝ) : |g x| = 1 := by
    by_cases h : x ∈ RationalPoints
    · norm_num [g,h]
    · norm_num [g,h]
  refine ⟨g,e,?_,fun h => indicatorNotIntegrable zero_lt_one ?_⟩
  · simpa only [e] using continuousPiece zero_lt_one continuousOn_const
  · have := combineIntegrable (φ := fun z => (z.1+1)/2) (by fun_prop) h h
    simpa [g] using this

theorem reciprocalFails :
    ∃ g : ℝ → ℝ, RiemannIntegrable g 0 1 ∧ (∀ x ∈ Icc (0:ℝ) 1, g x ≠ 0) ∧
      ¬ RiemannIntegrable (fun x => 1/g x) 0 1 := by
  classical
  let g (x : ℝ) := if x = 0 then 1 else x
  refine ⟨g,(integrableIff zero_lt_one).mpr ⟨⟨1,fun x h => ?_⟩,.of_forall fun x h => ?_⟩,
    fun x _ => ?_,fun h => ?_⟩
  · by_cases c : x = 0
    · simp [g,c]
    · simpa [g,c,abs_of_nonneg h.1] using h.2
  · refine continuousAt_id.congr ?_
    filter_upwards [lt_mem_nhds h.1] with y hy
    simp [g,hy.ne']
  · by_cases c : x = 0 <;> simp [g,c]
  · obtain ⟨M,k⟩ := integrableBounded h
    have pos : 0 < |M|+1 := by positivity
    have := k (1/(|M|+1)) ⟨by positivity,(div_le_one pos).mpr (by linarith [abs_nonneg M])⟩
    change |1/g (1/(|M|+1))| ≤ M at this
    rw [show g (1/(|M|+1)) = 1/(|M|+1) from if_neg (by positivity),one_div_one_div,
      abs_of_pos pos] at this
    linarith [le_abs_self M]

/-- The indicator and its negative cancel, but each has a large upper integral. -/
theorem upperIntegralStrict :
    ∃ f g : ℝ → ℝ, GloballyBoundedOn f (Icc 0 1) ∧ GloballyBoundedOn g (Icc 0 1) ∧
      UpperIntegral (fun z => f z+g z) 0 1 < UpperIntegral f 0 1+UpperIntegral g 0 1 := by
  let f := RealCharacteristic RationalPoints
  have B : GloballyBoundedOn f (Icc 0 1) := indicatorBounded ..
  have C : GloballyBoundedOn (fun z => -f z) (Icc 0 1) :=
    B.imp fun _ h x i => (abs_neg (f x)).trans_le (h x i)
  refine ⟨f,fun z => -f z,B,C,?_⟩
  have one : 1 ≤ UpperIntegral f 0 1 := (integralBounds zero_lt_one B).2.2 <| by
    rintro _ ⟨n,p,k,rfl⟩
    obtain ⟨t,l,_,e⟩ := (indicatorTags k).1
    rw [sub_zero] at e
    exact e.symm.le.trans (taggedBetween B k l).2
  have zero : 0 ≤ UpperIntegral (fun z => -f z) 0 1 := (integralBounds zero_lt_one C).2.2 <| by
    rintro _ ⟨n,p,k,rfl⟩
    obtain ⟨t,l,_,e⟩ := (indicatorTags k).2
    refine le_trans ?_ (taggedBetween C k l).2
    simp only [TaggedSum,mul_neg,Finset.sum_neg_distrib]
    exact (neg_eq_zero.mpr e).ge
  have H := darbouxValues (continuousPiece (f := fun _ => 0) zero_lt_one continuousOn_const)
  simp only [add_neg_cancel]
  rw [H.1,H.2,intervalIntegral.integral_zero]
  linarith

end

end Abbott.UnderstandingAnalysis.Chapter07

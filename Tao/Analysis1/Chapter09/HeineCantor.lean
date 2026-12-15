import Tao.Analysis1.Chapter09.UniformExamples
import Mathlib.Order.Filter.Cofinite

noncomputable section
namespace Tao.Analysis1.Chapter09
open Set Filter Chapter06
open scoped Topology

variable {a b e L : ℝ} {f : ℝ → ℝ} {u v : Stream}

-- 264:37-47 A failed pair test fixes a positive budget that fails arbitrarily far out.
theorem p264_l37 (h : ¬CommonRadius (Icc a b) f) :
    ∃ u v : Stream, (∀ i, u i ∈ Icc a b) ∧ (∀ i, v i ∈ Icc a b) ∧ paired u v ∧
      ∃ e : ℝ, 0 < e ∧ ∃ᶠ i in atTop, e < |f (u i)-f (v i)| := by
  obtain ⟨x,y,m,n,k,t⟩ := exercise_9_9_2_hint h
  unfold paired at t
  push Not at t
  obtain ⟨d,p,r⟩ := t
  exact ⟨x,y,m,n,k,d,p,frequently_atTop.mpr r⟩
abbrev UniformFailureWitness := @p264_l37

-- 265:4-15 The bad set is infinite, and one can select its elements in increasing order (9.3).
theorem p265_l04 (h : ∃ᶠ i in atTop, e < |f (u i)-f (v i)|) :
    {i | e < |f (u i)-f (v i)|}.Infinite ∧
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ i, e < |f (u (j i))-f (v (j i))| :=
  ⟨Nat.frequently_atTop_iff_infinite.mp h,extraction_of_frequently_atTop h⟩
abbrev InfiniteBadIndices := @p265_l04

-- 265:16-24 On the first selected stream compactness gives a further selection and (9.4).
theorem p265_l16 (h : ContinuousOn f (Icc a b)) (m : ∀ i, u i ∈ Icc a b) (j : ℕ → ℕ) :
    ∃ x ∈ Icc a b, ∃ k : ℕ → ℕ, StrictMono k ∧ Approaches (u ∘ j ∘ k) x ∧
      Approaches (f ∘ u ∘ j ∘ k) (f x) := by
  obtain ⟨x,n,k,s,t⟩ := (LineHeineBorel _).mp ⟨isClosed_Icc,(PositiveIntervalBound a b).2⟩
    (u ∘ j) (fun i => m (j i))
  exact ⟨x,n,k,s,t,(proposition_9_4_7_b n).mp (h _ n) _ (fun i => m (j (k i))) t⟩
abbrev FirstImageSelection := @p265_l16

-- 265:25-43 The composed selector is strict and both streams converge to the same input.
theorem p265_l25 (h : ContinuousOn f (Icc a b)) (m : ∀ i, v i ∈ Icc a b)
    (n : L ∈ Icc a b) (r : paired u v) {j k : ℕ → ℕ} (s : StrictMono j) (w : StrictMono k)
    (t : Approaches (u ∘ j ∘ k) L) :
    StrictMono (j ∘ k) ∧ Approaches (v ∘ j ∘ k) L ∧ Approaches (f ∘ v ∘ j ∘ k) (f L) := by
  have d : Approaches (fun i => (u ∘ j ∘ k) i - (v ∘ j ∘ k) i) 0 :=
    Tendsto.comp ((PairDifference _ _).mp r) (s.comp w).tendsto_atTop
  have p : Approaches (v ∘ j ∘ k) L := by
    simpa [Approaches,definition_6_1_5,Function.comp_def] using Tendsto.sub t d
  exact ⟨s.comp w,p,(proposition_9_4_7_b n).mp (h _ n) _ (fun i => m (j (k i))) p⟩
abbrev PartnerImageSelection := @p265_l25

-- 265:44-48 The difference of the image streams is eventually smaller than any fixed positive gap.
theorem p265_l44 (p : 0 < e) (r : Approaches u L) (s : Approaches v L) :
    ¬∀ i, e < |u i-v i| := by
  have k : paired u v := (PairDifference _ _).mpr (by simpa using Tendsto.sub r s)
  obtain ⟨N,t⟩ := k e p
  exact fun h => (h N).not_ge (t N le_rfl)
abbrev NoPersistentImageGap := @p265_l44

-- 264:34-265:48 Continuous maps on a closed segment have a common radius.
theorem theorem_9_9_16 (_p : a < b) (h : ContinuousOn f (Icc a b)) :
    CommonRadius (Icc a b) f := by
  by_contra t
  obtain ⟨x,y,m,n,r,d,p,k⟩ := p264_l37 t
  obtain ⟨_,j,s,l⟩ := p265_l04 k
  obtain ⟨z,bz,w,sw,u',f'⟩ := p265_l16 h m j
  have g' := (p265_l25 h n bz r s sw u').2.2
  exact p265_l44 p f' g' (fun i => l (w i))
abbrev HeineCantor := @theorem_9_9_16

-- 266:4-6 Two of the results do yield the third: apply bounded-image preservation to the segment.
theorem remark_9_9_17_counterexample
    (B : ∀ (X E : Set ℝ) (g : ℝ → ℝ), CommonRadius X g → E ⊆ X → Confined E → Confined (g '' E))
    (U : ∀ (x y : ℝ) (g : ℝ → ℝ), x < y → ContinuousOn g (Icc x y) → CommonRadius (Icc x y) g)
    (p : a < b) (h : ContinuousOn f (Icc a b)) : BoundedValues (Icc a b) f :=
  (ImageConfinement _ _).mpr (B _ _ f (U a b f p h) Subset.rfl (PositiveIntervalBound a b).2)
abbrev SegmentBoundImplication := @remark_9_9_17_counterexample

-- 266:4-6 The consistent conclusions include this alternative proof of boundedness.
theorem remark_9_9_17_corrected (p : a < b) (h : ContinuousOn f (Icc a b)) :
    CommonRadius (Icc a b) f ∧ BoundedValues (Icc a b) f :=
  ⟨theorem_9_9_16 p h,remark_9_9_17_counterexample
    (fun _ _ _ => exercise_9_9_5) (fun _ _ _ => theorem_9_9_16) p h⟩
abbrev SegmentUniformAndBounded := @remark_9_9_17_corrected

end Tao.Analysis1.Chapter09

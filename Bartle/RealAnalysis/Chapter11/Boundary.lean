import Bartle.RealAnalysis.Chapter11.Neighborhoods
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Order.Monotone

namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Topology Chapter04

variable {A B : Set ℝ} {x : ℝ}

theorem exercise_11_1_2 (a b : ℝ) :
    IsOpen (Ioi a) ∧ IsOpen (Iio a) ∧ IsClosed (Ici b) ∧ IsClosed (Iic b) :=
  ⟨isOpen_Ioi,isOpen_Iio,isClosed_Ici,isClosed_Iic⟩

theorem hint_11_1_3 {G : ℕ → Set ℝ} (h : ∀ n, IsOpen (G n)) (k : ℕ) :
    (⋃ i ∈ Finset.range (k+1), G i) = (⋃ i ∈ Finset.range k, G i) ∪ G k ∧
    IsOpen (⋃ i ∈ Finset.range (k+1), G i) := by
  rw [Finset.range_add_one]
  simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
  exact ⟨union_comm _ _,(h k).union (isOpen_iUnion fun i => isOpen_iUnion fun _ => h i)⟩

abbrev naturals := ((↑) : ℕ → ℝ) '' Ici 1

theorem hint_11_1_5 : naturalsᶜ = Iio 1 ∪ ⋃ n : ℕ, ⋃ _ : 1 ≤ n, Ioo (n : ℝ) (n+1) := by
  ext x
  constructor
  · intro hx
    by_cases l : x < 1
    · exact Or.inl l
    have h : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using le_of_not_gt l)
    exact Or.inr (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨h,
      (Nat.floor_le (by linarith)).lt_of_ne fun e => hx ⟨_,h,e⟩,Nat.lt_floor_add_one x⟩⟩)
  · rintro h ⟨m,hm,rfl⟩
    rcases h with h|h
    · exact (not_lt_of_ge (show (1:ℝ) ≤ m by exact_mod_cast (show 1 ≤ m from hm))) h
    · obtain ⟨n,h⟩ := mem_iUnion.mp h
      obtain ⟨_,l,r⟩ := mem_iUnion.mp h
      have : n < m := by exact_mod_cast l
      have : m < n+1 := by exact_mod_cast r
      omega

theorem exercise_11_1_5 : IsClosed naturals := by
  rw [definition_11_1_2_ii,hint_11_1_5]
  exact isOpen_Iio.union (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo)

theorem exercise_11_1_6 : ¬ IsClosed (reciprocal '' Ici 1) ∧
    IsClosed (reciprocal '' Ici 1 ∪ {0}) := by
  have E := example_4_1_3_d.1
  constructor
  · intro h
    obtain ⟨n,hn,e⟩ := theorem_11_1_8.mp h 0 ((E 0).mpr rfl)
    exact (reciprocalPath.2 n hn).2 e
  · apply theorem_11_1_8.mpr
    intro x hx
    by_cases h : x = 0
    · exact Or.inr h
    have H : Accum (reciprocal '' Ici 1) x := by
      apply definition_4_1_1.mpr
      intro r hr
      obtain ⟨y,hy,e,p⟩ := definition_4_1_1.mp hx _ (lt_min hr (abs_pos.mpr h))
      refine ⟨y,hy.resolve_right ?_,e,(lt_min_iff.mp p).1⟩
      rintro (rfl : y = 0)
      simpa using (lt_min_iff.mp p).2
    exact (h ((E x).mp H)).elim

abbrev rationals := range ((↑) : ℚ → ℝ)

theorem hint_11_1_7 (x : ℝ) : ∀ V ∈ 𝓝 x, ∃ y ∈ V, y ∉ rationals := by
  intro V hv
  obtain ⟨y,hy,hi⟩ := mem_closure_iff_nhds.mp (dense_irrational x) V hv
  exact ⟨y,hy,hi⟩

theorem exercise_11_1_17 : interior rationals = ∅ ∧ closure rationals = univ := by
  refine ⟨eq_empty_of_forall_notMem fun x hx => ?_, Rat.denseRange_cast.closure_range⟩
  obtain ⟨_,h,n⟩ := hint_11_1_7 x _ (mem_interior_iff_mem_nhds.mp hx)
  exact n h

theorem exercise_11_1_7 : ¬ IsOpen rationals ∧ ¬ IsClosed rationals := by
  obtain ⟨l,r⟩ := exercise_11_1_17
  constructor
  · intro h
    rw [h.interior_eq] at l
    exact (range_nonempty _).ne_empty l
  · intro h
    obtain ⟨y,_,hy⟩ := hint_11_1_7 0 univ Filter.univ_mem
    rw [h.closure_eq] at r
    exact hy (r.symm ▸ mem_univ y)

theorem exercise_11_1_8 (o : IsOpen A) (c : IsClosed B) :
    IsOpen (A \ B) ∧ IsClosed (B \ A) := ⟨o.sdiff c,c.sdiff o⟩

theorem exercise_11_1_9_point : x ∈ interior A ↔ ∃ V ∈ 𝓝 x, V ⊆ A :=
  mem_interior_iff_mem_nhds.trans ⟨fun h => ⟨A,h,Subset.rfl⟩,by
    rintro ⟨_,h,s⟩; exact Filter.mem_of_superset h s⟩

theorem exercise_11_1_9 : IsOpen A ↔ ∀ x ∈ A, x ∈ interior A := by
  simp only [exercise_11_1_9_point,← definition_11_1_2_i]

theorem exercise_11_1_10_point : x ∈ frontier A ↔
    ∀ V ∈ 𝓝 x, (V ∩ A).Nonempty ∧ (V ∩ Aᶜ).Nonempty := by
  simp only [frontier_eq_closure_inter_closure,mem_inter_iff,mem_closure_iff_nhds,forall_and]

theorem exercise_11_1_10 (A : Set ℝ) : frontier Aᶜ = frontier A := frontier_compl _

theorem exercise_11_1_11 : IsOpen A ↔ Disjoint (frontier A) A :=
  disjoint_frontier_iff_isOpen.symm

theorem hint_11_1_12 : frontier A ⊆ A ↔ Disjoint (frontier Aᶜ) Aᶜ := by
  rw [exercise_11_1_10,disjoint_compl_right_iff_subset]

theorem exercise_11_1_12 : IsClosed A ↔ frontier A ⊆ A := by
  rw [definition_11_1_2_ii,exercise_11_1_11,hint_11_1_12]

theorem exercise_11_1_13 (A : Set ℝ) :
    interior A = ⋃₀ {V | IsOpen V ∧ V ⊆ A} ∧ IsOpen (interior A) ∧ interior A ⊆ A ∧
    (∀ V ⊆ A, IsOpen V → V ⊆ interior A) ∧
    (∀ z, z ∈ interior A ↔ ∃ V ∈ 𝓝 z, V ⊆ A) ∧
    ∀ z, z ∈ interior A ↔ ∃ V, IsOpen V ∧ V ⊆ A ∧ z ∈ V :=
  ⟨rfl,isOpen_interior,interior_subset,fun _ => interior_maximal,fun _ => exercise_11_1_9_point,
    fun _ => ⟨fun h => ⟨_,isOpen_interior,interior_subset,h⟩,
      fun ⟨_,o,s,h⟩ => interior_maximal s o h⟩⟩

theorem exercise_11_1_14 (A B : Set ℝ) :
    interior A ⊆ A ∧ interior (interior A) = interior A ∧
    interior (A ∩ B) = interior A ∩ interior B ∧
    interior A ∪ interior B ⊆ interior (A ∪ B) :=
  ⟨interior_subset,interior_interior,interior_inter,
    union_subset (interior_mono subset_union_left) (interior_mono subset_union_right)⟩

theorem exercise_11_1_14_strict :
    interior rationals ∪ interior rationalsᶜ ⊂ interior (rationals ∪ rationalsᶜ) := by
  rw [interior_compl,exercise_11_1_17.1,exercise_11_1_17.2,union_compl_self]
  simp

theorem exercise_11_1_15 (A : Set ℝ) :
    closure A = ⋂₀ {F | IsClosed F ∧ A ⊆ F} ∧ IsClosed (closure A) ∧ A ⊆ closure A ∧
    (∀ F, A ⊆ F → IsClosed F → closure A ⊆ F) ∧
    ∀ w, w ∈ closure A ↔ w ∈ interior A ∨ w ∈ frontier A :=
  ⟨rfl,isClosed_closure,subset_closure,fun _ => closure_minimal,
    fun _ => by rw [closure_eq_interior_union_frontier] <;> rfl⟩

theorem hint_11_1_15 :
    (x ∉ closure A ↔ ∃ ε > 0, Ioo (x-ε) (x+ε) ⊆ (closure A)ᶜ) ∧
    (x ∉ closure A ↔ x ∉ interior A ∧ x ∉ frontier A) := by
  rw [← definition_11_1_1]
  exact ⟨⟨fun h => isClosed_closure.isOpen_compl.mem_nhds h,fun h => mem_of_mem_nhds h⟩,
    (not_congr ((exercise_11_1_15 A).2.2.2.2 x)).trans not_or⟩

theorem exercise_11_1_16 (A B : Set ℝ) :
    A ⊆ closure A ∧ closure (closure A) = closure A ∧
    closure (A ∪ B) = closure A ∪ closure B ∧ closure (A ∩ B) ⊆ closure A ∩ closure B :=
  ⟨subset_closure,closure_closure,closure_union,closure_inter_subset⟩

theorem exercise_11_1_16_strict :
    closure (rationals ∩ rationalsᶜ) ⊂ closure rationals ∩ closure rationalsᶜ := by
  rw [closure_compl,exercise_11_1_17.1,exercise_11_1_17.2,inter_compl_self]
  simp

theorem exercise_11_1_18 (c : IsClosed A) (h : A.Nonempty) (b : BddAbove A) :
    sSup A ∈ A := by simpa only [c.closure_eq] using csSup_mem_closure h b

abbrev OpenAndClosedRays := @exercise_11_1_2
abbrev UnionInductionStep := @hint_11_1_3
abbrev NaturalGaps := @hint_11_1_5
abbrev PositiveNaturalsClosed := @exercise_11_1_5
abbrev CompletingReciprocals := @exercise_11_1_6
abbrev IrrationalInNeighborhood := @hint_11_1_7
abbrev DenseWithEmptyInterior := @exercise_11_1_17
abbrev RationalsNeither := @exercise_11_1_7
abbrev ComplementaryDifferences := @exercise_11_1_8
abbrev InteriorPointTest := @exercise_11_1_9_point
abbrev AllPointsInterior := @exercise_11_1_9
abbrev BoundaryPointTest := @exercise_11_1_10_point
abbrev ComplementBoundary := @exercise_11_1_10
abbrev AvoidBoundary := @exercise_11_1_11
abbrev BoundaryComplementDuality := @hint_11_1_12
abbrev ContainBoundary := @exercise_11_1_12
abbrev LargestOpenPart := @exercise_11_1_13
abbrev InteriorCalculus := @exercise_11_1_14
abbrev StrictInteriorUnion := @exercise_11_1_14_strict
abbrev LeastClosedHull := @exercise_11_1_15
abbrev ExteriorNeighborhood := @hint_11_1_15
abbrev ClosureCalculus := @exercise_11_1_16
abbrev StrictClosureIntersection := @exercise_11_1_16_strict
abbrev ClosedSupremum := @exercise_11_1_18

end
end Bartle.RealAnalysis.Chapter11

import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Elementary
import Mathlib.MeasureTheory.Measure.Regular

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {A B : Set (R n)}

local notation "I" => definition_11_4
local notation "E" => definition_11_4_elementary
local notation "Box" => helper_box

open scoped ENNReal
variable [NeZero n]

def definition_11_5 (n : ℕ) (μ : Set (R n) → ℝ≥0∞) :=
  (∀ ⦃A B⦄, A ∈ E n → B ∈ E n → Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
  ∀ A ∈ E n, ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ F ∈ E n, ∃ G ∈ E n,
    IsClosed F ∧ IsOpen G ∧ F ⊆ A ∧ A ⊆ G ∧ μ G ≤ μ A + ε ∧ μ A ≤ μ F + ε
noncomputable abbrev RegularElementaryContent := @definition_11_5

theorem helper_box_hull (a : A ∈ I n) {K : Set (R n)} (h : IsCompact K) (m : K ⊆ A) :
    ∃ F ∈ E n, IsClosed F ∧ K ⊆ F ∧ F ⊆ A := by
  rcases K.eq_empty_or_nonempty with rfl|p
  · exact ⟨∅,(helper_box_semiring n).isSetRing_supClosure.empty_mem,isClosed_empty,
      Subset.rfl,empty_subset _⟩
  obtain ⟨s,l,rfl⟩ := a
  let U := fun i : Fin n => (fun x : R n => x i) '' K
  have c (i) : IsCompact (U i) := h.image (continuous_apply i)
  have t (i) : (U i).Nonempty := p.image _
  choose f u using fun i => (c i).exists_isLeast (t i)
  choose g v using fun i => (c i).exists_isGreatest (t i)
  refine ⟨Icc f g,subset_supClosure (s := I n) ?_,isClosed_Icc,?_,?_⟩
  · refine ⟨fun i => Icc (f i) (g i),fun i => ⟨bddBelow_Icc,bddAbove_Icc,ordConnected_Icc⟩,?_⟩
    ext; simp [helper_box_mem,Pi.le_def,forall_and]
  · exact fun x hx => ⟨fun i => (u i).2 (mem_image_of_mem _ hx),
      fun i => (v i).2 (mem_image_of_mem _ hx)⟩
  have b (i) : U i ⊆ s i := image_subset_iff.mpr fun _ hx => helper_box_mem.mp (m hx) _
  intro x hx
  exact helper_box_mem.mpr fun i =>
    (l i).2.2.out (b i (u i).1) (b i (v i).1) ⟨hx.1 i,hx.2 i⟩
noncomputable abbrev CompactCoordinateHull := @helper_box_hull

theorem helper_elementary_inner (μ : Measure (R n)) [IsLocallyFiniteMeasure μ]
    (a : A ∈ E n) (ε : ℝ≥0∞) (p : ε ≠ 0) :
    ∃ F ∈ E n, IsClosed F ∧ F ⊆ A ∧ μ (A \ F) ≤ ε := by
  let D := {S : Set (R n) | ∀ e : ℝ≥0∞, e ≠ 0 →
    ∃ F ∈ E n, IsClosed F ∧ F ⊆ S ∧ μ (S \ F) ≤ e}
  have b : I n ⊆ D := by
    intro S h e he
    have u := subset_supClosure h
    obtain ⟨K,m,k,q⟩ := (helper_elementary_measurable u).exists_isCompact_sdiff_lt
      (helper_elementary_finite μ u) he
    obtain ⟨F,w,l,y,z⟩ := helper_box_hull h k m
    exact ⟨F,w,l,z,(measure_mono (sdiff_subset_sdiff_right y)).trans q.le⟩
  have d : SupClosed D := by
    intro S hs T ht e he
    have j := (ENNReal.half_pos he).ne'
    obtain ⟨F,w,l,y,z⟩ := hs (e/2) j
    obtain ⟨G,v,k,m,q⟩ := ht (e/2) j
    refine ⟨F ∪ G,((definition_11_4_ring n).1 w v).1,l.union k,union_subset_union y m,?_⟩
    have t : (S ∪ T) \ (F ∪ G) ⊆ S \ F ∪ T \ G := by grind
    exact (measure_mono t).trans ((measure_union_le _ _).trans
      ((add_le_add z q).trans (ENNReal.add_halves e).le))
  exact (show A ∈ D from supClosure_min b d a) ε p
noncomputable abbrev ElementaryInnerApproximation := @helper_elementary_inner

theorem helper_elementary_envelope (a : A ∈ E n) : ∃ S ∈ E n, IsOpen S ∧ A ⊆ S := by
  obtain ⟨l,u,m⟩ := helper_elementary_bounds a
  let s := fun i => Ioo (l i-1) (u i+1)
  refine ⟨Box s,subset_supClosure (s := I n) ⟨s,fun _ =>
    ⟨bddBelow_Ioo,bddAbove_Ioo,ordConnected_Ioo⟩,rfl⟩,?_,?_⟩
  · exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  exact fun x hx => helper_box_mem.mpr fun i =>
    ⟨by linarith [(m hx).1 i],by linarith [(m hx).2 i]⟩
noncomputable abbrev OpenElementaryEnvelope := @helper_elementary_envelope

theorem helper_measure_regular (μ : Measure (R n)) [IsLocallyFiniteMeasure μ] :
    definition_11_5 n μ := by
  refine ⟨fun _ _ a _ d => measure_union' d (helper_elementary_measurable a),?_⟩
  intro S s ε p
  obtain ⟨T,t,o,l⟩ := helper_elementary_envelope s
  have r := (definition_11_4_ring n).1
  obtain ⟨F,w,c,b,q⟩ := helper_elementary_inner μ s ε p
  obtain ⟨K,k,i,j,e⟩ := helper_elementary_inner μ (r t s).2 ε p
  refine ⟨F,w,T \ K,(r t k).2,c,o.sdiff i,b,fun x hx => ⟨l hx,fun h => (j h).2 hx⟩,?_,?_⟩
  · have d : T \ K ⊆ S ∪ ((T \ S) \ K) := by grind
    exact (measure_mono d).trans ((measure_union_le _ _).trans (add_le_add le_rfl e))
  have d : S ⊆ F ∪ (S \ F) := by grind
  exact (measure_mono d).trans ((measure_union_le _ _).trans (add_le_add le_rfl q))
noncomputable abbrev RegularRestrictionToElementarySets := @helper_measure_regular

theorem example_11_6 (n : ℕ) [NeZero n] : definition_11_5 n volume :=
  helper_measure_regular volume
noncomputable abbrev RegularVolume := @example_11_6

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11

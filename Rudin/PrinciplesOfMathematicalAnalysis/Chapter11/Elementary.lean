import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.BoxRing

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

theorem helper_elementary_bounds (a : A ∈ E n) : ∃ l u : R n, A ⊆ Icc l u := by
  let D := {S : Set (R n) | ∃ l u, S ⊆ Icc l u}
  have h : I n ⊆ D := by
    rintro _ ⟨s,k,rfl⟩
    refine ⟨fun i => sInf (s i),fun i => sSup (s i),fun x hx =>
      ⟨fun i => csInf_le (k i).1 (helper_box_mem.mp hx i),
       fun i => le_csSup (k i).2.1 (helper_box_mem.mp hx i)⟩⟩
  have c : SupClosed D := by
    rintro _ ⟨l,u,p⟩ _ ⟨m,v,q⟩
    exact ⟨l ⊓ m,u ⊔ v,union_subset (p.trans (Icc_subset_Icc inf_le_left le_sup_left))
      (q.trans (Icc_subset_Icc inf_le_right le_sup_right))⟩
  exact supClosure_min h c a
noncomputable abbrev BoundedElementarySet := @helper_elementary_bounds

theorem helper_elementary_measurable (a : A ∈ E n) : MeasurableSet A := by
  let D := {S : Set (R n) | MeasurableSet S}
  have h : I n ⊆ D := by
    rintro _ ⟨s,k,rfl⟩
    apply MeasurableSet.pi (to_countable _)
    intro i _
    obtain ⟨l,u,_,m⟩ := definition_11_4_endpoints.mp (k i)
    simp only [mem_insert_iff,mem_singleton_iff] at m
    rcases m with m|m|m|m <;> rw [m] <;> measurability
  have c : SupClosed D := by
    intro S p T q; exact (show MeasurableSet S from p).union q
  exact supClosure_min h c a
noncomputable abbrev BorelElementarySet := @helper_elementary_measurable

theorem helper_elementary_finite (μ : Measure (R n)) [IsLocallyFiniteMeasure μ]
    (a : A ∈ E n) : μ A ≠ ∞ := by
  obtain ⟨l,u,p⟩ := helper_elementary_bounds a
  exact ((measure_mono p).trans_lt isCompact_Icc.measure_lt_top).ne
noncomputable abbrev ElementaryFiniteMeasure := @helper_elementary_finite

theorem definition_11_4_ring (n : ℕ) [NeZero n] :
    definition_11_1 (E n) ∧ ¬definition_11_1_sigma (E n) := by
  have h := (helper_box_semiring n).isSetRing_supClosure
  refine ⟨fun _ _ a b => ⟨h.union_mem a b,h.sdiff_mem a b⟩,fun q => ?_⟩
  let s := fun j : ℕ => Box (fun _ : Fin n => Icc (0:ℝ) j)
  have m (j) : s j ∈ E n := subset_supClosure (s := I n)
    ⟨_,fun _ => ⟨bddBelow_Icc,bddAbove_Icc,ordConnected_Icc⟩,rfl⟩
  obtain ⟨l,u,w⟩ := helper_elementary_bounds (q.2 s m)
  obtain ⟨j,hj⟩ := exists_nat_gt (u 0)
  have v : (fun _ : Fin n => (j:ℝ)) ∈ s j :=
    helper_box_mem.mpr fun _ => ⟨Nat.cast_nonneg _,le_rfl⟩
  exact hj.not_ge ((w (mem_iUnion.mpr ⟨j,v⟩)).2 0)
noncomputable abbrev ElementaryRing := @definition_11_4_ring

theorem definition_11_4_volume (s : Fin n → Set ℝ) (l u : R n) (p : l ≤ u)
    (h : ∀ i, s i ∈ ({Icc (l i) (u i),Ico (l i) (u i),Ioc (l i) (u i),Ioo (l i) (u i)}
      : Set (Set ℝ))) : volume (Box s) = ENNReal.ofReal (∏ i, (u i-l i)) := by
  rw [helper_box,volume_pi_pi,ENNReal.ofReal_prod_of_nonneg (fun i _ => sub_nonneg.mpr (p i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have m := h i
  simp only [mem_insert_iff,mem_singleton_iff] at m
  rcases m with m|m|m|m <;> rw [m] <;> simp
noncomputable abbrev IntervalVolume := @definition_11_4_volume

def definition_11_4_content (P : Finset (Set (R n))) := ∑ S ∈ P, volume S
noncomputable abbrev ElementaryVolume := @definition_11_4_content

theorem helper_disjoint_content (P : Finset (Set (R n))) (m : ↑P ⊆ I n)
    (h : PairwiseDisjoint (P : Set (Set (R n))) id) :
    definition_11_4_content P = volume (⋃₀ (P : Set (Set (R n)))) := by
  rw [sUnion_eq_biUnion]
  exact (measure_biUnion_finset h (fun S hs => helper_elementary_measurable
    (subset_supClosure (m hs)))).symm
noncomputable abbrev DisjointBoxVolume := @helper_disjoint_content

theorem definition_11_4_unique (P Q : Finset (Set (R n))) (m : ↑P ⊆ I n) (l : ↑Q ⊆ I n)
    (h : PairwiseDisjoint (P : Set (Set (R n))) id)
    (j : PairwiseDisjoint (Q : Set (Set (R n))) id) (e : ⋃₀ (P : Set (Set (R n))) = ⋃₀ (Q : Set (Set (R n)))) :
    definition_11_4_content P = definition_11_4_content Q := by
  rw [helper_disjoint_content P m h,helper_disjoint_content Q l j,e]
noncomputable abbrev DecompositionIndependence := @definition_11_4_unique

theorem definition_11_4_additive (a : A ∈ E n) (_b : B ∈ E n) (d : Disjoint A B) :
    volume (A ∪ B) = volume A + volume B :=
  measure_union' d (helper_elementary_measurable a)
noncomputable abbrev ElementaryAdditivity := @definition_11_4_additive

theorem definition_11_4_dimensions (a b c : ℝ) :
    (∏ i : Fin 1, ![a] i) = a ∧ (∏ i : Fin 2, ![a,b] i) = a*b ∧
    (∏ i : Fin 3, ![a,b,c] i) = a*b*c := by simp [Fin.prod_univ_succ,mul_assoc]
noncomputable abbrev LowDimensionalVolumes := @definition_11_4_dimensions

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11

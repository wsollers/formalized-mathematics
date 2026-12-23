import Tao.Analysis2.Chapter01.FiniteSubcovers

/-! §1.5. Nested compact sets and finite intersections (PDF 35–37). -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Filter Set Topology
open scoped Classical

variable {X ι : Type*} {d : X → X → ℝ} {Y : Set X}

lemma compactIntersection (hd : MetricLaws d) (hY : CompactSubset d Y)
    (K : ι → Set X) (hc : ∀ i, ClosedIn d (K i))
    (hf : ∀ F : Finset ι, ∃ x ∈ Y, ∀ i ∈ F, x ∈ K i) :
    ∃ x ∈ Y, ∀ i, x ∈ K i := by
  by_contra! h
  have ho : ∀ i, OpenIn d (K i)ᶜ := by
    intro i
    rw [proposition_1_2_15_e hd, compl_compl]
    exact hc i
  have hcover : Y ⊆ ⋃ i, (K i)ᶜ := fun x hx => mem_iUnion.mpr (h x hx)
  obtain ⟨F, hF⟩ := theorem_1_5_8 hd hY _ ho hcover
  obtain ⟨x, hx, hK⟩ := hf F
  obtain ⟨i, hi, hnot⟩ := mem_iUnion₂.mp (hF hx)
  exact hnot (hK i hi)

theorem corollary_1_5_9 (hd : MetricLaws d) (K : ℕ → Set X) (hc : ∀ n, CompactSubset d (K n))
    (hn : ∀ n, (K n).Nonempty) (ha : Antitone K) : (⋂ n, K n).Nonempty := by
  have hclosed := fun n => (corollary_1_5_6 hd _ (hc n)).1
  have hf : ∀ F : Finset ℕ, ∃ x ∈ K 0, ∀ i ∈ F, x ∈ K i := by
    intro F
    obtain ⟨x, hx⟩ := hn (F.sup id)
    exact ⟨x, ha (Nat.zero_le _) hx, fun i hi => ha (Finset.le_sup (f := id) hi) hx⟩
  obtain ⟨x, _, hx⟩ := compactIntersection hd (hc 0) K hclosed hf
  exact ⟨x, mem_iInter.mpr hx⟩

abbrev NestedCompactIntersection := @corollary_1_5_9
abbrev exercise_1_5_6 := @corollary_1_5_9
abbrev VerifyNestedCompactIntersection := @exercise_1_5_6

theorem exercise_1_5_15 (hd : MetricLaws d) (hc : CompactIn d) (K : ι → Set X)
    (hclosed : ∀ i, ClosedIn d (K i)) (hf : ∀ F : Finset ι, (⋂ i ∈ F, K i).Nonempty) :
    (⋂ i, K i).Nonempty := by
  have hu : CompactSubset d univ := by
    apply (compactSubsetCriterion _ _).mpr
    intro u _
    obtain ⟨v, x, ⟨φ, hφ, hv⟩, hx⟩ := hc u
    have he : v = u ∘ φ := funext hv
    exact ⟨x, mem_univ _, φ, hφ, he ▸ hx⟩
  have hf' (F : Finset ι) : ∃ x ∈ (univ : Set X), ∀ i ∈ F, x ∈ K i := by
    obtain ⟨x, hx⟩ := hf F
    exact ⟨x, mem_univ _, mem_iInter₂.mp hx⟩
  obtain ⟨x, _, hx⟩ := compactIntersection hd hu K hclosed hf'
  exact ⟨x, mem_iInter.mpr hx⟩

abbrev FiniteIntersectionProperty := @exercise_1_5_15

theorem exercise_1_5_15_counterexample :
    ∃ K : ℤ → Set ℤ, ¬ CompactIn (discreteDistance (X := ℤ)) ∧
      (∀ i, ClosedIn discreteDistance (K i)) ∧ (∀ F : Finset ℤ, (⋂ i ∈ F, K i).Nonempty) ∧
      ⋂ i, K i = ∅ := by
  refine ⟨fun i => {i}ᶜ, p034_l05.2.2.2.1, fun _ => ((remark_1_2_14 (example_1_1_11 ℤ)).2.2.2 _).2,
    fun F => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset F
    exact ⟨x, mem_iInter₂.mpr fun i hi hxi => hx ((show x = i from hxi).symm ▸ hi)⟩
  · exact eq_empty_of_forall_notMem fun x h => (mem_iInter.mp h x) rfl

abbrev InfiniteDiscreteIntersectionFailure := exercise_1_5_15_counterexample

theorem theorem_1_5_10_a (hd : MetricLaws d) (hY : CompactSubset d Y)
    (Z : Set X) (hZ : Z ⊆ Y) : CompactSubset d Z ↔ ClosedIn d Z := by
  refine ⟨fun h => (corollary_1_5_6 hd _ h).1, fun h => ?_⟩
  apply (compactSubsetCriterion _ _).mpr
  intro u hu
  obtain ⟨x, _, φ, hφ, hx⟩ := (compactSubsetCriterion _ _).mp hY u (fun n => hZ (hu n))
  exact ⟨x, (proposition_1_2_15_b hd _).2.mp h 0 _ x (fun n _ => hu (φ n)) hx, φ, hφ, hx⟩

abbrev CompactWithinCompact := @theorem_1_5_10_a

theorem theorem_1_5_10_b [Finite ι] (Y : ι → Set X) (h : ∀ i, CompactSubset d (Y i)) :
    CompactSubset d (⋃ i, Y i) := by
  apply (compactSubsetCriterion _ _).mpr
  intro u hu
  have he : ∃ᶠ n in atTop, ∃ i, u n ∈ Y i :=
    (Eventually.of_forall fun n => mem_iUnion.mp (hu n)).frequently
  obtain ⟨i, hi⟩ := frequently_exists.mp he
  obtain ⟨φ, hφ, hmem⟩ := extraction_of_frequently_atTop hi
  obtain ⟨x, hx, ψ, hψ, hlim⟩ := (compactSubsetCriterion _ _).mp (h i) (u ∘ φ) hmem
  exact ⟨x, mem_iUnion.mpr ⟨i, hx⟩, φ ∘ ψ, hφ.comp hψ, hlim⟩

abbrev FiniteUnionCompact := @theorem_1_5_10_b

theorem theorem_1_5_10_c (hd : MetricLaws d) (Y : Set X) (hf : Y.Finite) : CompactSubset d Y := by
  letI := hf.to_subtype
  have hsing (y : Y) : CompactSubset d {y.val} := by
    apply (compactSubsetCriterion _ _).mpr
    intro u hu
    refine ⟨y.val, rfl, id, strictMono_id, fun ε hε => ⟨0, by simp, fun n _ => ?_⟩⟩
    change d (u n) y.val ≤ ε
    rw [show u n = y.val from hu n, hd.self]
    exact hε.le
  have heq : (⋃ y : Y, {y.val}) = Y := by
    ext x
    simp
  exact heq ▸ theorem_1_5_10_b (fun y : Y => {y.val}) hsing

abbrev FiniteSubsetCompact := @theorem_1_5_10_c
abbrev exercise_1_5_7_a := @theorem_1_5_10_a
abbrev VerifyCompactWithinCompact := @exercise_1_5_7_a
abbrev exercise_1_5_7_b := @theorem_1_5_10_b
abbrev VerifyFiniteUnionCompact := @exercise_1_5_7_b
abbrev exercise_1_5_7_c := @theorem_1_5_10_c
abbrev VerifyFiniteSubsetCompact := @exercise_1_5_7_c

end
end Tao.Analysis2.Chapter01

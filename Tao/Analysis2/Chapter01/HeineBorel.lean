import Tao.Analysis2.Chapter01.Compactness

/-! Theorem 1.5.7 and Exercise 1.5.3 (PDF 33–34, 36). Apply the real
Heine–Borel theorem successively to each coordinate. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Filter Set Topology

variable {n : ℕ}

/-- One subsequence suffices for any finite set of constrained coordinates. -/
lemma simultaneousExtraction (u : ℕ → Coordinates n) (r : ℝ) (positive : 0 < r)
    (bounded : ∀ k i, |u k i| ≤ r) (I : Finset (Fin n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ I, ∃ x, Tendsto (fun k => u (φ k) i) atTop (𝓝 x) := by
  have intervalCompact : CompactSubset RealDistance (Icc (-r) r) :=
    (RealHeineBorel _).mpr ⟨(closedBridge _).mpr isClosed_Icc,
      (RealBoundedAgreement _).mpr ⟨r, positive, Subset.rfl⟩⟩
  induction I using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert i I _ previous =>
    obtain ⟨φ, increasing, converges⟩ := previous
    obtain ⟨x, _, ψ, further, convergesAtNewIndex⟩ :=
      (compactSubsetCriterion _ _).mp intervalCompact (fun k => u (φ k) i)
        (fun k => abs_le.mp (bounded (φ k) i))
    refine ⟨φ ∘ ψ, increasing.comp further, fun j member => ?_⟩
    rcases Finset.mem_insert.mp member with rfl | oldIndex
    · exact ⟨x, convergenceBridge.mp convergesAtNewIndex⟩
    · obtain ⟨y, convergesAtOldIndex⟩ := converges j oldIndex
      exact ⟨y, convergesAtOldIndex.comp further.tendsto_atTop⟩

lemma heineBorelByCoordinates {d : Coordinates n → Coordinates n → ℝ} (hd : MetricLaws d)
    (hlower : ∀ x y i, |x i - y i| ≤ d x y)
    (hlim : ∀ (u : ℕ → Coordinates n) (x : Coordinates n), (∀ i, RealConvergence 0 (fun k => u k i) (x i)) → ConvergesIn d 0 u x)
    (E : Set (Coordinates n)) : CompactSubset d E ↔ ClosedIn d E ∧ BoundedIn d E := by
  refine ⟨corollary_1_5_6 hd E, ?_⟩
  rintro ⟨hc, hb⟩
  apply (compactSubsetCriterion _ _).mpr
  intro u hu
  obtain ⟨r, hr, h⟩ := hb 0
  have hbox (k : ℕ) (i : Fin n) : |u k i| ≤ r := by
    have hk : d (u k) 0 < r := h (hu k)
    simpa using (hlower _ _ i).trans hk.le
  obtain ⟨φ, hφ, hi⟩ := simultaneousExtraction u r hr hbox Finset.univ
  choose x hx using fun i => hi i (Finset.mem_univ i)
  have hconv : ConvergesIn d 0 (u ∘ φ) x :=
    hlim _ _ fun i => (realConvergence_iff ..).mpr (hx i)
  have hmem := (proposition_1_2_15_b hd E).2.mp hc 0 (u ∘ φ) x (fun _ _ => hu _) hconv
  exact ⟨x, hmem, φ, hφ, hconv⟩

theorem theorem_1_5_7 [NeZero n] (E : Set (Coordinates n)) :
    (CompactSubset euclideanDistance E ↔ ClosedIn euclideanDistance E ∧ BoundedIn euclideanDistance E) ∧
    (CompactSubset taxicabDistance E ↔ ClosedIn taxicabDistance E ∧ BoundedIn taxicabDistance E) ∧
    (CompactSubset supDistance E ↔ ClosedIn supDistance E ∧ BoundedIn supDistance E) := by
  refine ⟨heineBorelByCoordinates (example_1_1_6 _) coordinate_le_euclidean ?_ _,
    heineBorelByCoordinates (example_1_1_7 _) coordinate_le_taxicab ?_ _,
    heineBorelByCoordinates (example_1_1_9 _) coordinate_le_sup ?_ _⟩
  · intro u x h
    obtain ⟨he, ht, hs⟩ := proposition_1_1_18 0 u x
    exact he.mpr (ht.mpr (hs.mpr h))
  · intro u x h
    obtain ⟨_, ht, hs⟩ := proposition_1_1_18 0 u x
    exact ht.mpr (hs.mpr h)
  · intro u x h
    exact (proposition_1_1_18 0 u x).2.2.mpr h

abbrev HeineBorel := @theorem_1_5_7
abbrev exercise_1_5_3 := @theorem_1_5_7
abbrev VerifyHeineBorel := @exercise_1_5_3

end
end Tao.Analysis2.Chapter01

import Kaplansky.SetTheoryAndMetricSpaces.Section5_3.CompactBasics
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Data.Set.Pairwise.Chain
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_3
open Set Filter TopologicalSpace UniformSpace
open scoped Topology
universe u

theorem theorem_74 (α : Type u) [MetricSpace α] :
    (CompactSpace (Completion α) ↔
      ∀ s : ℕ → α, ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (s ∘ φ)) ∧
    ((∀ s : ℕ → α, ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (s ∘ φ)) ↔
      ∀ ε > (0 : ℝ), ∃ T : Set α, T.Finite ∧ ∀ x, ∃ y ∈ T, dist x y < ε) ∧
    ((∀ ε > (0 : ℝ), ∃ T : Set α, T.Finite ∧ ∀ x, ∃ y ∈ T, dist x y < ε) ↔
      ∀ ε > (0 : ℝ), ∃ C : Set (Set α), C.Finite ∧ ⋃₀ C = univ ∧
        ∀ A ∈ C, Metric.ediam A < ENNReal.ofReal ε) ∧
    ((∀ ε > (0 : ℝ), ∃ C : Set (Set α), C.Finite ∧ ⋃₀ C = univ ∧
        ∀ A ∈ C, Metric.ediam A < ENNReal.ofReal ε) ↔
      ∀ ε > (0 : ℝ), ∀ A : Set α, A.Infinite →
        ∃ B ⊆ A, B.Infinite ∧ Metric.ediam B < ENNReal.ofReal ε) := by
  classical
  let P := TotallyBounded (univ : Set α)
  let A := CompactSpace (Completion α)
  let B := ∀ s : ℕ → α, ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (s ∘ φ)
  let C := ∀ ε > (0 : ℝ), ∃ T : Set α, T.Finite ∧ ∀ x, ∃ y ∈ T, dist x y < ε
  let D := ∀ ε > (0 : ℝ), ∃ C : Set (Set α), C.Finite ∧ ⋃₀ C = univ ∧
        ∀ A ∈ C, Metric.ediam A < ENNReal.ofReal ε
  let E := ∀ ε > (0 : ℝ), ∀ A : Set α, A.Infinite →
        ∃ B ⊆ A, B.Infinite ∧ Metric.ediam B < ENNReal.ofReal ε
  have hpa : P ↔ A := by
    constructor
    · intro h
      have ht : TotallyBounded (range ((↑) : α → Completion α)) := by
        simpa only [image_univ] using
          (totallyBounded_image_iff (Completion.isUniformInducing_coe α)).mpr h
      have hu : TotallyBounded (univ : Set (Completion α)) :=
        (Completion.denseRange_coe (α := α)).closure_range ▸ ht.closure
      exact isCompact_univ_iff.mp (hu.isCompact_of_isClosed isClosed_univ)
    · intro h
      letI : CompactSpace (Completion α) := h
      have ht := isCompact_univ.totallyBounded.subset
        (subset_univ (range ((↑) : α → Completion α)))
      apply (totallyBounded_image_iff (Completion.isUniformInducing_coe α)).mp
      simpa only [image_univ] using ht
  have hab : A → B := by
    intro h s
    letI : CompactSpace (Completion α) := h
    obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq (fun n => (s n : Completion α))
    refine ⟨φ, hφ, ?_⟩
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    simpa only [Function.comp_apply, Completion.dist_eq] using
      (Metric.cauchySeq_iff.mp hx.cauchySeq ε hε)
  have hpc : P ↔ C := by
    rw [show P = TotallyBounded (univ : Set α) from rfl, Metric.totallyBounded_iff]
    simp only [C, subset_def, mem_univ, mem_iUnion, Metric.mem_ball, true_implies, exists_prop]
  have separated (h : ∀ ε > (0 : ℝ), ∀ S : Set α,
      S.Pairwise (fun x y => ε ≤ dist x y) → S.Finite) : C := by
    intro ε hε
    obtain ⟨S, hS⟩ := zorn_subset {S : Set α | S.Pairwise (fun x y => ε ≤ dist x y)} (by
      intro K hK hc
      exact ⟨⋃₀ K, hc.pairwise_sUnion.mpr hK, fun _ hk => subset_sUnion_of_mem hk⟩)
    refine ⟨S, h ε hε S hS.prop, ?_⟩
    intro x
    by_contra hn
    have hd : ∀ y ∈ S, ε ≤ dist x y := by simpa only [not_exists, not_and, not_lt] using hn
    have hp : (insert x S).Pairwise (fun a b => ε ≤ dist a b) := by
      rw [Set.pairwise_insert]
      exact ⟨hS.prop, fun y hy _ => ⟨hd y hy, by simpa only [dist_comm] using hd y hy⟩⟩
    have hx : x ∈ S := hS.2 hp (subset_insert x S) (mem_insert x S)
    exact hε.not_ge (by simpa using hd x hx)
  have hbc : B → C := by
    intro h
    apply separated
    intro ε hε S hS
    by_contra hn
    letI : Infinite S := (show S.Infinite from hn).to_subtype
    let s : ℕ → α := fun n => (Infinite.natEmbedding S n).val
    have hs (n : ℕ) : s n ∈ S := (Infinite.natEmbedding S n).property
    have hinj : Function.Injective s := Subtype.val_injective.comp (Infinite.natEmbedding S).injective
    obtain ⟨φ, hφ, hc⟩ := h s
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
    have hd := hS (hs (φ N)) (hs (φ (N + 1)))
      (fun he => (Nat.ne_of_lt (hφ (Nat.lt_succ_self N))) (hinj he))
    exact (not_lt_of_ge hd) (hN N le_rfl (N + 1) (Nat.le_succ N))
  have hcd : C → D := by
    intro h ε hε
    obtain ⟨T, hT, hcover⟩ := h (ε / 3) (by positivity)
    refine ⟨(fun x => Metric.ball x (ε / 3)) '' T, hT.image _, ?_, ?_⟩
    · apply eq_univ_of_forall
      intro x
      obtain ⟨y, hy, hxy⟩ := hcover x
      exact mem_sUnion.mpr ⟨_, mem_image_of_mem _ hy, hxy⟩
    · rintro _ ⟨x, _, rfl⟩
      apply lt_of_le_of_lt (Metric.ediam_le (fun a ha b hb => ?_))
        (show ENNReal.ofReal (2 * (ε / 3)) < ENNReal.ofReal ε from
          (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      have hh := dist_triangle a x b
      have ha' : dist a x < ε / 3 := ha
      have hb' : dist x b < ε / 3 := by simpa only [Metric.mem_ball, dist_comm] using hb
      linarith
  have hde : D → E := by
    intro h ε hε S hS
    obtain ⟨C, hC, hcover, hd⟩ := h ε hε
    have he : S = ⋃ A ∈ C, S ∩ A := by rw [← inter_iUnion₂, ← sUnion_eq_biUnion, hcover, inter_univ]
    have hi : ∃ A ∈ C, (S ∩ A).Infinite := by
      by_contra hn
      have hf : (⋃ A ∈ C, S ∩ A).Finite := hC.biUnion (fun A hA => by
        by_contra hi
        exact hn ⟨A, hA, hi⟩)
      exact hS (he ▸ hf)
    obtain ⟨A, hA, hi⟩ := hi
    exact ⟨S ∩ A, inter_subset_left, hi, (Metric.ediam_mono inter_subset_right).trans_lt (hd A hA)⟩
  have hec : E → C := by
    intro h
    apply separated
    intro ε hε S hS
    by_contra hn
    obtain ⟨T, hTS, hT, hd⟩ := h ε hε S hn
    obtain ⟨x, hx, y, hy, hxy⟩ := hT.nontrivial
    have hh := hS (hTS hx) (hTS hy) hxy
    have hl := (Metric.edist_le_ediam_of_mem hx hy).trans_lt hd
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hl
    exact hh.not_gt hl
  have hcb : C → B := fun h => hab (hpa.mp (hpc.mpr h))
  exact ⟨⟨hab, fun h => hpa.mp (hpc.mpr (hbc h))⟩, ⟨hbc, hcb⟩,
    ⟨hcd, fun h => hec (hde h)⟩, ⟨hde, fun h => hcd (hec h)⟩⟩
abbrev PrecompactnessCharacterizations := theorem_74

end Kaplansky.SetTheoryAndMetricSpaces.Section5_3

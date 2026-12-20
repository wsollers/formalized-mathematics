import Wilansky.TopologyForAnalysis.Chapter07.Products
import Mathlib.SetTheory.Cardinal.Continuum

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Function Topology Filter Cardinal

private theorem alternateCoordinate {I : Type*} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {a b : Y} (different : a ≠ b) (encode : Set ℕ ↪ I) :
    ¬ SeqCompactSpace (I → Y) := by
  classical
  let terms := fun (n : ℕ) (i : I) => if ∃ S : Set ℕ, encode S = i ∧ n ∈ S then a else b
  have evaluate (n : ℕ) (S : Set ℕ) : terms n (encode S) = if n ∈ S then a else b := by
    simp [terms, encode.injective.eq_iff]
  intro sequential
  obtain ⟨limit, chooseIndex, increasing, converges⟩ := SeqCompactSpace.tendsto_subseq terms
  let even := fun k : ℕ => 2*k
  let odd := fun k : ℕ => 2*k+1
  let S := range (chooseIndex ∘ even)
  have coordinate := tendsto_pi_nhds.1 converges (encode S)
  have first : Tendsto (fun _ : ℕ => a) atTop (𝓝 (limit (encode S))) := by
    have rises : StrictMono even := fun _ _ order => by unfold even; omega
    refine (coordinate.comp rises.tendsto_atTop).congr' (.of_forall fun k => ?_)
    exact (evaluate _ S).trans (if_pos (mem_range_self k))
  have second : Tendsto (fun _ : ℕ => b) atTop (𝓝 (limit (encode S))) := by
    have rises : StrictMono odd := fun _ _ order => by unfold odd; omega
    refine (coordinate.comp rises.tendsto_atTop).congr' (.of_forall fun k => ?_)
    refine (evaluate _ S).trans (if_neg ?_)
    rintro ⟨j, equal⟩
    have impossible : 2*j = 2*k+1 := increasing.injective equal
    omega
  exact different ((tendsto_nhds_unique tendsto_const_nhds first).trans
    (tendsto_nhds_unique second tendsto_const_nhds))

private def codeSubsets {I : Type} (large : 𝔠 ≤ #I) : Set ℕ ↪ I :=
  Classical.choice (show #(Set ℕ) ≤ #I by rwa [mk_set_nat])

theorem example_7_4_2 {I : Type} (large : 𝔠 ≤ #I) : CompactSpace unitInterval ∧
    SeqCompactSpace unitInterval ∧ CompactSpace (I → unitInterval) ∧
    ¬ SeqCompactSpace (I → unitInterval) :=
  ⟨inferInstance, inferInstance, theorem_7_4_1,
    alternateCoordinate (show (0 : unitInterval) ≠ 1 from zero_ne_one) (codeSubsets large)⟩
abbrev LargeCompactIntervalPowerNotSequentiallyCompact := @example_7_4_2

theorem problem_7_4_102 {I : Type} (large : 𝔠 ≤ #I) :
    ¬ SeqCompactSpace (I → Bool) :=
  alternateCoordinate Bool.false_ne_true (codeSubsets large)
abbrev LargeBinaryPowerNotSequentiallyCompact := @problem_7_4_102

theorem problem_7_4_201 (I : Type*) : CountablyCompactSpace (I → unitInterval) :=
  p144_l09 (.inl theorem_7_4_1)
abbrev IntervalPowerCountablyCompact := problem_7_4_201

theorem theorem_7_4_2 {I : Type*} [Countable I] {spaces : I → Type*}
    [∀ i, TopologicalSpace (spaces i)] [∀ i, SeqCompactSpace (spaces i)] :
    SeqCompactSpace (∀ i, spaces i) := by
  constructor
  intro sequence _
  cases isEmpty_or_nonempty I with
  | inl empty =>
    exact ⟨sequence 0, trivial, id, strictMono_id, tendsto_pi_nhds.2 (fun i => isEmptyElim i)⟩
  | inr inhabited =>
    obtain ⟨enumerate, lists⟩ := exists_surjective_nat I
    choose limits select increases converges using fun (r : ℕ) (row : ℕ → ℕ) =>
      SeqCompactSpace.tendsto_subseq (fun k => sequence (row k) (enumerate r))
    let rows : ℕ → ℕ → ℕ := Nat.rec id (fun r current => current ∘ select r current)
    have next (r k : ℕ) : rows (r+1) k = rows r (select r (rows r) k) := rfl
    have increasing (r : ℕ) : StrictMono (rows r) := by
      induction r with
      | zero => exact strictMono_id
      | succ r previous => exact previous.comp (increases r (rows r))
    let diagonal := fun k => rows k k
    have rises : StrictMono diagonal := by
      apply strictMono_nat_of_lt_succ
      intro k
      change rows k k < rows (k+1) (k+1)
      rw [next]
      exact increasing k ((Nat.lt_succ_self k).trans_le ((increases k (rows k)).id_le _))
    have nested (r n : ℕ) (later : r ≤ n) (k : ℕ) : ∃ j ≥ k, rows n k = rows r j := by
      induction n, later using Nat.le_induction generalizing k with
      | base => exact ⟨k, le_rfl, rfl⟩
      | succ n _ previous =>
        obtain ⟨j, large, same⟩ := previous (select n (rows n) k)
        exact ⟨j, ((increases n (rows n)).id_le k).trans large, (next n k).trans same⟩
    have coordinate (i : I) : ∃ x, Tendsto (fun k => sequence (diagonal k) i) atTop (𝓝 x) := by
      obtain ⟨r, rfl⟩ := lists i
      refine ⟨limits r (rows r), ?_⟩
      intro U near
      obtain ⟨start, remains⟩ := eventually_atTop.1 ((converges r (rows r)).eventually
        (eventually_mem_set.2 near))
      apply eventually_atTop.2
      refine ⟨max (r+1) start, fun n late => ?_⟩
      obtain ⟨j, large, same⟩ := nested (r+1) n (le_of_max_le_left late) n
      change sequence (rows n n) (enumerate r) ∈ U
      rw [same, next]
      exact remains j ((le_of_max_le_right late).trans large)
    choose point tends using coordinate
    exact ⟨point, trivial, diagonal, rises, tendsto_pi_nhds.2 tends⟩
abbrev SequentialCompactnessOfCountableProducts := @theorem_7_4_2

theorem problem_7_4_103 (functions : ℕ → ℚ → unitInterval) :
    ∃ (limit : ℚ → unitInterval) (indices : ℕ → ℕ), StrictMono indices ∧
      ∀ q, Tendsto (fun n => functions (indices n) q) atTop (𝓝 (limit q)) := by
  haveI : SeqCompactSpace (ℚ → unitInterval) := theorem_7_4_2
  obtain ⟨limit, indices, increasing, converges⟩ := SeqCompactSpace.tendsto_subseq functions
  exact ⟨limit, indices, increasing, tendsto_pi_nhds.1 converges⟩
abbrev RationalDomainPointwiseSubsequence := problem_7_4_103

end Wilansky.TopologyForAnalysis.Chapter07

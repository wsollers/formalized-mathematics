import Wilansky.TopologyForAnalysis.Chapter08.CompactTests
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter

private def layer (n : ℕ) : Set (ℝ → ℝ) :=
  ⋂ s : Finset ℝ, ⋂ (_ : n < s.card), ⋃ x ∈ (s : Set ℝ), {f | f x = (n : ℝ) + 1}

private theorem layerClosed (n : ℕ) : IsClosed (layer n) :=
  isClosed_iInter fun s => isClosed_iInter fun _ => s.finite_toSet.isClosed_biUnion fun x _ =>
    isClosed_eq (continuous_apply x) continuous_const

private theorem fewExceptions {n : ℕ} {f : ℝ → ℝ} (member : f ∈ layer n) :
    {x | f x ≠ (n : ℝ) + 1}.Finite := by
  by_contra infinite
  obtain ⟨s,inside,size⟩ := (show Set.Infinite _ from infinite).exists_subset_card_eq (n+1)
  obtain ⟨x,chosen,equal⟩ := mem_iUnion₂.mp
    (mem_iInter₂.mp member s (by rw [size]; omega))
  exact inside chosen equal

private theorem fewLayers {K : Set (ℝ → ℝ)} (compact : IsCompact K) :
    {n | (K ∩ layer n).Nonempty}.Finite := by
  let active := {n | (K ∩ layer n).Nonempty}
  choose f present using fun n : active => n.property
  let exceptions := ⋃ n : active, {x | f n x ≠ (n.val : ℝ) + 1}
  have small : exceptions.Countable :=
    countable_iUnion fun n => (fewExceptions (present n).2).countable
  have proper : exceptions ≠ univ := fun all => not_countable_univ (α := ℝ) (all ▸ small)
  obtain ⟨x,outside⟩ := (ne_univ_iff_exists_notMem _).mp proper
  obtain ⟨b,upper⟩ := (compact.image (continuous_apply x)).bddAbove
  obtain ⟨N,bound⟩ := exists_nat_gt b
  apply (finite_lt_nat N).subset
  intro n member
  let i : active := ⟨n,member⟩
  have value : f i x = (n : ℝ) + 1 :=
    Classical.byContradiction fun different => outside (mem_iUnion.mpr ⟨i,different⟩)
  have estimate : f i x ≤ b := upper (mem_image_of_mem _ (present i).1)
  have smaller : (n : ℝ) < N := by linarith
  exact_mod_cast smaller

theorem problem_8_1_202 : ¬ KSpace (ℝ → ℝ) := by
  classical
  intro coherent
  have closed : IsClosed (⋃ n, layer n) := by
    apply (CompactlyCoherentSpace.isClosed_iff _).mpr
    intro K compact
    let active := {n | (K ∩ layer n).Nonempty}
    have equality : (Subtype.val : K → ℝ → ℝ) ⁻¹' (⋃ n, layer n) =
        Subtype.val ⁻¹' (⋃ n ∈ active, layer n) := by
      ext f
      constructor
      · intro hit
        obtain ⟨n,member⟩ := mem_iUnion.mp hit
        exact mem_iUnion₂.mpr ⟨n,⟨f.val,f.property,member⟩,member⟩
      · intro hit
        obtain ⟨n,_,member⟩ := mem_iUnion₂.mp hit
        exact mem_iUnion.mpr ⟨n,member⟩
    rw [equality]
    exact ((fewLayers compact).isClosed_biUnion fun n _ => layerClosed n).preimage
      continuous_subtype_val
  let net (s : Finset ℝ) (x : ℝ) := if x ∈ s then (0 : ℝ) else (s.card : ℝ) + 1
  have inside (s : Finset ℝ) : net s ∈ ⋃ n, layer n := by
    refine mem_iUnion.mpr ⟨s.card,mem_iInter₂.mpr fun t larger => ?_⟩
    obtain ⟨x,hit,miss⟩ := Finset.not_subset.mp (show ¬ t ⊆ s from
      fun included => larger.not_ge (Finset.card_le_card included))
    exact mem_iUnion₂.mpr ⟨x,hit,if_neg miss⟩
  have limit : Tendsto net atTop (𝓝 (fun _ => (0 : ℝ))) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({x} : Finset ℝ)] with s contains
    exact (if_pos (show x ∈ s from contains (Finset.mem_singleton_self x))).symm
  obtain ⟨n,member⟩ := mem_iUnion.mp (closed.mem_of_tendsto limit (.of_forall inside))
  obtain ⟨x,missing⟩ := (fewExceptions member).exists_notMem
  exact missing (by change (0 : ℝ) ≠ (n : ℝ) + 1; positivity)
abbrev UncountableRealPowerFailsCompactTest := problem_8_1_202

end Wilansky.TopologyForAnalysis.Chapter08

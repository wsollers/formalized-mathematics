import Wilansky.TopologyForAnalysis.Chapter08.Saturation
import Wilansky.TopologyForAnalysis.Chapter08.Escaping
import Wilansky.TopologyForAnalysis.Chapter06.Powers
import Wilansky.TopologyForAnalysis.Chapter07.Subnets
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology TopologicalSpace Filter Cardinal Chapter02 Chapter03 Chapter04 Chapter05
open scoped Cardinal
universe u
variable {X : Type u} [TopologicalSpace X] [T35Space X]

theorem problem_8_3_108_hint : ∃ f : C(Beta ℕ,Cube ℝ), Function.Surjective f := by
  haveI := Chapter06.problem_6_7_201_a
  let denseMap : C(ℕ,Cube ℝ) := ⟨denseSeq _,continuous_of_discreteTopology⟩
  obtain ⟨F,agrees⟩ := lemma_8_3_2 denseMap
  exact ⟨F,ontoOfDense F (denseRange_denseSeq _) agrees⟩
abbrev BetaNaturalsCoverContinuumCube := problem_8_3_108_hint

theorem problem_8_3_108 : #(Beta ℕ) = 2 ^ 𝔠 := by
  haveI := SeparableSpace.of_denseRange _ (etaDense (X := ℕ))
  refine le_antisymm problem_5_3_104 ?_
  obtain ⟨f,onto⟩ := problem_8_3_108_hint
  refine le_trans ?_ (mk_le_of_surjective onto)
  change 2 ^ 𝔠 ≤ #(ℝ → unitInterval)
  rw [← power_def,mk_real,show #unitInterval = 𝔠 from mk_Icc_real zero_lt_one]
  exact power_le_power_right ((nat_lt_aleph0 2).le.trans aleph0_lt_continuum.le)
abbrev CardinalityOfBetaNaturals := problem_8_3_108

theorem problem_8_3_109_zero [Countable X] : ZeroDimensional (Beta X) := by
  refine ⟨{V | IsClopen (V : Set (Beta X))},?_,fun _ member => member⟩
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ both => (show IsClopen _ from both).2)
  intro z U member opened
  obtain ⟨f,zero,one,_⟩ := p081_l10.mp (inferInstanceAs (CompletelyRegularSpace (Beta X)))
    z Uᶜ opened.isClosed_compl (not_not.mpr member)
  obtain ⟨a,inside,miss⟩ := not_subset.mp
    (show ¬ Ioo (0 : ℝ) 1 ⊆ range (f ∘ eta) from fun included =>
      zero_lt_one.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((countable_range _).mono included)))
  let V := (f ∘ eta) ⁻¹' Iio a
  have both : IsClopen V := by
    have equality : V = (f ∘ eta) ⁻¹' Iic a := by
      ext x
      change f (eta x) < a ↔ f (eta x) ≤ a
      exact ⟨fun below => le_of_lt below,fun le => lt_of_le_of_ne le
        (fun equal => miss ⟨x,equal⟩)⟩
    exact ⟨equality.symm ▸ isClosed_Iic.preimage (f.continuous.comp etaContinuous),
      isOpen_Iio.preimage (f.continuous.comp etaContinuous)⟩
  let code : C(X,Fin 2) := ⟨V.indicator (fun _ => 1),both.continuous_indicator continuous_const⟩
  obtain ⟨F,agrees⟩ := lemma_8_3_2 code
  let W := F ⁻¹' {1}
  have clopen : IsClopen W :=
    ⟨isClosed_singleton.preimage F.continuous,(isOpen_discrete _).preimage F.continuous⟩
  have detects (x : X) : eta x ∈ W ↔ f (eta x) < a := by
    change F (eta x) = 1 ↔ x ∈ V
    rw [show F (eta x) = code x from congrFun agrees x]
    by_cases hit : x ∈ V <;> simp [code,hit]
  have upper : W ⊆ f ⁻¹' Iic a := by
    intro p hit
    have alternative : p ∉ W ∨ f p ≤ a :=
      etaDense.induction_on p (clopen.2.isClosed_compl.union
        (isClosed_Iic.preimage f.continuous)) (fun x => or_iff_not_imp_left.mpr
          (fun present => ((detects x).mp (not_not.mp present)).le))
    exact alternative.resolve_left (not_not.mpr hit)
  have lower : Wᶜ ⊆ f ⁻¹' Ici a := by
    intro p hit
    have alternative : p ∈ W ∨ a ≤ f p :=
      etaDense.induction_on p (clopen.1.union (isClosed_Ici.preimage f.continuous))
        (fun x => or_iff_not_imp_left.mpr (fun absent =>
          le_of_not_gt fun below => absent ((detects x).mpr below)))
    exact alternative.resolve_left hit
  refine ⟨W,clopen,?_,?_⟩
  · by_contra absent
    exact inside.1.not_ge ((show a ≤ f z from lower absent).trans_eq (zero rfl))
  · intro p hit
    by_contra outside
    exact inside.2.not_ge ((show f p = 1 from one outside).symm.trans_le (upper hit))
abbrev CountableSourceHasClopenBetaBasis := @problem_8_3_109_zero

theorem problem_8_3_109_total [Countable X] : TotallyDisconnectedSpace (Beta X) :=
  problem_5_2_111_a problem_8_3_109_zero
abbrev CountableSourceHasTotallyDisconnectedBeta := @problem_8_3_109_total

theorem problem_8_3_110 (x : RationalCopy) :
    ∃ u : ℕ → Beta RationalCopy, (∀ n, u n ∉ range eta) ∧ Tendsto u atTop (𝓝 (eta x)) := by
  apply (theorem_3_1_1 (S := (range eta)ᶜ) (problem_8_3_117 inferInstance)).mp
  by_contra missing
  rw [closure_compl] at missing
  have near : range eta ∈ 𝓝 (eta x) := mem_interior_iff_mem_nhds.mp (not_not.mp missing)
  obtain ⟨K,around,inside,small⟩ := local_compact_nhds near
  have compact : IsCompact (eta ⁻¹' K) := etaEmbedding.isCompact_iff.mpr
    (by rw [image_preimage_eq_of_subset inside]; exact small)
  have trace := etaContinuous.continuousAt around
  let incl := (Subtype.val : RationalCopy → ℝ)
  have inducing : IsDenseInducing incl :=
    ⟨IsEmbedding.subtypeVal.isInducing,denseRange_subtype_val.mpr Rat.denseRange_cast⟩
  have interval := inducing.closure_image_mem_nhds trace
  rw [(compact.image continuous_subtype_val).isClosed.closure_eq] at interval
  obtain ⟨_,⟨q,_,rfl⟩,irrational⟩ :=
    mem_closure_iff_nhds.mp (dense_irrational (incl x)) _ interval
  exact irrational q.property
abbrev RemainderSequencesReachEveryRational := problem_8_3_110

theorem problem_8_3_125 :
    ∃ (I : Type) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (net : I → Beta ℕ) (z : Beta ℕ), z ∉ range eta ∧ Tendsto net atTop (𝓝 z) ∧
      ∀ (J : Type u) [Preorder J] [IsDirectedOrder J] [Nonempty J] (subnet : J → Beta ℕ),
        Chapter07.Subnet net subnet → ¬ Function.Injective subnet := by
  obtain ⟨z,outside⟩ := betaNatOutside
  obtain ⟨I,order,directed,inhabited,net,inside,limit⟩ :=
    (theorem_3_4_2 (range eta) z).mp (etaDense z)
  refine ⟨I,order,directed,inhabited,net,z,outside,limit,?_⟩
  intro J orderJ directedJ inhabitedJ subnet selected injective
  have converges := Chapter07.problem_7_1_206 selected limit
  obtain ⟨indices,_,rfl⟩ := selected
  choose a equal using fun j => inside (indices j)
  haveI : Countable J := Function.Injective.countable (f := a)
    (fun i j same => injective ((equal i).symm.trans ((congrArg eta same).trans (equal j))))
  obtain ⟨sequence,_,cofinal⟩ := exists_seq_monotone_tendsto_atTop_atTop J
  exact theorem_8_3_2_b outside (a ∘ sequence)
    ((converges.comp cofinal).congr' (.of_forall fun n => (equal (sequence n)).symm))
abbrev ConvergentNetWithoutInjectiveSubnet := problem_8_3_125

theorem problem_8_3_204_retract {A : Type*} :
    ¬ ∃ i : Beta ℕ → Cube A, ∃ r : C(Cube A,Beta ℕ), Function.LeftInverse r i := by
  rintro ⟨i,r,fixes⟩
  exact problem_8_3_204 ⟨r,fixes.surjective⟩
abbrev BetaNaturalsNotCubeRetract := @problem_8_3_204_retract

end Wilansky.TopologyForAnalysis.Chapter08

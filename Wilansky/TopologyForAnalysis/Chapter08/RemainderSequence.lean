import Wilansky.TopologyForAnalysis.Chapter08.Remainders
import Wilansky.TopologyForAnalysis.Chapter07.ThinCubes

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Filter Topology Chapter06 Chapter07

private def blank : BinaryCube := fun _ => false
private abbrev puncture := ↥({blank}ᶜ : Set BinaryCube)

private def mark (i : ℝ) (x : BinaryCube) : puncture := by
  classical
  refine ⟨fun j => if j = i then true else x j,fun same => ?_⟩
  have equal := congrFun (show _ = blank from same) i
  simp [blank] at equal

private theorem markLimit (i : ℝ) :
    Tendsto (fun x => mark i x) (𝓝 blank) (𝓝 (mark i blank)) := by
  classical
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases same : j = i
  · simpa [mark,same] using (tendsto_const_nhds (x := true) (f := 𝓝 blank))
  · simpa [mark,same] using ((continuous_apply j (A := fun _ : ℝ => Bool)).tendsto blank)

private theorem countableDependence (test : C(puncture,unitInterval)) (x : puncture) :
    ∃ used : Set ℝ, used.Countable ∧ ∀ i ∉ used, test (mark i x) = test x := by
  obtain ⟨family,opened,small,cut⟩ := (IsGδ.singleton (test x)).preimage test.continuous
  have hit : x ∈ ⋂₀ family := cut ▸ (show x ∈ test ⁻¹' {test x} from rfl)
  have support (U : family) : ∃ S : Set ℝ, S.Finite ∧ ∀ i ∉ S, mark i x ∈ U.val := by
    have near := (opened U U.property).mem_nhds (mem_sInter.mp hit U U.property)
    rw [IsEmbedding.subtypeVal.isInducing.nhds_eq_comap x] at near
    obtain ⟨V,around,inside⟩ := near
    obtain ⟨S,few,forces⟩ := p119_l36 around
    refine ⟨S,few,fun i outside => inside (forces (mark i x).val fun j member => ?_)⟩
    have different : j ≠ i := fun same => outside (same ▸ member)
    exact if_neg different
  choose used finite stable using support
  haveI := small.to_subtype
  refine ⟨⋃ U, used U,countable_iUnion (fun U => (finite U).countable),fun i outside => ?_⟩
  change mark i x ∈ test ⁻¹' {test x}
  rw [cut]
  exact mem_sInter.mpr fun U member => stable ⟨U,member⟩ i fun hit =>
    outside (mem_iUnion.mpr ⟨_,hit⟩)

theorem p168_l29 :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T35Space X) (u : ℕ → X) (z : Beta X),
      z ∉ range eta ∧ Tendsto (eta ∘ u) atTop (𝓝 z) := by
  classical
  let sample := fun n : ℕ => mark n blank
  have limit : Tendsto (fun n => (sample n).val) atTop (𝓝 blank) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop i)] with n large
    exact (if_neg large.ne).symm
  have coordinate (test : C(puncture,unitInterval)) :
      ∃ value, Tendsto (test ∘ sample) atTop (𝓝 value) := by
    choose used small stable using fun n => countableDependence test (sample n)
    have proper : (⋃ n, used n) ≠ univ :=
      fun all => not_countable_univ (α := ℝ) (all ▸ countable_iUnion small)
    obtain ⟨i,unused⟩ := (ne_univ_iff_exists_notMem _).mp proper
    refine ⟨test (mark i blank),((test.continuous.tendsto _).comp
      ((markLimit i).comp limit)).congr' (.of_forall fun n => ?_)⟩
    exact stable n i fun member => unused (mem_iUnion.mpr ⟨n,member⟩)
  choose values converges using coordinate
  have productLimit : Tendsto (Evaluate ∘ sample) atTop (𝓝 values) :=
    tendsto_pi_nhds.mpr converges
  let z : Beta puncture := ⟨values,mem_closure_of_tendsto productLimit
    (.of_forall fun n => mem_range_self (sample n))⟩
  have reaches : Tendsto (eta ∘ sample) atTop (𝓝 z) := tendsto_subtype_rng.mpr productLimit
  refine ⟨puncture,inferInstance,inferInstance,sample,z,?_,reaches⟩
  rintro ⟨x,same⟩
  rw [← same] at reaches
  exact x.property (tendsto_nhds_unique
    (tendsto_subtype_rng.mp (etaEmbedding.tendsto_nhds_iff.mpr reaches)) limit)
abbrev TychonoffSequenceCanReachBetaRemainder := p168_l29

end Wilansky.TopologyForAnalysis.Chapter08

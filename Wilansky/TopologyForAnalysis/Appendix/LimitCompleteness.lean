import Wilansky.TopologyForAnalysis.Appendix.FiniteSequences
import Mathlib.Analysis.Convex.Gauge

/-! A strict inductive limit of a sequence of Fréchet spaces is complete. -/

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology Uniformity Pointwise
universe u
variable {E : Type u} [AddCommGroup E] [Module ℝ E]

namespace StrictLimit

/-- The same vector space with the topology of a single seminorm. -/
def Retopologized (_ : Seminorm ℝ E) : Type u := E

section Instances
variable (p : Seminorm ℝ E)
instance : AddCommGroup (Retopologized p) := inferInstanceAs (AddCommGroup E)
instance : Module ℝ (Retopologized p) := inferInstanceAs (Module ℝ E)
def own : Seminorm ℝ (Retopologized p) := p
def family : SeminormFamily ℝ (Retopologized p) Unit := fun _ => own p
instance : TopologicalSpace (Retopologized p) := (family p).moduleFilterBasis.topology
theorem generated : WithSeminorms (family p) := ⟨rfl⟩
instance : IsTopologicalAddGroup (Retopologized p) := (generated p).topologicalAddGroup
instance : ContinuousSMul ℝ (Retopologized p) := (generated p).continuousSMul
instance : LocallyConvexSpace ℝ (Retopologized p) := (generated p).toLocallyConvexSpace
end Instances

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

def Universal (stage : ℕ → Submodule ℝ E) := ∀ (F : Type u) [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
  (f : E →ₗ[ℝ] F), Continuous f ↔ ∀ n, Continuous (f.comp (stage n).subtype)

omit [ContinuousSMul ℝ E] in
theorem seminorm_continuous {stage : ℕ → Submodule ℝ E} (universal : Universal stage)
    (p : Seminorm ℝ E) (stages : ∀ n, Continuous (p.comp (stage n).subtype)) : Continuous p := by
  let f : E →ₗ[ℝ] Retopologized p := LinearMap.id (R := ℝ) (M := E)
  have cont : Continuous f := (universal _ f).mpr fun n =>
    (generated p).continuous_of_continuous_comp _ fun _ => stages n
  exact ((generated p).continuous_seminorm ()).comp cont

/-- An absolutely convex set is a neighborhood of zero once each of its traces is. -/
theorem neighborhood {stage : ℕ → Submodule ℝ E} (universal : Universal stage)
    (covers : ∀ x : E, ∃ n, x ∈ stage n) {U : Set E} (shape : AbsConvex ℝ U)
    (traces : ∀ n, ((stage n).subtype ⁻¹' U) ∈ 𝓝 (0 : stage n)) : U ∈ 𝓝 (0 : E) := by
  have absorbs : Absorbent ℝ U := by
    intro x
    obtain ⟨n, hx⟩ := covers x
    have near := (absorbent_nhds_zero (𝕜 := ℝ) (traces n)) ⟨x, hx⟩
    rw [absorbs_iff_eventually_cobounded_mapsTo] at near ⊢
    exact near.mono fun c hc y hy => by
      rw [mem_singleton_iff.mp hy]
      exact hc (mem_singleton (⟨x, hx⟩ : stage n))
  let p := gaugeSeminorm shape.1 shape.2 absorbs
  have continuous : Continuous p := seminorm_continuous universal p fun n =>
    Seminorm.continuous' (r := 1) (mem_of_superset (traces n) fun x hx => by
      rw [Seminorm.mem_closedBall_zero]
      exact gauge_le_one_of_mem hx)
  have small : {x | p x < 1} ∈ 𝓝 (0 : E) :=
    (isOpen_lt continuous continuous_const).mem_nhds (by simp)
  refine mem_of_superset small ?_
  have origin : (0 : E) ∈ U := by simpa using mem_of_mem_nhds (traces 0)
  exact setOf_gauge_lt_one_subset_self shape.2 origin absorbs

/-- Some stage meets every small enlargement of the members of a Cauchy filter. -/
theorem meets_stage [LocallyConvexSpace ℝ E] {stage : ℕ → Submodule ℝ E}
    (universal : Universal stage) (increasing : Monotone stage)
    (covers : ∀ x : E, ∃ n, x ∈ stage n) {l : Filter E} [NeBot l]
    (cauchy : ∀ U ∈ 𝓝 (0 : E), ∃ S ∈ l, ∀ x ∈ S, ∀ y ∈ S, x - y ∈ U) :
    ∃ n, ∀ S ∈ l, ∀ V ∈ 𝓝 (0 : E), ∃ z ∈ S, ∃ v ∈ V, z + v ∈ stage n := by
  by_contra! h
  choose S large V near misses using h
  choose C good inside using fun n => (nhds_hasBasis_absConvex ℝ E).mem_iff.mp (near n)
  let W (n : ℕ) : Set E := ⋂ i ∈ Iic n, C i
  have Wnear (n : ℕ) : W n ∈ 𝓝 (0 : E) :=
    (biInter_mem (finite_Iic n)).mpr fun i _ => (good i).1
  have Wshape (n : ℕ) : AbsConvex ℝ (W n) :=
    ⟨balanced_iInter₂ fun i _ => (good i).2.1, convex_iInter₂ fun i _ => (good i).2.2⟩
  have Wdown {i n : ℕ} (h : n ≤ i) : W i ⊆ W n := biInter_subset_biInter_left (Iic_subset_Iic.mpr h)
  let U : Set E := ⋂ n, ((stage n : Set E) + W n)
  have shape : AbsConvex ℝ U := by
    refine ⟨balanced_iInter fun n => ?_, convex_iInter fun n => ?_⟩
    · refine Balanced.add ?_ (Wshape n).1
      exact balanced_iff_smul_mem.mpr fun _ _ _ hx => (stage n).smul_mem _ hx
    · exact (stage n).convex.add (Wshape n).2
  have traces (i : ℕ) : ((stage i).subtype ⁻¹' U) ∈ 𝓝 (0 : stage i) := by
    have pulled : (stage i).subtype ⁻¹' W i ∈ 𝓝 (0 : stage i) :=
      (continuous_subtype_val.tendsto (0 : stage i)) (Wnear i)
    refine mem_of_superset pulled fun x hx => mem_iInter.mpr fun n => ?_
    rcases le_total i n with h | h
    · exact ⟨x, increasing h x.2, 0, mem_of_mem_nhds (Wnear n), add_zero _⟩
    · exact ⟨0, (stage n).zero_mem, x, Wdown h hx, zero_add _⟩
  obtain ⟨T, hT, close⟩ := cauchy U (neighborhood universal covers shape traces)
  obtain ⟨w, hw⟩ := Filter.nonempty_of_mem hT
  obtain ⟨k, hk⟩ := covers w
  obtain ⟨z, hz, hzS⟩ := Filter.nonempty_of_mem (inter_mem hT (large k))
  obtain ⟨e, he, v, hv, sum⟩ := mem_iInter.mp (close w hw z hz) k
  refine misses k z hzS v (inside k (mem_iInter₂.mp hv k (mem_Iic.mpr le_rfl))) ?_
  have : z + v = w - e := by
    have sum' : e + v = w - z := sum
    rw [eq_sub_iff_add_eq, add_assoc, add_comm v e, sum', add_sub_cancel]
  rw [this]
  exact (stage k).sub_mem hk he

end StrictLimit

-- Supplied proof of Table 4 (printed p. 336, PDF 356:26).
theorem p356_l26 [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (limit : StrictLF.{u, u} E) :
    @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace E) := by
  obtain ⟨-, convex, stage, increasing, covers, stages, universal⟩ := limit
  letI := IsTopologicalAddGroup.rightUniformSpace E
  haveI : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  refine ⟨fun {l} cauchy => ?_⟩
  haveI := cauchy.1
  obtain ⟨n, meets⟩ := StrictLimit.meets_stage universal increasing.monotone covers (l := l)
    fun U hU => by
      have entourage : {q : E × E | q.1 - q.2 ∈ U} ∈ 𝓤 E := by
        rw [uniformity_eq_comap_nhds_zero_swapped]
        exact preimage_mem_comap hU
      obtain ⟨S, hS, sub⟩ := (cauchy_iff.mp cauchy).2 _ entourage
      exact ⟨S, hS, fun x hx y hy => sub (mk_mem_prod hx hy)⟩
  let fat : Filter E := map (fun q : E × E => q.1 + q.2) (l ×ˢ 𝓝 0)
  have fatCauchy : Cauchy fat := (cauchy.prod cauchy_nhds).map uniformContinuous_add
  have finer : l ≤ fat := by
    have : l = map (fun q : E × E => q.1 + q.2) (l ×ˢ pure 0) := by
      rw [prod_pure, map_map]
      simp [Function.comp_def]
    rw [this]
    exact map_mono (prod_mono_right _ (pure_le_nhds 0))
  haveI : NeBot (fat ⊓ 𝓟 (stage n : Set E)) := by
    rw [inf_principal_neBot_iff]
    intro A hA
    obtain ⟨S, hS, V, hV, sub⟩ := mem_prod_iff.mp (mem_map.mp hA)
    obtain ⟨z, hz, v, hv, hit⟩ := meets S hS V hV
    exact ⟨z + v, sub (mk_mem_prod hz hv), hit⟩
  have complete : IsComplete (stage n : Set E) := by
    rw [← completeSpace_coe_iff_isComplete]
    haveI : IsUniformAddGroup (stage n) := (stage n).toAddSubgroup.isUniformAddGroup
    have same : IsTopologicalAddGroup.rightUniformSpace (stage n) =
        (inferInstance : UniformSpace (stage n)) := IsUniformAddGroup.rightUniformSpace_eq
    have := (stages n).2.2
    rw [same] at this
    exact this
  obtain ⟨x, -, near⟩ := complete _ (fatCauchy.mono inf_le_left) inf_le_right
  have touches : ClusterPt x fat :=
    (inferInstance : NeBot (fat ⊓ 𝓟 (stage n : Set E))).mono (le_inf near inf_le_left)
  exact ⟨x, finer.trans (le_nhds_of_cauchy_adhp fatCauchy touches)⟩
abbrev StrictInductiveLimitsAreComplete := @p356_l26

end Wilansky.TopologyForAnalysis.Appendix

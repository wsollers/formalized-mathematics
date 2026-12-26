import Wilansky.TopologyForAnalysis.Chapter13.WeakCompactness
import Wilansky.TopologyForAnalysis.Chapter05.LocalCompactness
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology Filter OnePoint

private def truncation (n : ℕ) (x : OnePoint ℕ) : ℕ :=
  x.elim 0 (fun k => if k ≤ n then k+1 else 0)
private def code (x : OnePoint ℕ) := x.elim 0 Nat.succ
private lemma regularTruncations : range truncation ⊆ PointwiseMaps (OnePoint ℕ) ℕ := by
  rintro _ ⟨n,rfl⟩
  apply (continuous_iff_from_nat _).mpr
  exact tendsto_const_nhds.congr' ((eventually_gt_atTop n).mono
    fun k large => by simp [truncation,not_le.mpr large])
private lemma truncationLimit : Tendsto truncation atTop (𝓝 code) := by
  apply tendsto_pi_nhds.mpr
  intro x
  induction x using OnePoint.rec with
  | infty => exact tendsto_const_nhds
  | coe k =>
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono
      fun n large => by simp [code,truncation,large])

theorem problem_13_4_113_interchange : Commutes (range truncation) := by
  intro f member points columns rows a b column row first second
  choose index equal using member
  haveI : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ))
  haveI := Chapter05.problem_5_4_202 (X := OnePoint ℕ)
  obtain ⟨z,_,φ,increasing,subseq⟩ := isCompact_univ.tendsto_subseq
    (x := fun m => (index m : OnePoint ℕ)) (by simp)
  induction z using OnePoint.rec with
  | coe k =>
    have openPoint : IsOpen ({(k : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
      rw [OnePoint.isOpen_def]
      exact ⟨fun impossible => (infty_ne_coe k impossible).elim,isOpen_discrete _⟩
    have repeated : ∀ᶠ m in atTop, f (φ m) = truncation k := by
      filter_upwards [subseq.eventually (openPoint.mem_nhds rfl)] with m hit
      have same : index (φ m) = k := OnePoint.coe_injective hit
      rw [← equal,same]
    have values (n : ℕ) : columns n = truncation k (points n) :=
      tendsto_nhds_unique ((column n).comp increasing.tendsto_atTop)
        (tendsto_const_nhds.congr' (repeated.mono fun m same =>
          (congrFun same (points n)).symm))
    have tail : ∀ᶠ m in atTop, rows (φ m) = a := repeated.mono fun m same =>
      tendsto_nhds_unique (row (φ m)) (first.congr fun n =>
        (values n).trans (congrFun same (points n)).symm)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (tail.mono fun _ h => h.symm))
      (second.comp increasing.tendsto_atTop)
  | infty =>
    have escapes : Tendsto (index ∘ φ) atTop atTop := by
      apply tendsto_atTop.mpr
      intro k
      have near : (((↑) : ℕ → OnePoint ℕ) '' Iio k)ᶜ ∈ 𝓝 ∞ :=
        ((finite_Iio k).image _).isClosed.isOpen_compl.mem_nhds infty_notMem_image_coe
      filter_upwards [subseq.eventually near] with m avoids
      exact le_of_not_gt fun small => avoids (mem_image_of_mem _ small)
    have value (n : ℕ) : columns n = code (points n) :=
      tendsto_nhds_unique ((column n).comp increasing.tendsto_atTop)
        (((tendsto_pi_nhds.mp truncationLimit (points n)).comp escapes).congr
          fun m => congrFun (equal (φ m)) _)
    have fixed : ∀ᶠ n in atTop, code (points n) = a := by
      filter_upwards [first.eventually ((isOpen_discrete {a}).mem_nhds rfl)] with n hit
      exact (value n).symm.trans hit
    obtain ⟨k,hk⟩ := fixed.exists
    have injective : Function.Injective code := by
      intro x y
      induction x using OnePoint.rec <;> induction y using OnePoint.rec <;> simp [code]
    have same (m : ℕ) : rows m = f m (points k) := tendsto_nhds_unique (row m)
      (tendsto_const_nhds.congr' (fixed.mono fun n hit =>
        congrArg (f m) (injective (hk.trans hit.symm))))
    rw [← hk,← value k]
    exact tendsto_nhds_unique (column k) (second.congr same)
abbrev TruncationsCommuteWhenLimitsExist := problem_13_4_113_interchange -- 318:43-47 | Finite truncations of an injective natural code satisfy interchange: repeated rows or eventually fixed arguments determine both limits.

theorem problem_13_4_113_a :
    range truncation ⊆ PointwiseMaps (OnePoint ℕ) ℕ ∧
    ¬ closure (range truncation) ⊆ PointwiseMaps (OnePoint ℕ) ℕ := by
  refine ⟨regularTruncations,fun sub => ?_⟩
  have limit := (continuous_iff_from_nat code).mp
    (sub (mem_closure_of_tendsto truncationLimit (Eventually.of_forall mem_range_self)))
  obtain ⟨n,hit⟩ := (limit.eventually ((isOpen_discrete {0}).mem_nhds rfl)).exists
  exact Nat.succ_ne_zero n hit
abbrev InterchangeWithoutContinuousPointClosure := problem_13_4_113_a -- 318:43-47 | With compact one-point source but noncompact discrete range the limit code is discontinuous at infinity.
theorem problem_13_4_113_b :
    ¬ IsCompact (relativeHull (range truncation)) := by
  intro compact
  exact problem_13_4_113_a.2
    ((closure_minimal (subset_inter subset_closure regularTruncations)
      compact.isClosed).trans inter_subset_right)
abbrev InterchangeWithoutRelativeCompactness := problem_13_4_113_b -- 318:43-47 | Compactness of the relative closure would force the missing code into it.

private def threshold (m n : ℕ) : Fin 2 := if m ≤ n then 1 else 0
private def thresholds := insert (fun _ : ℕ => (0 : Fin 2)) (range threshold)
local instance : MetricSpace (Fin 2) := TopologicalSpace.metrizableSpaceMetric (Fin 2)

theorem problem_13_4_115_compact :
    thresholds ⊆ PointwiseMaps ℕ (Fin 2) ∧ IsCompact (relativeHull thresholds) := by
  have limit : Tendsto threshold atTop (𝓝 (fun _ => 0)) := by
    apply tendsto_pi_nhds.mpr
    intro n
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop n).mono
      fun m large => by simp [threshold,not_le.mpr large])
  have members : thresholds ⊆ PointwiseMaps ℕ (Fin 2) := fun _ _ => continuous_of_discreteTopology
  have compact : IsCompact thresholds := limit.isCompact_insert_range
  exact ⟨members,by rw [relativeHull,compact.isClosed.closure_eq,
    inter_eq_self_of_subset_left members]; exact compact⟩
abbrev ThresholdFamilyRelativelyCompact := problem_13_4_115_compact -- 318:50-52 | On the noncompact discrete naturals the binary threshold rows and their zero limit form a compact family.
theorem problem_13_4_115 : ¬ Commutes thresholds := by
  intro interchange
  exact zero_ne_one (interchange threshold (fun m => Or.inr (mem_range_self m)) id
    (fun _ => 0) (fun _ => 1) 0 1
    (fun n => tendsto_const_nhds.congr' ((eventually_gt_atTop n).mono
      fun m large => by simp [threshold,not_le.mpr large]))
    (fun m => tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono
      fun n large => by simp [threshold,large])) tendsto_const_nhds tendsto_const_nhds)
abbrev NoncompactSourceBreaksInterchange := problem_13_4_115 -- 318:50-52 | Reversing the two limits of the threshold matrix changes zero to one.

end Wilansky.TopologyForAnalysis.Chapter13

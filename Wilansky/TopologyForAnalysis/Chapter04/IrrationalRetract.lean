import Wilansky.TopologyForAnalysis.Chapter04.Retractions
import Wilansky.TopologyForAnalysis.Chapter02.NaturalSpaces

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology TopologicalSpace Chapter01 Chapter02
variable {X : Type*} [MetricSpace X]

theorem clopenSelection [SecondCountableTopology X] (basis : ZeroDimensional X)
    {S : Set X} (closed : IsClosed S) (inhabited : S.Nonempty) : Retract S := by
  classical
  by_cases whole : S = univ
  · subst S; exact problem_4_2_24_b X
  obtain ⟨z,outside⟩ := (ne_univ_iff_exists_notMem S).1 whole
  have choice (x : ↥(Sᶜ)) : ∃ a : S, ∃ U : Set X, IsClopen U ∧ x.val ∈ U ∧
      ∀ y ∈ U, dist y a.val < 2 * Metric.infDist y S := by
    have positive : 0 < Metric.infDist x.val S := (Metric.infDist_pos_iff_notMem_closure inhabited).mp
      (by rw [closed.closure_eq]; exact x.property)
    obtain ⟨a,inside,small⟩ := (Metric.infDist_lt_iff inhabited).1
      (by linarith : Metric.infDist x.val S < 2 * Metric.infDist x.val S)
    let V := {y | dist y a < 2 * Metric.infDist y S}
    have opened : IsOpen V := isOpen_lt (problem_4_2_12_a a)
      (continuous_const.mul (problem_4_2_12_b S))
    obtain ⟨U,both,contains,smaller⟩ := clopenLocalTest.1 basis x.val V small opened
    exact ⟨⟨a,inside⟩,U,both,contains,fun _ member => smaller member⟩
  choose a U both contains bound using choice
  obtain ⟨T,countable,covers⟩ := isOpen_iUnion_countable U fun i => (both i).2
  have cover (x : X) (absent : x ∉ S) : ∃ i ∈ T, x ∈ U i := by
    have member : x ∈ ⋃ i ∈ T, U i := by
      rw [covers]
      exact mem_iUnion.2 ⟨⟨x,absent⟩,contains _⟩
    obtain ⟨i,atIndex⟩ := mem_iUnion.mp member
    obtain ⟨belongs,inside⟩ := mem_iUnion.mp atIndex
    exact ⟨i,belongs,inside⟩
  obtain ⟨i,belongs,_⟩ := cover z outside
  obtain ⟨enumerate,allIndices⟩ := countable.exists_eq_range (show T.Nonempty from ⟨i,belongs⟩)
  have hit (x : X) (absent : x ∉ S) : ∃ n, x ∈ U (enumerate n) := by
    obtain ⟨j,member,inside⟩ := cover x absent
    rw [allIndices] at member
    obtain ⟨n,rfl⟩ := member
    exact ⟨n,inside⟩
  let r := fun x : X => if h : x ∈ S then (⟨x,h⟩ : S) else a (enumerate (Nat.find (hit x h)))
  have fixes (x : X) (member : x ∈ S) : (r x).val = x := by simp [r,member]
  refine ⟨r,IsEmbedding.subtypeVal.continuous_iff.2 (continuous_iff_continuousAt.2 ?_),
    fun x => Subtype.ext (fixes x x.property)⟩
  intro x
  by_cases inside : x ∈ S
  · apply Metric.continuousAt_iff.2
    intro ε positive
    refine ⟨ε/3,by positivity,fun y small => ?_⟩
    change dist (r y).val (r x).val < ε
    rw [fixes x inside]
    by_cases member : y ∈ S
    · rw [fixes y member]; linarith
    · have close : dist y (r y).val < 2 * Metric.infDist y S := by
        simp only [r,dif_neg member]
        exact bound _ _ (Nat.find_spec (hit y member))
      linarith [dist_comm y (r y).val,dist_triangle (r y).val y x,
        Metric.infDist_le_dist_of_mem (x := y) inside]
  · let n := Nat.find (hit x inside)
    have before : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.range n, y ∉ U (enumerate k) := by
      apply (eventually_all_finset _).2
      intro k earlier
      exact (both (enumerate k)).1.isOpen_compl.mem_nhds
        (Nat.find_min (hit x inside) (Finset.mem_range.1 earlier))
    have locally : ∀ᶠ y in 𝓝 x, r y = r x := by
      filter_upwards [before,closed.isOpen_compl.mem_nhds inside,
        (both (enumerate n)).2.mem_nhds (Nat.find_spec (hit x inside))] with y avoids absent member
      have same : Nat.find (hit y absent) = n := le_antisymm (Nat.find_min' (hit y absent) member)
        (le_of_not_gt fun earlier =>
          avoids _ (Finset.mem_range.2 earlier) (Nat.find_spec (hit y absent)))
      simp only [r,dif_neg inside,dif_neg (show y ∉ S from absent),same,n]
    exact tendsto_const_nhds.congr' (locally.mono fun _ equal => congrArg Subtype.val equal.symm)

theorem problem_4_2_207 {S : Set IrrationalNumbers} (closed : IsClosed S)
    (inhabited : S.Nonempty) : Retract S := by
  refine clopenSelection (clopenLocalTest.2 ?_) closed inhabited
  intro x U member opened
  obtain ⟨ε,positive,inside⟩ := Metric.isOpen_iff.1 opened x member
  obtain ⟨a,lower,left⟩ := exists_rat_btwn (sub_lt_self x.val positive)
  obtain ⟨b,right,upper⟩ := exists_rat_btwn (lt_add_of_pos_right x.val positive)
  let V := (Subtype.val : IrrationalNumbers → ℝ) ⁻¹' Ioo (a:ℝ) b
  have equal : V = Subtype.val ⁻¹' Icc (a:ℝ) b := by
    ext y
    exact ⟨fun bounds => ⟨bounds.1.le,bounds.2.le⟩,fun bounds =>
      ⟨lt_of_le_of_ne bounds.1 (y.property.ne_rat a).symm,lt_of_le_of_ne bounds.2 (y.property.ne_rat b)⟩⟩
  refine ⟨V,⟨by rw [equal]; exact isClosed_Icc.preimage continuous_subtype_val,
    isOpen_Ioo.preimage continuous_subtype_val⟩,⟨left,right⟩,fun y belongs => inside ?_⟩
  change dist y.val x.val < ε
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith [belongs.1],by linarith [belongs.2]⟩
abbrev ClosedNonemptyIrrationalRetract := @problem_4_2_207

end Wilansky.TopologyForAnalysis.Chapter04

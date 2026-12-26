import Wilansky.TopologyForAnalysis.Chapter11.Remainders

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology Chapter04 Chapter08
variable {X : Type*} [TopologicalSpace X] [T35Space X]

private theorem smallSlices (bounded : Pseudocompact (X × X))
    {g : X × X → ℝ} (regular : Continuous g) (a : X) (vanishes : ∀ y, g (a,y) = 0)
    {ε : ℝ} (positive : 0 < ε) : ∀ᶠ x in 𝓝 a, ∀ y, g (x,y) ≤ ε := by
  classical
  by_contra failure
  let neighborhoods := {V : Set X // V ∈ 𝓝 a}
  have step (V : neighborhoods) :
      ∃ (W : neighborhoods) (U B : Set X), W.val ⊆ V.val ∧ U ⊆ V.val ∧
        IsOpen U ∧ IsOpen B ∧ U.Nonempty ∧ B.Nonempty ∧
        (∀ x ∈ U, ∀ y ∈ B, ε < g (x,y)) ∧
        (∀ x ∈ W.val, ∀ y ∈ B, g (x,y) < ε / 2) := by
    have near : V.val ∈ 𝓝 a := V.property
    have badInterior : ∃ z ∈ interior V.val, ∃ w, ε < g (z,w) := by
      by_contra! good
      exact failure (mem_of_superset (interior_mem_nhds.mpr near) good)
    obtain ⟨z,hz,w,above⟩ := badInterior
    obtain ⟨U,B,opened,center,openedB,centerB,large⟩ := mem_nhds_prod_iff'.mp
      ((isOpen_lt continuous_const regular).mem_nhds above)
    obtain ⟨W,C,around,base,openedC,centerC,small⟩ := mem_nhds_prod_iff'.mp
      ((isOpen_lt regular continuous_const).mem_nhds
        (show g (a,w) < ε / 2 by rw [vanishes]; exact half_pos positive))
    exact ⟨⟨W ∩ V.val,inter_mem (around.mem_nhds base) near⟩,U ∩ interior V.val,B ∩ C,
      inter_subset_right,inter_subset_right.trans interior_subset,opened.inter isOpen_interior,
      openedB.inter openedC,⟨z,center,hz⟩,⟨w,centerB,centerC⟩,
      fun _ hit _ belongs => large ⟨hit.1,belongs.1⟩,
      fun _ hit _ belongs => small ⟨hit.1,belongs.2⟩⟩
  choose shrink left right below inside openLeft openRight inhabitedLeft inhabitedRight high low
    using step
  let windows (n : ℕ) : neighborhoods := shrink^[n] ⟨univ,univ_mem⟩
  have next (n : ℕ) : windows (n+1) = shrink (windows n) := Function.iterate_succ_apply' _ _ _
  have nested : Antitone (fun n => (windows n).val) := antitone_nat_of_succ_le fun n => by
    rw [next]; exact below _
  let rectangles := fun n => left (windows n) ×ˢ right (windows n)
  refine Chapter10.finiteOpenSequence bounded (U := rectangles) ?_
    (fun _ => (openLeft _).prod (openRight _))
    (fun _ => (inhabitedLeft _).prod (inhabitedRight _))
  rintro ⟨x,y⟩
  by_cases small : g (x,y) < ε
  · refine ⟨{p | g p < ε},(isOpen_lt regular continuous_const).mem_nhds small,
      Set.Subsingleton.finite ?_⟩
    rintro i ⟨⟨s,t⟩,⟨hs,ht⟩,little⟩
    exact (not_lt_of_ge (high (windows i) s hs t ht).le little).elim
  obtain ⟨U,near,B,around,above⟩ := mem_nhds_prod_iff.mp
    ((isOpen_lt continuous_const regular).mem_nhds
      (show ε/2 < g (x,y) from (half_lt_self positive).trans_le (not_lt.mp small)))
  refine ⟨U ×ˢ B,prod_mem_nhds near around,Set.Subsingleton.finite ?_⟩
  have impossible {i j : ℕ} (earlier : i < j) (first : (rectangles i ∩ U ×ˢ B).Nonempty)
      (last : (rectangles j ∩ U ×ˢ B).Nonempty) : False := by
    obtain ⟨⟨_,t⟩,⟨_,ht⟩,_,bt⟩ := first
    obtain ⟨⟨s,_⟩,⟨hs,_⟩,us,_⟩ := last
    have hit : s ∈ (windows (i+1)).val := nested earlier (inside _ hs)
    rw [next] at hit
    exact (low _ _ hit _ ht).not_ge (show ε/2 < g (s,t) from above ⟨us,bt⟩).le
  intro i hi j hj
  exact le_antisymm (le_of_not_gt fun lt => impossible lt hj hi)
    (le_of_not_gt fun lt => impossible lt hi hj)

private theorem productExtensions (single : Pseudocompact X) (square : Pseudocompact (X × X)) :
    CStarEmbedded (productMap (X := X) (Y := X)) := by
  intro f bounds
  let slice (x : X) : C(X,ℝ) := ⟨fun y => f (x,y),
    f.continuous.comp (continuous_const.prodMk continuous_id)⟩
  choose extend agrees using fun x => problem_8_3_1 (slice x) (single _)
  let rows := fun x => BoundedContinuousFunction.mkOfCompact (extend x)
  have regular : Continuous rows := by
    apply continuous_iff_continuousAt.mpr
    intro a
    apply Metric.tendsto_nhds.mpr
    intro ε positive
    let g := fun p : X × X => dist (f p) (f (a,p.2))
    have continuous : Continuous g :=
      f.continuous.dist (f.continuous.comp (continuous_const.prodMk continuous_snd))
    filter_upwards [smallSlices square continuous a (fun _ => dist_self _) (half_pos positive)]
      with x bound
    apply lt_of_le_of_lt _ (half_lt_self positive)
    apply (BoundedContinuousFunction.dist_le (half_pos positive).le).mpr
    intro z
    refine etaDense.induction_on z (isClosed_le ((extend x).continuous.dist
      (extend a).continuous) continuous_const) (fun y => ?_)
    change dist (extend x (eta y)) (extend a (eta y)) ≤ ε / 2
    rw [show extend x (eta y) = slice x y from congrFun (agrees x) y,
      show extend a (eta y) = slice a y from congrFun (agrees a) y]
    exact bound y
  let record : C(X,range rows) := ⟨fun x => ⟨rows x,mem_range_self x⟩,regular.subtype_mk _⟩
  have all : Function.Surjective record := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  haveI := problem_8_6_115_b (problem_8_6_116 _) (problem_4_2_104 single record.continuous all)
  obtain ⟨F,agreesOnRows⟩ := lemma_8_3_2 record
  let evaluation := fun p : Beta X × Beta X => (F p.1).val p.2
  have continuous : Continuous evaluation :=
    (continuous_subtype_val.comp (F.continuous.comp continuous_fst)).eval continuous_snd
  refine ⟨⟨evaluation,continuous⟩,funext fun p => ?_⟩
  change (F (eta p.1)).val (eta p.2) = f p
  rw [show F (eta p.1) = record p.1 from congrFun agreesOnRows p.1]
  exact congrFun (agrees p.1) p.2

private def allFinite (bounded : Pseudocompact X) : ↥(Upsilon X) ≃ₜ Beta X :=
  (Homeomorph.setCongr (problem_8_6_1.mpr bounded)).trans (Homeomorph.Set.univ _)

theorem problem_11_4_123 (bounded : Pseudocompact X) :
    Nonempty (↥(Upsilon (X × X)) ≃ₜ ↥(Upsilon X) × ↥(Upsilon X)) ↔
      Pseudocompact (X × X) := by
  constructor
  · rintro ⟨h⟩
    haveI := compactUpsilon.mpr bounded
    exact compactUpsilon.mp h.symm.compactSpace
  · intro square
    obtain ⟨h,_⟩ := problem_8_5_106.mpr (productExtensions bounded square)
    let factor := (allFinite bounded).symm
    exact ⟨((allFinite square).trans h).trans (factor.prodCongr factor)⟩
abbrev PseudocompactSquareRealcompactificationCriterion := @problem_11_4_123 -- 247:17-22 BoundedContinuousFunction.dist_le
end Wilansky.TopologyForAnalysis.Chapter11

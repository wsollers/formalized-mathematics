import Zorich.MathematicalAnalysis1.Chapter07.Global
import Zorich.MathematicalAnalysis2.Chapter09.SineCurve

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric
open Zorich.MathematicalAnalysis1.Chapter07

-- PDF 37:34–38. Retain the pairwise convention from Volume I,
-- including the empty set. Parametrize the path on [0,1].
theorem p037_l34 {X : Type*} [TopologicalSpace X] (E : Set X) :
    definition_7_2_9 E ↔ ∀ a ∈ E, ∀ b ∈ E, ∃ u : ℝ → X,
      ContinuousOn u (Icc 0 1) ∧ u 0 = a ∧ u 1 = b ∧ MapsTo u (Icc 0 1) E :=
  ⟨fun paths a ha b hb => p443_l41.mp (paths a ha b hb),
    fun paths a ha b hb => p443_l41.mpr (paths a ha b hb)⟩

-- PDF 37:39. A path between the two sides would separate [0,1].
theorem exercise_9_4_5_a {X : Type*} [TopologicalSpace X] {E : Set X}
    (paths : definition_7_2_9 E) : definition_9_4_2 E := by
  rw [connected_iff_preconnected]
  rintro U V first second cover ⟨a,ha,inU⟩ ⟨b,hb,inV⟩
  obtain ⟨u,continuous,start,finish,inside⟩ := (p037_l34 E).mp paths a ha b hb
  have interval : definition_9_4_2 (Icc (0:ℝ) 1) := p036_l37 ordConnected_Icc
  have connected := ((connected_iff_preconnected _).mp interval).image u continuous
  obtain ⟨p,hp,both⟩ := connected U V first second (inside.image_subset.trans cover)
    ⟨a,⟨0,left_mem_Icc.mpr zero_le_one,start⟩,inU⟩
    ⟨b,⟨1,right_mem_Icc.mpr zero_le_one,finish⟩,inV⟩
  exact ⟨p,inside.image_subset hp,both⟩

namespace SineCurve

-- PDF 37:40–41. At the last nonpositive first coordinate the
-- second coordinate is continuous, so it avoids some height on
-- a short right-hand interval. The projection argument forbids this.
lemma noPath : ¬ JoinedIn curve (0,0) (graph 1) := by
  intro path
  obtain ⟨u,continuous,start,finish,inside⟩ := p443_l41.mp path
  let K := Icc (0:ℝ) 1 ∩ (fun t => (u t).1) ⁻¹' Iic 0
  have closed : IsClosed K :=
    continuous.fst.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have bounded : BddAbove K := ⟨1,fun _ h => h.1.2⟩
  have first : 0 ∈ K := ⟨left_mem_Icc.mpr zero_le_one,by simp [start]⟩
  let a := sSup K
  have last : a ∈ K := closed.csSup_mem ⟨0,first⟩ bounded
  have before : a < 1 := lt_of_le_of_ne last.1.2 (by
    intro atEnd
    have h : (u a).1 ≤ 0 := last.2
    norm_num [atEnd,finish,graph] at h)
  obtain ⟨y,height,different⟩ :
      ∃ y ∈ Icc (-1:ℝ) 1, y ≠ (u a).2 := by
    by_cases zero : (u a).2 = 0
    · exact ⟨1,by norm_num,by simp [zero]⟩
    exact ⟨0,by norm_num,Ne.symm zero⟩
  obtain ⟨δ,positive,small⟩ := Metric.continuousWithinAt_iff.mp (continuous.snd a last.1)
    _ (dist_pos.mpr different)
  obtain ⟨b,later,earlier⟩ := exists_between (lt_min before (lt_add_of_pos_right a positive))
  have sub : Icc a b ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc last.1.1 (earlier.trans_le (min_le_left _ _)).le
  have right : 0 < (u b).1 := by
    by_contra! nonpositive
    exact later.not_ge (le_csSup bounded ⟨sub (right_mem_Icc.mpr later.le),nonpositive⟩)
  have imageConnected : definition_9_4_2 (u '' Icc a b) :=
    (connected_iff_preconnected _).mpr
      (((connected_iff_preconnected _).mp (p036_l37 ordConnected_Icc)).image u
        (continuous.mono sub))
  obtain ⟨_,⟨s,hs,rfl⟩,eqn⟩ := allHeights (image_subset_iff.mpr (fun s h => inside (sub h)))
    imageConnected (mem_image_of_mem _ (left_mem_Icc.mpr later.le)) last.2
    (mem_image_of_mem _ (right_mem_Icc.mpr later.le)) right height
  have near : dist s a < δ := by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2,earlier.trans_le (min_le_right _ _)]
  have contradiction : dist (u s).2 (u a).2 < dist y (u a).2 := small (sub hs) near
  rw [eqn] at contradiction
  exact lt_irrefl _ contradiction

end SineCurve

-- Place the same curve in the first two coordinates in every
-- dimension greater than one. Projection recovers any proposed path.
theorem exercise_9_4_5_b {n : ℕ} (dimension : 1 < n) :
    ∃ E : Set (Point n), definition_9_4_2 E ∧ ¬ definition_7_2_9 E := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,dimension⟩
  have distinct : j ≠ i := by intro h; have e := congrArg Fin.val h; exact one_ne_zero e
  let insertPlane := fun p : ℝ × ℝ => WithLp.toLp 2 fun k : Fin n =>
    if k = i then p.1 else if k = j then p.2 else (0:ℝ)
  let project := fun x : Point n => (x i,x j)
  have continuous : Continuous insertPlane := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    apply continuous_pi
    intro k
    by_cases first : k = i
    · simp [first,continuous_fst]
    by_cases second : k = j
    · simp [second,distinct,continuous_snd]
    simp [first,second,continuous_const]
  have projectContinuous : Continuous project :=
    (PiLp.continuous_apply _ _ i).prodMk (PiLp.continuous_apply _ _ j)
  have inverse (p : ℝ × ℝ) : project (insertPlane p) = p := by
    simp [project,insertPlane,distinct]
  refine ⟨insertPlane '' SineCurve.curve,(connected_iff_preconnected _).mpr
    (((connected_iff_preconnected _).mp SineCurve.connected).image _ continuous.continuousOn),?_⟩
  intro paths
  have path := paths _ (mem_image_of_mem _ SineCurve.origin)
    _ (mem_image_of_mem _ (SineCurve.rightPoint one_pos))
  have projected := path.map projectContinuous
  rw [inverse,inverse] at projected
  apply SineCurve.noPath
  apply projected.mono
  rintro _ ⟨_,⟨p,member,rfl⟩,rfl⟩
  rwa [inverse]

-- PDF 37:42. Paths along line segments in small balls show that
-- both the reachable set and its relative complement are open.
theorem exercise_9_4_5_c {n : ℕ} {E : Set (Point n)}
    (connected : definition_9_4_2 E) (opened : IsOpen E) : definition_7_2_9 E := by
  intro a ha b hb
  let U := {x ∈ E | JoinedIn E a x}
  let V := {x ∈ E | ¬ JoinedIn E a x}
  have localPaths (x) (hx : x ∈ E) :
      ∃ r > 0, ∀ y ∈ ball x r, y ∈ E ∧ JoinedIn E x y := by
    obtain ⟨r,positive,sub⟩ := Metric.isOpen_iff.mp opened x hx
    have paths := (example_7_2_10 x positive).2
    exact ⟨r,positive,fun y member =>
      ⟨sub member,(paths x (mem_ball_self positive) y member).mono sub⟩⟩
  have first : IsOpen U := by
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r,positive,join⟩ := localPaths x hx.1
    exact ⟨r,positive,fun y near => ⟨(join y near).1,hx.2.trans (join y near).2⟩⟩
  have second : IsOpen V := by
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r,positive,join⟩ := localPaths x hx.1
    exact ⟨r,positive,fun y near => ⟨(join y near).1,
      fun path => hx.2 (path.trans (join y near).2.symm)⟩⟩
  have cover : E ⊆ U ∪ V := fun x member =>
    (em (JoinedIn E a x)).imp (fun h => ⟨member,h⟩) (fun h => ⟨member,h⟩)
  by_contra missed
  obtain ⟨x,_,reachable,unreachable⟩ := (connected_iff_preconnected _).mp connected
    U V first second cover ⟨a,ha,ha,JoinedIn.refl ha⟩ ⟨b,hb,hb,missed⟩
  exact unreachable.2 reachable.2

abbrev PairwisePathConvention := @p037_l34
abbrev PathsImplyConnectedness := @exercise_9_4_5_a
abbrev ConnectedWithoutPaths := @exercise_9_4_5_b
abbrev OpenConnectedSetsHavePaths := @exercise_9_4_5_c

end
end Zorich.MathematicalAnalysis2.Chapter09

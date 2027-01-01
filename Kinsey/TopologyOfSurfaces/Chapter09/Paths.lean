import Kinsey.TopologyOfSurfaces.Chapter09.Homotopies
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter09
open unitInterval
noncomputable section

variable {X : Type} [TopologicalSpace X] {x y z w : X}

abbrev definition_9_6 (x y : X) := Path x y
abbrev OrientedPath := @definition_9_6

theorem figure_9_8 (p : Path x y) : Continuous p ∧ p 0 = x ∧ p 1 = y :=
  ⟨p.continuous,p.source,p.target⟩
abbrev DirectedTrace := @figure_9_8

abbrev definition_9_7 (p q : Path x y) := p.Homotopic q
abbrev HomotopicWithFixedEnds := @definition_9_7

theorem figure_9_9 {p q : Path x y} (F : p.Homotopy q) :
    Continuous F ∧ F.eval 0 = p ∧ F.eval 1 = q ∧
      ∀ t, F (t,0) = x ∧ F (t,1) = y :=
  ⟨F.toHomotopy.continuous,F.eval_zero,F.eval_one,fun t => ⟨F.source t,F.target t⟩⟩
abbrev FourSidesOfPathHomotopy := @figure_9_9

theorem figure_9_10 {p q r : Path x y} (F : p.Homotopy q) (G : q.Homotopy r) :
    Continuous (F.trans G) ∧ (∀ t, F.trans G (t,0) = x ∧ F.trans G (t,1) = y) ∧
      (∀ s, F (1,s) = G (0,s)) ∧
      ∀ s, F.trans G (⟨1/2,by constructor <;> norm_num⟩,s) = q s := by
  refine ⟨(F.trans G).toHomotopy.continuous,
    fun t => ⟨(F.trans G).source t,(F.trans G).target t⟩,fun s => ?_,fun s => ?_⟩
  · exact (F.toHomotopy.apply_one s).trans (G.toHomotopy.apply_zero s).symm
  · rw [Path.Homotopy.trans_apply]
    simp only [le_refl,dif_pos]
    have e : (⟨2 * (1/2 : ℝ),by constructor <;> norm_num⟩ : I) = 1 := Subtype.ext (by norm_num)
    rw [e]
    exact F.toHomotopy.apply_one s
abbrev StackHomotopiesAtHalfTime := @figure_9_10

theorem exercise_9_7_refl (p : Path x y) : p.Homotopic p := ⟨.refl p⟩
abbrev ConstantInTime := @exercise_9_7_refl

theorem exercise_9_7_symm {p q : Path x y} (h : p.Homotopic q) : q.Homotopic p := by
  obtain ⟨F⟩ := h
  exact ⟨F.symm⟩
abbrev ReverseTime := @exercise_9_7_symm

theorem theorem_9_8 (x y : X) : Equivalence (definition_9_7 (x := x) (y := y)) :=
  ⟨exercise_9_7_refl,fun h => exercise_9_7_symm h,
    fun ⟨F⟩ ⟨G⟩ => ⟨Path.Homotopy.trans F G⟩⟩
abbrev PathHomotopyEquivalence := @theorem_9_8

abbrev definition_9_9 (p : Path x y) (q : Path y z) := p.trans q
abbrev Concatenate := @definition_9_9

theorem figure_9_11 (p : Path x y) (q : Path y z) :
    Continuous (p.trans q) ∧ ∀ s : I,
    (s.val ≤ 1/2 → p.trans q s = p.extend (2*s.val)) ∧
    (1/2 ≤ s.val → p.trans q s = q.extend (2*s.val-1)) := by
  refine ⟨(p.trans q).continuous,fun s => ?_⟩
  rw [← (p.trans q).extend_extends' s]
  exact ⟨Path.extend_trans_of_le_half p q,Path.extend_trans_of_half_le p q⟩
abbrev BothHalvesIncludingJunction := @figure_9_11

theorem p198_l21 :
    ∃ p : Path (0 : I) 1, ∃ q : Path (1 : I) 1, p 1 = q 0 ∧ q 1 ≠ p 0 := by
  let p : Path (0 : I) 1 := ⟨ContinuousMap.id I,rfl,rfl⟩
  exact ⟨p,.refl _,rfl,one_ne_zero⟩
abbrev ReverseOrderNeedNotCompose := p198_l21

theorem p199_l02_counterexample :
    ∃ p : Path (0 : I) 1, ∃ q : Path (1 : I) 1,
      p 1 = q 0 ∧ p.Homotopic p ∧ q.Homotopic q ∧
      ∀ G : q.Homotopy q, ∀ t, G (t,0) ≠ p 0 := by
  let p : Path (0 : I) 1 := ⟨ContinuousMap.id I,rfl,rfl⟩
  let q := Path.refl (1 : I)
  refine ⟨p,q,p.target.trans q.source.symm,.refl _,.refl _,fun G t => ?_⟩
  rw [G.source,p.source]
  exact one_ne_zero
abbrev SecondPathNeedNotStartAtFirstSource := p199_l02_counterexample

theorem theorem_9_10 {p p' : Path x y} {q q' : Path y z}
    (hp : p.Homotopic p') (hq : q.Homotopic q') :
    (p.trans q).Homotopic (p'.trans q') := hp.hcomp hq
abbrev ProductIndependentOfRepresentatives := @theorem_9_10

theorem figure_9_12 {p p' : Path x y} {q q' : Path y z}
    -- `q` and `q'` run from `y` to `z` because of Errata Kinsey-015
    (F : p.Homotopy p') (G : q.Homotopy q') (t : I) :
    (F.hcomp G).eval t = (F.eval t).trans (G.eval t) ∧
      F.hcomp G (t,⟨1/2,by constructor <;> norm_num⟩) = y :=
  ⟨by ext; rfl,F.hcomp_half G t⟩
abbrev JoinAtEveryTime := @figure_9_12

abbrev p200_l06 (x : X) := Path.refl x
abbrev StationaryPath := @p200_l06

theorem p200_l10 (x y : X) :
    (Path.refl x).toContinuousMap = (Path.refl y).toContinuousMap ↔ x = y :=
  ⟨fun h => DFunLike.congr_fun h 0,fun h => by rw [h]⟩
abbrev DistinctObjectsDistinctUnits := @p200_l10

theorem exercise_9_9_left (p : Path x y) : ((Path.refl x).trans p).Homotopic p :=
  Path.Homotopic.refl_trans p
abbrev InitialPause := @exercise_9_9_left

theorem exercise_9_9_right (p : Path x y) : (p.trans (Path.refl y)).Homotopic p :=
  Path.Homotopic.trans_refl p
abbrev FinalPause := @exercise_9_9_right

abbrev p200_l11 (p : Path x y) := p.symm
abbrev TraverseBackwards := @p200_l11

theorem p200_l12 (p : Path x y) :
    (∀ t : I, p.symm t = p (unitInterval.symm t)) ∧ p.symm 0 = p 1 ∧ p.symm 1 = p 0 :=
  ⟨fun _ => rfl,p.symm.source.trans p.target.symm,p.symm.target.trans p.source.symm⟩
abbrev ReverseExchangesEnds := @p200_l12

theorem exercise_9_10_out (p : Path x y) : (p.trans p.symm).Homotopic (Path.refl x) :=
  Path.Homotopic.trans_symm p
abbrev CancelOutAndBack := @exercise_9_10_out

theorem exercise_9_10_back (p : Path x y) : (p.symm.trans p).Homotopic (Path.refl y) :=
  Path.Homotopic.symm_trans p
abbrev CancelBackAndOut := @exercise_9_10_back

end
end Kinsey.TopologyOfSurfaces.Chapter09

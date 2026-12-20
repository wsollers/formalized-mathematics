import Trench.IntroductionToRealAnalysis.Chapter07.Elementary
import Trench.IntroductionToRealAnalysis.Chapter07.Substitution
import Trench.IntroductionToRealAnalysis.Chapter07.Samples

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Set Matrix
open scoped Classical Matrix
variable {ι : Type} [Fintype ι] {a b : X ι} {s t : Set (X ι)}
  {g : X ι → X ι} {f : X ι → ℝ}

theorem p500_l159 [DecidableEq ι] (A : Matrix ι ι ℝ) (e : A.det ≠ 0) :
    ∃ L : List (Matrix ι ι ℝ), (∀ B ∈ L, p498_l47 B) ∧
      ∀ x, A *ᵥ x = L.foldr (fun B y => B *ᵥ y) x := by
  obtain ⟨L,k,w⟩ := lemma_7_3_6 A e
  refine ⟨L,k,fun x => ?_⟩
  rw [← w]
  clear w k e
  induction L with
  | nil => simp
  | cons B L ih =>
    rw [List.prod_cons,← mulVec_mulVec,ih]
    rfl

lemma chart.restrict (h : chart g s) (k : t ⊆ s) : chart g t := by
  obtain ⟨u,o,m,d,i,w⟩ := h
  exact ⟨u,o,k.trans m,d,i,w⟩

theorem p504_l15 (h : chart g s) {y : X ι} (p : y ∈ g '' s) : ∃! x, x ∈ s ∧ g x = y := by
  obtain ⟨_,_,k,_,i,_⟩ := h
  obtain ⟨x,hx,rfl⟩ := p
  exact ⟨x,⟨hx,rfl⟩,fun _ q => i (k q.1) (k hx) q.2⟩

lemma mappedBox (h : chart g (Icc a b)) (v : ContinuousOn f (g '' Icc a b)) :
    Riemann (Icc a b) (fun x => f (g x)*|Jac g x|) ∧
    RegionInt (g '' Icc a b) f = RInt (Icc a b) (fun x => f (g x)*|Jac g x|) := by
  have j := fromBoundary isCompact_Icc.isBounded (boxNull a b)
  obtain ⟨_,r,w⟩ := theorem_7_3_8 isCompact_Icc j h v
  obtain ⟨u,m⟩ := p125_l10 r Subset.rfl
  obtain ⟨k,e⟩ := p096_l60 u (g := fun x => f (g x)*|Jac g x|)
    (fun _ hx => (indicator_of_mem hx (fun x => f (g x)*|Jac g x|)).symm)
  exact ⟨k,w.trans (m.trans e.symm)⟩

theorem p504_l34 (h : chart g (Icc a b)) (v : ContinuousOn f (g '' Icc a b)) (P : Grid ι) :
    RegionInt (g '' Icc a b) f = ∑ d, RegionInt (g '' Block (Icc a b) P d) f := by
  obtain ⟨r,w⟩ := mappedBox h v
  rw [w,(exercise_7_1_28_a r P).2]
  apply Finset.sum_congr rfl
  intro d _
  obtain ⟨l,u,q,_⟩ := p092_l45 a b P d
  have k : Icc l u ⊆ Icc a b := by rw [← q]; exact fun x hx => hx.1
  rw [q]
  exact (mappedBox (h.restrict k) (v.mono (image_mono k))).2.symm

theorem p504_l45 (p : a ≤ b) (h : chart g (Icc a b)) (v : ContinuousOn f (g '' Icc a b)) :
    ∃ x ∈ g '' Icc a b, RegionInt (g '' Icc a b) f = f x * Lebl.BasicAnalysis2.Chapter10.Content (g '' Icc a b) := by
  obtain ⟨r,e⟩ := mappedBox h (f := fun _ => 1) continuousOn_const
  simp only [one_mul] at r e
  rw [(mappedBox h v).2]
  obtain ⟨_,_,k,d,_,_⟩ := h
  have u := v.comp (d.continuousOn.mono k) (mapsTo_image g (Icc a b))
  obtain ⟨x,hx,m⟩ := theorem_7_1_28 p u r (fun _ _ => abs_nonneg _)
  exact ⟨g x,mem_image_of_mem _ hx,m.trans (congrArg (f (g x) * ·) e.symm)⟩

theorem p505_l23 (c : IsCompact s) (j : Jordan s) (A : X ι ≃L[ℝ] X ι) (u v : X ι) :
    let G := fun z => v + A (z-u)
    Jordan (G '' s) ∧ Lebl.BasicAnalysis2.Chapter10.Content (G '' s) = |A.toLinearEquiv.toLinearMap.det| * Lebl.BasicAnalysis2.Chapter10.Content s := by
  intro G
  have b : ∀ x, Jac G x = A.toLinearEquiv.toLinearMap.det := by
    intro x
    have p : HasFDerivAt G A.toContinuousLinearMap x := by
      simpa [G,map_sub,add_sub_assoc] using
        ((A.toContinuousLinearMap.hasFDerivAt (x := x)).sub_const (A u)).const_add v
    rw [Jac,p134_l65,p.fderiv]; rfl
  have h : chart G s := by
    refine ⟨univ,isOpen_univ,subset_univ _,by unfold G; fun_prop,?_,?_⟩
    · intro x _ y _ e
      have z : x-u = y-u := A.injective (add_left_cancel e)
      simpa using congrArg (· + u) z
    intro x _
    rw [b]
    exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  have m := (theorem_7_3_5 c j h).2
  have z := (theorem_7_3_8 (f := fun _ => 1) c j h continuousOn_const).2.2
  simp only [b,one_mul] at z
  have r := (theorem_7_1_24 (f := fun _ => 1) j |A.toLinearEquiv.toLinearMap.det|).2
  simp only [mul_one] at r
  exact ⟨m,z.trans r⟩

theorem p506_l38 [Nonempty ι] (c : IsCompact s) (j : Jordan s) (h : chart g s)
    (v : ContinuousOn f (g '' s)) (z : Lebl.BasicAnalysis2.Chapter10.Content s = 0) :
    Lebl.BasicAnalysis2.Chapter10.Content (g '' s) = 0 ∧ RegionInt (g '' s) f = 0 ∧
    RegionInt s (fun x => f (g x)*|Jac g x|) = 0 := by
  have a := (theorem_7_3_8 c j h v).2.2
  obtain ⟨u,_,k,d,_,_⟩ := h
  have m := lemma_7_3_4 c.isClosed (exercise_7_3_2.mpr ⟨j,z⟩) k d
  have b := c.image_of_continuousOn (d.continuousOn.mono k)
  have e := (exercise_7_1_18_a b.isBounded (theorem_10_1_15 b v).2.1 m
    (fun x hx => (hx.2 hx.1).elim)).2
  exact ⟨(exercise_7_3_2.mp m).2,e,a.symm.trans e⟩

theorem p508_l06 (h : chart g (Icc a b)) (P : Grid ι) :
    Lebl.BasicAnalysis2.Chapter10.Content (g '' Icc a b) = ∑ d, Lebl.BasicAnalysis2.Chapter10.Content (g '' Block (Icc a b) P d) :=
  p504_l34 h (f := fun _ => 1) continuousOn_const P

abbrev ComposeElementaryMaps := @p500_l159 -- 500:159-168
abbrev UniquePreimageInChart := @p504_l15 -- 504:15-16
abbrev AddIntegralsOverMappedCells := @p504_l34 -- 504:22-44
abbrev MeanPointOnCurvedCell := @p504_l45 -- 504:45-505:11
abbrev TranslatedLinearImageContent := @p505_l23 -- 505:22-55
abbrev VanishingBothSidesOnNullDomain := @p506_l38 -- 506:35-40
abbrev ContentOfPartitionImage := @p508_l06 -- 508:4-11
end Trench.IntroductionToRealAnalysis.Chapter07

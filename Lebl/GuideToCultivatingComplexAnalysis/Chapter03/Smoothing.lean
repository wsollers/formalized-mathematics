import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Changes
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Order.Monotone.Union

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Set Filter
open scoped Topology
variable {a b : ℝ} {γ v : ℝ → ℂ}

theorem p052_l25 (h : a < b) (c : ContinuousOn γ (Icc a b)) (k : ContinuousOn v (Icc a b))
    (D : ∀ x ∈ Ioo a b, HasDerivAt γ (v x) x) :
    ∀ x ∈ Icc a b, HasDerivWithinAt γ (v x) (Icc a b) x := by
  have d : DifferentiableOn ℝ γ (Ioo a b) :=
    fun x hx => (D x hx).differentiableAt.differentiableWithinAt
  intro x hx
  rcases hx.1.eq_or_lt with e|l
  · subst x
    have q : Tendsto v (𝓝[>] a) (𝓝 (v a)) :=
      (k a (left_mem_Icc.mpr h.le)).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT h) Ioo_subset_Icc_self))
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv d
      ((c a (left_mem_Icc.mpr h.le)).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT h)
      (q.congr' ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h)).mono fun y hy => (D y hy).deriv.symm))).mono
        Icc_subset_Ici_self
  rcases hx.2.eq_or_lt with e|u
  · subst x
    have q : Tendsto v (𝓝[<] b) (𝓝 (v b)) :=
      (k b (right_mem_Icc.mpr h.le)).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT h) Ioo_subset_Icc_self))
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv d
      ((c b (right_mem_Icc.mpr h.le)).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT h)
      (q.congr' ((eventually_mem_set.mpr (Ioo_mem_nhdsLT h)).mono fun y hy => (D y hy).deriv.symm))).mono
        Icc_subset_Iic_self
  exact (D _ ⟨l,u⟩).hasDerivWithinAt
abbrev ClosedPieceVelocities := @p052_l25

def eased (a b t : ℝ) := a + (t-a)^2 * (3*(b-a)-2*(t-a))/(b-a)^2
def speed (a b t : ℝ) := 6*(t-a)*(b-t)/(b-a)^2

lemma easedD (t : ℝ) : HasDerivAt (eased a b) (speed a b t) t := by
  have h := (hasDerivAt_id' t).sub_const a
  apply ((((h.fun_pow 2).fun_mul ((h.const_mul 2).const_sub (3*(b-a)))).div_const
    ((b-a)^2)).const_add a).congr_deriv
  unfold speed
  ring

private lemma smoothPieces (h : Pieces true γ a b) :
    ∃ (u : ℝ → ℝ) (w : ℝ → ℂ), ContinuousOn u (Icc a b) ∧ StrictMonoOn u (Icc a b) ∧
      u a = a ∧ u b = b ∧ w a = 0 ∧ w b = 0 ∧ ContinuousOn w (Icc a b) ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt (γ ∘ u) (w x) (Icc a b) x := by
  induction h with
  | @arc a b lt v c k D =>
    have L : eased a b a = a := by simp [eased]
    have R : eased a b b = b := by
      have j := (sub_pos.mpr lt).ne'
      unfold eased; field_simp; ring
    have C : ContinuousOn (eased a b) (Icc a b) := by unfold eased; fun_prop
    have M : StrictMonoOn (eased a b) (Icc a b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) C ?_
      rw [interior_Icc]
      intro x hx
      rw [(easedD _).deriv,speed]
      exact div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx.1)) (sub_pos.mpr hx.2))
        (pow_pos (sub_pos.mpr lt) _)
    have U : MapsTo (eased a b) (Icc a b) (Icc a b) := by
      apply mapsTo_iff_image_subset.mpr
      rw [C.image_Icc_of_monotoneOn lt.le M.monotoneOn,L,R]
    refine ⟨eased a b,fun t => speed a b t • v (eased a b t),C,M,L,R,
      by simp [speed],by simp [speed],?_,fun t ht => ?_⟩
    · exact (show ContinuousOn (speed a b) (Icc a b) by unfold speed; fun_prop).smul (k.comp C U)
    exact (p052_l25 lt c k D _ (U ht)).scomp t (easedD t).hasDerivWithinAt U
  | @join a b c p q L R =>
    obtain ⟨u,v,C,M,A,B,I,J,V,D⟩ := L
    obtain ⟨s,t,K,N,E,F,G,H,T,Y⟩ := R
    let g := fun x => if x ≤ b then u x else s x
    let w := fun x => if x ≤ b then v x else t x
    have m : EqOn g u (Icc a b) := fun x hx => if_pos hx.2
    have n : EqOn g s (Icc b c) := by
      intro x hx
      rcases hx.1.eq_or_lt with rfl|j
      · simp [g,B,E]
      exact if_neg j.not_ge
    have l : EqOn w v (Icc a b) := fun x hx => if_pos hx.2
    have r : EqOn w t (Icc b c) := by
      intro x hx
      rcases hx.1.eq_or_lt with rfl|j
      · simp [w,J,G]
      exact if_neg j.not_ge
    have dl (x) (hx : x ∈ Icc a b) : HasDerivWithinAt (γ ∘ g) (w x) (Icc a b) x := by
      rw [l hx]
      exact (D _ hx).congr_of_mem (fun _ hy => congrArg γ (m hy)) hx
    have dr (x) (hx : x ∈ Icc b c) : HasDerivWithinAt (γ ∘ g) (w x) (Icc b c) x := by
      rw [r hx]
      exact (Y _ hx).congr_of_mem (fun _ hy => congrArg γ (n hy)) hx
    have pa := left_mem_Icc.mpr p.lt.le
    have qc := right_mem_Icc.mpr q.lt.le
    have left : StrictMonoOn g (Icc a b) := fun _ hx _ hy e => by
      rw [m hx,m hy]; exact M hx hy e
    have right : StrictMonoOn g (Icc b c) := fun _ hx _ hy e => by
      rw [n hx,n hy]; exact N hx hy e
    have j := Icc_union_Icc_eq_Icc p.lt.le q.lt.le
    refine ⟨g,w,?_,?_,(m pa).trans A,(n qc).trans F,(l pa).trans I,(r qc).trans H,?_,?_⟩
    · rw [← j]; exact (C.congr m).union_of_isClosed (K.congr n) isClosed_Icc isClosed_Icc
    · rw [← j]; exact left.union right (isGreatest_Icc p.lt.le) (isLeast_Icc q.lt.le)
    · rw [← j]; exact (V.congr l).union_of_isClosed (T.congr r) isClosed_Icc isClosed_Icc
    intro x hx
    rcases lt_trichotomy x b with e|e|e
    · exact (dl _ ⟨hx.1,e.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds e))) fun _ h => ⟨h.1.1,h.2.le⟩)
    · subst x; rw [← j]
      exact (dl _ (right_mem_Icc.mpr p.lt.le)).union (dr _ (left_mem_Icc.mpr q.lt.le))
    exact (dr _ ⟨e.le,hx.2⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds e))) fun _ h => ⟨h.2.le,h.1.2⟩)

theorem exercise_3_1_7 (h : RegularPath γ a b) :
    ∃ u : ℝ → ℝ, ContinuousOn u (Icc a b) ∧ StrictMonoOn u (Icc a b) ∧
      u '' Icc a b = Icc a b ∧ ContDiffOn ℝ 1 (γ ∘ u) (Icc a b) ∧
      derivWithin (γ ∘ u) (Icc a b) a = 0 ∧ derivWithin (γ ∘ u) (Icc a b) b = 0 := by
  obtain ⟨u,v,C,M,A,B,L,R,V,D⟩ := smoothPieces h
  have t := Pieces.lt h
  have U := uniqueDiffOn_Icc t
  have e : EqOn (derivWithin (γ ∘ u) (Icc a b)) v (Icc a b) :=
    fun x hx => (D x hx).derivWithin (U x hx)
  exact ⟨u,C,M,by rw [C.image_Icc_of_monotoneOn t.le M.monotoneOn,A,B],
    (contDiffOn_one_iff_derivWithin U).mpr
      ⟨fun _ hx => (D _ hx).differentiableWithinAt,V.congr e⟩,
    (e (left_mem_Icc.mpr t.le)).trans L,(e (right_mem_Icc.mpr t.le)).trans R⟩
abbrev SmoothAtCorners := @exercise_3_1_7

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03

import Mathlib.Algebra.BigOperators.Pi
import Tao.Analysis1.Chapter11.IntegralLaws

/-! PDFs 164–166. All functions integrated on the line in the
finite-cover argument vanish off a common bounded closed interval.
Use the Riemann integral of Analysis I on any such interval. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set Tao.Analysis1.Chapter11
open scoped Classical

variable {J : Type} {L U a b : ℝ}

theorem p164_l27 (hab : a ≤ b) (hL : L ≤ a) (hU : b ≤ U) (w : ℝ) :
    RI (Icc L U) ((Ioo a b).indicator fun _ => w) (w * (b-a)) := by
  have h := Has.const (positiveId _) boxOO (f := fun _ => w)
    (t := w) (I := Ioo a b) (fun _ _ => rfl)
  rw [(edgeOO hab).value] at h
  exact h.extend boxCC (Ioo_subset_Icc_self.trans (Icc_subset_Icc hL hU)) (positiveId _)

abbrev WeightedOpenIntervalIntegral := @p164_l27

theorem p164_l35 (F : Finset J) (f : J → ℝ → ℝ) (v : J → ℝ)
    (h : ∀ j ∈ F, RI (Icc L U) (f j) (v j)) :
    RI (Icc L U) (∑ j ∈ F, f j) (∑ j ∈ F, v j) := by
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact Has.zero (positiveId _) boxCC (fun _ _ => rfl)
  | @insert i F hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

abbrev InterchangeFiniteRiemannSum := @p164_l35

def sliceSum (F : Finset J) (left right weight : J → ℝ) (x : ℝ) :=
  ∑ j ∈ F with x ∈ Ioo (left j) (right j), weight j

theorem p166_l12 (F : Finset J) (left right weight : J → ℝ) {v : ℝ}
    (hab : a ≤ b) (hord : ∀ j ∈ F, left j ≤ right j)
    (hw : ∀ j ∈ F, 0 ≤ weight j)
    (hc : ∀ x ∈ Icc a b, v ≤ sliceSum F left right weight x) :
    v * (b-a) ≤ ∑ j ∈ F, weight j * (right j - left j) := by
  obtain ⟨L,hL⟩ := ((F.finite_toSet.image left).insert a).bddBelow
  obtain ⟨U,hU⟩ := ((F.finite_toSet.image right).insert b).bddAbove
  have sub : Icc a b ⊆ Icc L U :=
    Icc_subset_Icc (hL (mem_insert _ _)) (hU (mem_insert _ _))
  let f (j : J) := (Ioo (left j) (right j)).indicator (fun _ => weight j)
  have hf := p164_l35 (L := L) (U := U) F f (fun j => weight j * (right j - left j))
    fun j hj => p164_l27 (hord j hj)
      (hL (.inr ⟨j,hj,rfl⟩)) (hU (.inr ⟨j,hj,rfl⟩)) (weight j)
  have h := Has.const (positiveId _) boxCC (f := fun _ => v)
    (t := v) (I := Icc a b) (fun _ _ => rfl)
  rw [(edgeCC hab).value] at h
  apply (h.extend boxCC sub (positiveId _)).mono hf
  intro x _
  have eq : (∑ j ∈ F, f j) x = sliceSum F left right weight x := by
    rw [Finset.sum_apply,sliceSum,Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by simp [f,indicator]
  rw [eq]
  by_cases hx : x ∈ Icc a b
  · rw [indicator_of_mem hx]
    exact hc x hx
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg fun j hj => hw j (Finset.mem_filter.mp hj).1

abbrev CompareSliceIntegrals := @p166_l12

end

end Tao.Analysis2.Chapter07

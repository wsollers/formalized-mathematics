import Kinsey.TopologyOfSurfaces.Chapter08.Prisms
import Mathlib.Data.Finset.Max

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Frame Set unitInterval
noncomputable section

namespace Staircase
variable {V : Type} [Fintype V] [LinearOrder V]

-- Lay out the weights in vertex order. The time coordinate cuts this
-- unit interval into a top prefix and a bottom suffix.
private def earlier (v : V) := Finset.univ.filter fun u => u < v

private def prefixMass (a : V → ℝ) (v : V) := ∑ u ∈ earlier v, a u

private def cut (a : V → ℝ) (t : ℝ) (v : V) :=
  min t (prefixMass a v + a v) - min t (prefixMass a v)

private lemma bounds {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) (t : ℝ) (v : V) :
    0 ≤ cut a t v ∧ cut a t v ≤ a v := by
  unfold cut
  constructor
  · exact sub_nonneg.mpr (min_le_min le_rfl (le_add_of_nonneg_right (ha v)))
  · rcases le_total t (prefixMass a v) with h|h
    · rw [min_eq_left h]
      exact (sub_nonpos.mpr (min_le_left _ _)).trans (ha v)
    · rw [min_eq_right h]
      linarith [min_le_right t (prefixMass a v + a v)]

private lemma initialSum (a : V → ℝ) (t : ℝ) (ht : 0 ≤ t) (s : Finset V)
    (initial : ∀ i ∈ s, ∀ j, j < i → j ∈ s) :
    ∑ i ∈ s, cut a t i = min t (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on_max with
  | empty => simp [min_eq_right ht]
  | insert v s lt ih =>
    have missing : v ∉ s := fun h => lt_irrefl _ (lt v h)
    have prev : earlier v = s := by
      ext i
      simp only [earlier,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => (Finset.mem_insert.mp
        (initial v (Finset.mem_insert_self _ _) i h)).resolve_left h.ne,lt i⟩
    have smaller : ∀ i ∈ s, ∀ j, j < i → j ∈ s := by
      intro i hi j hj
      rw [← prev]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.trans (lt i hi)⟩
    rw [Finset.sum_insert missing,Finset.sum_insert missing,ih smaller,cut,prefixMass,
      prev,sub_add_cancel,add_comm (a v)]

private lemma cutSum (a : V → ℝ) (one : ∑ v, a v = 1) (t : I) :
    ∑ v, cut a t.val v = t.val := by
  rw [initialSum a _ t.property.1 Finset.univ (fun _ _ _ _ => Finset.mem_univ _),
    one,min_eq_left t.property.2]

def Ordered (b : V × Bool → ℝ) :=
  ∀ i j, 0 < b (top i) → 0 < b (bottom j) → i ≤ j

private lemma noCrossing {a : V → ℝ} (ha : ∀ v, 0 ≤ a v) (t : ℝ)
    (i j : V) (hi : 0 < cut a t i) (hj : 0 < a j - cut a t j) : i ≤ j := by
  by_contra! h
  have sub : insert j (earlier j) ⊆ earlier i := by
    intro v hv
    simp only [earlier,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert] at hv ⊢
    exact hv.elim (fun e => e.symm ▸ h) (fun l => l.trans h)
  have bound : prefixMass a j + a j ≤ prefixMass a i := by
    have miss : j ∉ earlier j := by simp [earlier]
    have e := Finset.sum_le_sum_of_subset_of_nonneg (f := a) sub (fun v _ _ => ha v)
    rw [Finset.sum_insert miss,add_comm (a j)] at e
    exact e
  have before : prefixMass a i < t := by
    by_contra! e
    rw [cut,min_eq_left e] at hi
    exact (sub_nonpos.mpr (min_le_left _ _)).not_gt hi
  rw [cut,min_eq_right (bound.trans before.le),
    min_eq_right ((le_add_of_nonneg_right (ha j)).trans (bound.trans before.le))] at hj
  linarith

-- Two ordered splittings with the same height cannot trade mass at
-- distinct vertices: the surplus would have to precede itself.
private lemma unique {b c : V × Bool → ℝ} (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (ob : Ordered b) (oc : Ordered c)
    (base : ∀ v, b (top v) + b (bottom v) = c (top v) + c (bottom v))
    (height : ∑ v, b (top v) = ∑ v, c (top v)) : b = c := by
  have impossible (i j : V) (hi : c (top i) < b (top i)) (hj : b (top j) < c (top j)) :
      False := by
    have le := ob i j ((hc _).trans_lt hi) (by linarith [hb (bottom j),hc (bottom j),base j])
    have ge := oc j i ((hb _).trans_lt hj) (by linarith [hb (bottom i),hc (bottom i),base i])
    exact hj.not_ge (by rw [← le_antisymm le ge]; exact hi.le)
  have first (i) : b (top i) ≤ c (top i) := by
    by_contra! hi
    exact height.le.not_gt (Finset.sum_lt_sum (s := Finset.univ)
      (fun j _ => le_of_not_gt (impossible i j hi)) ⟨i,Finset.mem_univ i,hi⟩)
  have eq (i) : b (top i) = c (top i) := by
    refine le_antisymm (first i) (le_of_not_gt fun hi => ?_)
    exact height.ge.not_gt (Finset.sum_lt_sum (s := Finset.univ)
      (fun j _ => first j) ⟨i,Finset.mem_univ i,hi⟩)
  funext p
  rcases p with ⟨i,_|_⟩
  · exact add_left_cancel ((congrArg (· + b (bottom i)) (eq i).symm).trans (base i))
  · exact eq i

variable {X : Type} [TopologicalSpace X] (K : Frame X) [LinearOrder K.V]

def weight (z : I × X) (p : K.V × Bool) :=
  if p.2 then cut (K.w z.2) z.1.val p.1 else K.w z.2 p.1 - cut (K.w z.2) z.1.val p.1

lemma nonneg (z : I × X) (p : K.V × Bool) : 0 ≤ weight K z p := by
  obtain ⟨i,_|_⟩ := p
  · exact sub_nonneg.mpr (bounds (K.nn z.2) z.1.val i).2
  · exact (bounds (K.nn z.2) z.1.val i).1

lemma baseMass (z : I × X) (v : K.V) :
    weight K z (top v) + weight K z (bottom v) = K.w z.2 v := by
  simp [weight,top,bottom] <;> ring

lemma heightMass (z : I × X) : ∑ v, weight K z (top v) = z.1.val :=
  cutSum _ (K.total z.2) z.1

lemma ordered (z : I × X) : Ordered (weight K z) :=
  noCrossing (K.nn z.2) z.1.val

private lemma sumPairs (b : K.V × Bool → ℝ) :
    ∑ p, b p = ∑ v, (b (top v) + b (bottom v)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [show (Finset.univ : Finset Bool) = {true,false} by decide]
  simp [top,bottom]

lemma totalWeight (z : I × X) : ∑ p, weight K z p = 1 := by
  rw [sumPairs K]
  simp_rw [baseMass]
  exact K.total _

lemma recoverSplit (x : X) (t : I) (b : K.V × Bool → ℝ) (hb : ∀ i, 0 ≤ b i)
    (ob : Ordered b) (base : ∀ v, b (top v) + b (bottom v) = K.w x v)
    (height : ∑ v, b (top v) = t.val) : weight K (t,x) = b :=
  unique (nonneg K _) hb (ordered K _) ob (fun v => (baseMass K _ v).trans (base v).symm)
    ((heightMass K (t,x)).trans height.symm)

lemma realizeSplit (b : K.V × Bool → ℝ) (hb : ∀ i, 0 ≤ b i) (one : ∑ i, b i = 1)
    (ob : Ordered b) (x : X)
    (sub : ∀ i, 0 < b i → 0 < K.w x i.1) : ∃ z, weight K z = b := by
  let a (v : K.V) := b (top v) + b (bottom v)
  have mass : ∑ v, a v = 1 := (sumPairs K b).symm.trans one
  obtain ⟨y,hy⟩ := K.fill x a (fun v => add_nonneg (hb _) (hb _)) mass (by
    intro v hv
    by_cases h : 0 < b (top v)
    · exact sub (top v) h
    · exact sub (bottom v) (by unfold a at hv; linarith))
  have bound : ∑ v, b (top v) ≤ 1 := by
    refine le_trans ?_ mass.le
    exact Finset.sum_le_sum fun v _ => le_add_of_nonneg_right (hb (bottom v))
  let t : I := ⟨∑ v, b (top v),Finset.sum_nonneg fun v _ => hb _,bound⟩
  exact ⟨(t,y),recoverSplit K y t b hb ob (fun v => congrFun hy.symm v) rfl⟩

def endTime (e : Bool) : I := if e then 1 else 0

lemma endpoint (e : Bool) (x : X) (i : K.V × Bool) :
    weight K (endTime e,x) i = if i.2 = e then K.w x i.1 else 0 := by
  let b (p : K.V × Bool) := if p.2 = e then K.w x p.1 else 0
  have eq : weight K (endTime e,x) = b := by
    apply recoverSplit
    · intro p
      unfold b
      split
      · exact K.nn _ _
      · exact le_rfl
    · intro u v hu hv
      cases e <;> simp [b,top,bottom] at hu hv
    · intro v
      cases e <;> simp [b,top,bottom]
    · cases e <;> simp [b,top,endTime,K.total]
  exact congrFun eq i

def triangulation : Frame (I × X) where
  V := K.V × Bool
  w := weight K
  cont := by
    rintro ⟨i,e⟩
    have early : Continuous fun z : I × X => prefixMass (K.w z.2) i :=
      continuous_finsetSum _ fun j _ => (K.cont j).comp continuous_snd
    have time : Continuous fun z : I × X => z.1.val := continuous_subtype_val.comp continuous_fst
    have part : Continuous fun z : I × X => cut (K.w z.2) z.1.val i :=
      (time.min (early.add ((K.cont i).comp continuous_snd))).sub (time.min early)
    cases e
    · exact ((K.cont i).comp continuous_snd).sub part
    · exact part
  inj := by
    intro z w h
    refine Prod.ext (Subtype.ext ?_) (K.inj (funext fun i => ?_))
    · rw [← heightMass K z,← heightMass K w,h]
    · rw [← baseMass K z i,← baseMass K w i,h]
  nn := nonneg K
  total := totalWeight K
  used := by
    rintro ⟨v,e⟩
    obtain ⟨x,h⟩ := K.used v
    exact ⟨(endTime e,x),by rw [endpoint,if_pos rfl]; exact h⟩
  fill := by
    intro z b hb one sub
    apply realizeSplit K b hb one (fun i j hi hj => ordered K z i j (sub _ hi) (sub _ hj)) z.2
    rintro ⟨i,e⟩ h
    change 0 < K.w z.2 i
    rw [← baseMass K z i]
    cases e
    · exact add_pos_of_nonneg_of_pos (nonneg K _ _) (sub _ h)
    · exact add_pos_of_pos_of_nonneg (sub _ h) (nonneg K _ _)

end Staircase

open Staircase

-- Supplied realization of the staircase (pp. 179–180). A mixed face
-- uses a single base simplex and never puts a top after a bottom.
theorem p185_l18 {X : Type} [TopologicalSpace X] (K : Frame X) [LinearOrder K.V]
    (b : K.V × Bool → ℝ) :
    (∃ z, (triangulation K).w z = b) ↔
      (∀ i, 0 ≤ b i) ∧ (∑ i, b i = 1) ∧ Ordered b ∧
        ∃ x, ∀ i, 0 < b i → 0 < K.w x i.1 := by
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨nonneg K z,totalWeight K z,ordered K z,z.2,?_⟩
    rintro ⟨i,e⟩ hi
    change 0 < K.w z.2 i
    rw [← baseMass K z i]
    cases e
    · exact add_pos_of_nonneg_of_pos (nonneg K _ _) hi
    · exact add_pos_of_pos_of_nonneg hi (nonneg K _ _)
  · rintro ⟨hb,one,ob,x,sub⟩
    exact realizeSplit K b hb one ob x sub
abbrev GeometricStaircase := @p185_l18

end
end Kinsey.TopologyOfSurfaces.Chapter08

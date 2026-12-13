import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.FixedPoints
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! The recursive curve for PDF 462:7–9. Each half of a segment is traversed
three times, forwards, backwards, forwards. The first traversal gives priority
to the left in its own subdivision, the last to the right. A preferred traversal
uses all but a summably small fraction of its half's time. This last feature
is essential: the usual equal-time zigzag can have infinite one-sided slopes. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07.Besicovitch

open Set

noncomputable section

def height (p q : ℝ) := |q - p|

theorem height_swap (p q : ℝ) : height p q = height q p := abs_sub_comm _ _

theorem height_left (p q : ℝ) : height p ((p + q) / 2) = height p q / 2 := by
  unfold height
  rw [show (p + q) / 2 - p = (q - p) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem height_right (p q : ℝ) : height ((p + q) / 2) q = height p q / 2 := by
  rw [height_swap, add_comm p q, height_left, height_swap q p]

structure Arc (f : ℝ → ℝ) (a b p q : ℝ) : Prop where
  lt : a < b
  width : b - a ≤ height p q
  bound : height p q ≤ 1
  start : f a = p
  finish : f b = q
  within : ∀ x ∈ Icc a b, f x ∈ Icc (min p q) (max p q)

abbrev Edges := Bool → ℝ → ℝ → ℝ → ℝ → Prop

-- `true` gives priority to the last traversal. The two inequalities make
-- height * (1 + height) / width nonincreasing along a preferred descent.
def Triple (R : Edges) (s : Bool) (a b p q : ℝ) : Prop :=
  ∃ (u v : ℝ) (t : Bool), a < u ∧ u < v ∧ v < b ∧
    R false a u p q ∧ R t u v q p ∧ R true v b p q ∧
    (s = true → (b - a) * (1 + height p q) ≤ (b - v) * (1 + 2 * height p q)) ∧
    (s = false → (b - a) * (1 + height p q) ≤ (u - a) * (1 + 2 * height p q))

structure Scheme (f : ℝ → ℝ) where
  edge : Edges
  arc : ∀ {s a b p q}, edge s a b p q → Arc f a b p q
  split : ∀ {s a b p q}, edge s a b p q →
    Triple edge s a ((a + b) / 2) p ((p + q) / 2) ∧
    Triple edge s ((a + b) / 2) b ((p + q) / 2) q

private def mirror (R : Edges) : Edges := fun s a b p q => R (!s) (-b) (-a) q p

private theorem mirror_triple {R : Edges} {s : Bool} {a b p q : ℝ}
    (h : Triple R (!s) (-b) (-a) q p) : Triple (mirror R) s a b p q := by
  obtain ⟨u, v, t, hu, huv, hv, h₁, h₂, h₃, hr, hl⟩ := h
  refine ⟨-v, -u, !t, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [mirror] using h₃
  · simpa [mirror] using h₂
  · simpa [mirror] using h₁
  · intro hs
    have hh := hl (by simp [hs])
    rw [height_swap q p, show -a - -b = b - a by ring, show u - -b = b - -u by ring] at hh
    exact hh
  · intro hs
    have hh := hr (by simp [hs])
    rw [height_swap q p, show -a - -b = b - a by ring, show -a - v = -v - a by ring] at hh
    exact hh

def Scheme.reflect {f : ℝ → ℝ} (S : Scheme f) : Scheme (fun x => f (-x)) where
  edge := mirror S.edge
  arc := by
    intro s a b p q h
    have H := S.arc (show S.edge (!s) (-b) (-a) q p from h)
    refine ⟨by linarith [H.lt], ?_, ?_, H.finish, H.start, ?_⟩
    · rw [height_swap]
      linarith [H.width]
    · rw [height_swap]
      exact H.bound
    · intro x hx
      rw [min_comm, max_comm]
      exact H.within (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  split := by
    intro s a b p q h
    obtain ⟨hl, hr⟩ := S.split (show S.edge (!s) (-b) (-a) q p from h)
    rw [show (-b + -a) / 2 = -((a + b) / 2) by ring, add_comm q p] at hl hr
    exact ⟨mirror_triple hr, mirror_triple hl⟩

theorem Scheme.reflect_edge {f : ℝ → ℝ} (S : Scheme f) {s : Bool} {a b p q : ℝ}
    (h : S.edge s a b p q) : S.reflect.edge (!s) (-b) (-a) q p := by
  change S.edge (!(!s)) (- -a) (- -b) p q
  simpa using h

/-! Construct all the segments at once. Interval-valued families form a
complete lattice; reading a child and projecting onto the parent's vertical
interval is monotone, even on a backwards traversal. At the fixed point
this projection does nothing, since the children's ranges are nested. -/

private theorem vertical (p q : ℝ) : min p q ≤ max p q :=
  (min_le_left p q).trans (le_max_left _ _)

local instance intervalFact (p q : ℝ) : Fact (min p q ≤ max p q) := ⟨vertical p q⟩

private abbrev Family :=
  Bool → ℝ → ℝ → (p q : ℝ) → ℝ → Icc (min p q) (max p q)

private def firstCut (s : Bool) (a b p q : ℝ) : ℝ :=
  let r := (b - a) * height p q / 8
  if s then a + r else b - 2 * r

private def secondCut (s : Bool) (a b p q : ℝ) : ℝ :=
  let r := (b - a) * height p q / 8
  if s then a + 2 * r else b - r

private theorem cuts (s : Bool) {a b p q : ℝ} (hab : a < b)
    (h₀ : 0 < height p q) (h₁ : height p q ≤ 1) :
    let u := firstCut s a b p q
    let v := secondCut s a b p q
    a < u ∧ u < v ∧ v < b ∧
      (s = true → (b - a) * (1 + height p q) ≤ (b - v) * (1 + 2 * height p q)) ∧
      (s = false → (b - a) * (1 + height p q) ≤ (u - a) * (1 + 2 * height p q)) := by
  have ht := mul_pos (sub_pos.mpr hab) h₀
  have hw := mul_le_of_le_one_right (sub_nonneg.mpr hab.le) h₁
  have hh := mul_le_of_le_one_right ht.le h₁
  cases s <;> simp [firstCut, secondCut] <;>
    exact ⟨by linarith, by linarith, by linarith, by nlinarith only [ht, hh]⟩

private def joinAt (z : ℝ) (l r : ℝ → ℝ) (x : ℝ) := if x ≤ z then l x else r x

private theorem join_eq {g l r : ℝ → ℝ} {a z b : ℝ} (haz : a ≤ z) (hzb : z ≤ b)
    (hg : EqOn g (joinAt z l r) (Icc a b)) (hz : l z = r z) :
    EqOn g l (Icc a z) ∧ EqOn g r (Icc z b) := by
  constructor
  · intro x hx
    rw [hg ⟨hx.1, hx.2.trans hzb⟩, joinAt, if_pos hx.2]
  · intro x hx
    rw [hg ⟨haz.trans hx.1, hx.2⟩, joinAt]
    split
    · rename_i h
      rw [le_antisymm h hx.1]
      exact hz
    · rfl

private def block (G : Family) (s : Bool) (a b p q : ℝ) : ℝ → ℝ :=
  let u := firstCut s a b p q
  let v := secondCut s a b p q
  joinAt u (fun x => (G false a u p q x).val)
    (joinAt v (fun x => (G false u v q p x).val) (fun x => (G true v b p q x).val))

private def body (G : Family) (s : Bool) (a b p q : ℝ) : ℝ → ℝ :=
  joinAt ((a + b) / 2) (block G s a ((a + b) / 2) p ((p + q) / 2))
    (block G s ((a + b) / 2) b ((p + q) / 2) q)

private def unfoldCurve : Family →o Family where
  toFun G s a b p q x := projIcc _ _ (vertical p q)
    (if x ≤ a then p else if b ≤ x then q else body G s a b p q x)
  monotone' := by
    intro G H h s a b p q x
    refine monotone_projIcc (vertical p q) ?_
    simp only [body, block, joinAt]
    split_ifs <;> first | exact le_rfl | exact h _ _ _ _ _ _

private def value (s : Bool) (a b p q x : ℝ) := (unfoldCurve.lfp s a b p q x).val

private theorem value_eq (s : Bool) (a b p q x : ℝ) :
    value s a b p q x = (projIcc _ _ (vertical p q)
      (if x ≤ a then p else if b ≤ x then q else body unfoldCurve.lfp s a b p q x)).val :=
  congrArg (fun (G : Family) => (G s a b p q x).val) unfoldCurve.map_lfp.symm

private theorem value_start (s : Bool) (a b p q : ℝ) : value s a b p q a = p := by
  rw [value_eq, if_pos le_rfl, projIcc_of_mem _ (show p ∈ Icc (min p q) (max p q)
    from ⟨min_le_left _ _, le_max_left _ _⟩)]

private theorem value_finish (s : Bool) {a b : ℝ} (p q : ℝ) (hab : a < b) :
    value s a b p q b = q := by
  rw [value_eq, if_neg hab.not_ge, if_pos le_rfl,
    projIcc_of_mem _ (show q ∈ Icc (min p q) (max p q) from ⟨min_le_right _ _, le_max_right _ _⟩)]

private theorem block_bounds (s : Bool) (a b p q x : ℝ) :
    block unfoldCurve.lfp s a b p q x ∈ Icc (min p q) (max p q) := by
  simp only [block, joinAt]
  split
  · exact (unfoldCurve.lfp false a (firstCut s a b p q) p q x).property
  · split
    · rw [min_comm, max_comm]
      exact (unfoldCurve.lfp false (firstCut s a b p q) (secondCut s a b p q) q p x).property
    · exact (unfoldCurve.lfp true (secondCut s a b p q) b p q x).property

private theorem block_ends (s : Bool) {a b p q : ℝ} (hab : a < b)
    (hw : b - a ≤ height p q) (hh : height p q ≤ 1) :
    block unfoldCurve.lfp s a b p q a = p ∧ block unfoldCurve.lfp s a b p q b = q := by
  obtain ⟨hu, huv, hv, _, _⟩ := cuts s hab ((sub_pos.mpr hab).trans_le hw) hh
  simp only [block, joinAt, if_pos hu.le, if_neg (huv.trans hv).not_ge, if_neg hv.not_ge]
  exact ⟨value_start false a (firstCut s a b p q) p q, value_finish true p q hv⟩

private def drawn (f : ℝ → ℝ) : Edges := fun s a b p q =>
  a < b ∧ b - a ≤ height p q ∧ height p q ≤ 1 ∧ EqOn f (value s a b p q) (Icc a b)

private theorem drawn_block {f : ℝ → ℝ} {s : Bool} {a b p q : ℝ} (hab : a < b)
    (hw : b - a ≤ height p q) (hh : height p q ≤ 1)
    (he : EqOn f (block unfoldCurve.lfp s a b p q) (Icc a b)) :
    Triple (drawn f) s a b p q := by
  let u := firstCut s a b p q
  let v := secondCut s a b p q
  obtain ⟨hu, huv, hv, hr, hl⟩ := cuts s hab ((sub_pos.mpr hab).trans_le hw) hh
  change a < u at hu
  change u < v at huv
  change v < b at hv
  change EqOn f (joinAt u (value false a u p q)
    (joinAt v (value false u v q p) (value true v b p q))) (Icc a b) at he
  obtain ⟨h₁, h₂₃⟩ := join_eq hu.le (huv.trans hv).le he (by
    rw [joinAt, if_pos huv.le, value_finish _ _ _ hu, value_start])
  obtain ⟨h₂, h₃⟩ := join_eq huv.le hv.le h₂₃ (by
    rw [value_finish _ _ _ huv, value_start])
  exact ⟨u, v, false, hu, huv, hv,
    ⟨hu, (sub_le_sub_right (huv.trans hv).le a).trans hw, hh, h₁⟩,
    ⟨huv, by rw [height_swap]; exact (sub_le_sub hv.le hu.le).trans hw,
      by rw [height_swap]; exact hh, h₂⟩,
    ⟨hv, (sub_le_sub_left (hu.trans huv).le b).trans hw, hh, h₃⟩, hr, hl⟩

private theorem body_bounds (s : Bool) (a b p q x : ℝ) :
    body unfoldCurve.lfp s a b p q x ∈ Icc (min p q) (max p q) := by
  have hp := min_le_left p q
  have hq := min_le_right p q
  have hp' := le_max_left p q
  have hq' := le_max_right p q
  have hm : min p q ≤ (p + q) / 2 := by linarith
  have hm' : (p + q) / 2 ≤ max p q := by linarith
  unfold body joinAt
  split
  · exact Icc_subset_Icc (le_min hp hm) (max_le hp' hm')
      (block_bounds s a ((a + b) / 2) p ((p + q) / 2) x)
  · exact Icc_subset_Icc (le_min hm hq) (max_le hm' hq')
      (block_bounds s ((a + b) / 2) b ((p + q) / 2) q x)

private theorem drawn_split {f : ℝ → ℝ} {s : Bool} {a b p q : ℝ}
    (h : drawn f s a b p q) :
    Triple (drawn f) s a ((a + b) / 2) p ((p + q) / 2) ∧
    Triple (drawn f) s ((a + b) / 2) b ((p + q) / 2) q := by
  obtain ⟨hab, hw, hh, he⟩ := h
  have ha : a < (a + b) / 2 := by linarith
  have hb : (a + b) / 2 < b := by linarith
  have wl : (a + b) / 2 - a ≤ height p ((p + q) / 2) := by rw [height_left]; linarith
  have wr : b - (a + b) / 2 ≤ height ((p + q) / 2) q := by rw [height_right]; linarith
  have bl : height p ((p + q) / 2) ≤ 1 := by rw [height_left]; linarith
  have br : height ((p + q) / 2) q ≤ 1 := by rw [height_right]; linarith
  obtain ⟨ha₁, ha₂⟩ := block_ends s ha wl bl
  obtain ⟨hb₁, hb₂⟩ := block_ends s hb wr br
  have hf : EqOn f (body unfoldCurve.lfp s a b p q) (Icc a b) := by
    intro x hx
    rw [he hx]
    rcases hx.1.eq_or_lt with hax | hax
    · subst x
      rw [value_start, body, joinAt, if_pos ha.le, ha₁]
    rcases hx.2.eq_or_lt with hxb | hxb
    · subst x
      rw [value_finish _ _ _ hab, body, joinAt, if_neg hb.not_ge, hb₂]
    rw [value_eq, if_neg hax.not_ge, if_neg hxb.not_ge, projIcc_of_mem _ (body_bounds _ _ _ _ _ _)]
  unfold body at hf
  obtain ⟨hl, hr⟩ := join_eq ha.le hb.le hf (ha₂.trans hb₁.symm)
  exact ⟨drawn_block ha wl bl hl, drawn_block hb wr br hr⟩

def scheme (f : ℝ → ℝ) : Scheme f where
  edge := drawn f
  arc := by
    rintro s a b p q ⟨hab, hw, hh, he⟩
    exact ⟨hab, hw, hh, (he (left_mem_Icc.mpr hab.le)).trans (value_start _ _ _ _ _),
      (he (right_mem_Icc.mpr hab.le)).trans (value_finish _ _ _ hab),
      fun x hx => by rw [he hx]; exact (unfoldCurve.lfp s a b p q x).property⟩
  split := drawn_split

-- Consecutive copies agree at their common endpoint.
def curve (x : ℝ) : ℝ :=
  let k : ℝ := ⌊x⌋
  value true k (k + 1) k (k + 1) x

theorem unit_edge (n : ℤ) : (scheme curve).edge true n (n + 1) n (n + 1) := by
  have hlt : (n : ℝ) < n + 1 := lt_add_one _
  have hh : height (n : ℝ) (n + 1) = 1 := by simp [height]
  refine ⟨hlt, by linarith, hh.le, ?_⟩
  intro x hx
  rcases hx.2.eq_or_lt with hx' | hx'
  · subst x
    rw [value_finish true _ _ hlt]
    simp only [curve, Int.floor_add_one, Int.floor_intCast, Int.cast_add, Int.cast_one,
      value_start]
  · simp only [curve, Int.floor_eq_on_Ico n x ⟨hx.1, hx'⟩]

end
end Bruckner.ElementaryRealAnalysis.Chapter07.Besicovitch

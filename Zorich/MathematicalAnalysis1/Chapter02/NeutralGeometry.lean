import Zorich.MathematicalAnalysis1.Chapter02.Countability
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

namespace Zorich.MathematicalAnalysis1.Chapter02.Tarski
noncomputable section
open Set

-- PDF 98:9–10. In both models points are pairs of coordinates and
-- segments are straight. Only the domain and congruence change.
abbrev Point := ℝ × ℝ

def mix (a b : Point) (t : ℝ) : Point :=
  ((1-t)*a.1 + t*b.1, (1-t)*a.2 + t*b.2)

def Bet (a b c : Point) := ∃ t ∈ Icc (0 : ℝ) 1, b = mix a c t

def Collinear (a b c : Point) := Bet a b c ∨ Bet b c a ∨ Bet c a b

-- Equal readings mean congruent segments. No arithmetic operation
-- on readings occurs in the axioms.
structure Plane where
  points : Set Point
  reading : Point → Point → ℝ

def SegmentConstruction (P : Plane) := ∀ a ∈ P.points, ∀ b ∈ P.points,
  ∀ c ∈ P.points, ∀ d ∈ P.points, ∃ e ∈ P.points, Bet a b e ∧ P.reading b e = P.reading c d

def FiveSegment (P : Plane) := ∀ a ∈ P.points, ∀ b ∈ P.points,
  ∀ c ∈ P.points, ∀ d ∈ P.points, ∀ a' ∈ P.points, ∀ b' ∈ P.points,
  ∀ c' ∈ P.points, ∀ d' ∈ P.points,
  P.reading a b = P.reading a' b' → P.reading b c = P.reading b' c' →
  P.reading a d = P.reading a' d' → P.reading b d = P.reading b' d' →
  Bet a b c → Bet a' b' c' → a ≠ b → P.reading c d = P.reading c' d'

def InnerPasch (S : Set Point) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ p ∈ S, ∀ q ∈ S,
  Bet a p c → Bet b q c → ∃ x ∈ S, Bet p x b ∧ Bet q x a

def UpperDimension (P : Plane) := ∀ a ∈ P.points, ∀ b ∈ P.points, ∀ c ∈ P.points,
  ∀ p ∈ P.points, ∀ q ∈ P.points, P.reading a p = P.reading a q →
  P.reading b p = P.reading b q → P.reading c p = P.reading c q →
  p ≠ q → Collinear a b c

-- Use the full set form of continuity, including empty sets.
def Continuity (S : Set Point) := ∀ A ⊆ S, ∀ B ⊆ S,
  (∃ a ∈ S, ∀ x ∈ A, ∀ y ∈ B, Bet a x y) → ∃ b ∈ S, ∀ x ∈ A, ∀ y ∈ B, Bet x b y

-- Tarski's A1–A9 and A11, in order. Keep A10 separate.
structure Neutral (P : Plane) : Prop where
  symmetry : ∀ a ∈ P.points, ∀ b ∈ P.points, P.reading a b = P.reading b a
  transfer : ∀ a ∈ P.points, ∀ b ∈ P.points, ∀ c ∈ P.points, ∀ d ∈ P.points,
    ∀ e ∈ P.points, ∀ f ∈ P.points, P.reading a b = P.reading c d →
    P.reading a b = P.reading e f → P.reading c d = P.reading e f
  identity : ∀ a ∈ P.points, ∀ b ∈ P.points, ∀ c ∈ P.points,
    P.reading a b = P.reading c c → a = b
  construction : SegmentConstruction P
  five : FiveSegment P
  betweenIdentity : ∀ a ∈ P.points, ∀ b ∈ P.points, Bet a b a → a = b
  pasch : InnerPasch P.points
  lower : ∃ a ∈ P.points, ∃ b ∈ P.points, ∃ c ∈ P.points, ¬ Collinear a b c
  upper : UpperDimension P
  cuts : Continuity P.points

def ParallelPostulate (P : Plane) := ∀ a ∈ P.points, ∀ b ∈ P.points, ∀ c ∈ P.points,
  ∀ d ∈ P.points, ∀ t ∈ P.points, Bet a d t → Bet b d c → a ≠ d →
  ∃ x ∈ P.points, ∃ y ∈ P.points, Bet a b x ∧ Bet a c y ∧ Bet x t y

def ConvexDomain (S : Set Point) := ∀ a ∈ S, ∀ b ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, mix a b t ∈ S

@[simp] theorem mix_zero (a b : Point) : mix a b 0 = a := by simp [mix]
@[simp] theorem mix_one (a b : Point) : mix a b 1 = b := by simp [mix]

theorem Bet.reverse {a b c : Point} (between : Bet a b c) : Bet c b a := by
  obtain ⟨t, bounds, rfl⟩ := between
  refine ⟨1-t, ⟨sub_nonneg.mpr bounds.2, sub_le_self _ bounds.1⟩, ?_⟩
  ext <;> simp only [mix] <;> ring

theorem betweenIdentity {a b : Point} (between : Bet a b a) : a = b := by
  obtain ⟨t, _, rfl⟩ := between
  ext <;> simp only [mix] <;> ring

theorem noncollinear : ¬ Collinear (0, 0) (1/2, 0) (0, 1/2) := by
  rintro (⟨t, _, eq⟩ | ⟨t, _, eq⟩ | ⟨t, _, eq⟩) <;> norm_num [mix] at eq
  linarith [eq.1, eq.2]

-- For P and Q on AC and BC, solve the two linear interpolation
-- equations on PB and QA. If both parameters vanish, P itself works.
theorem innerPasch {S : Set Point} (convex : ConvexDomain S) : InnerPasch S := by
  intro a ha b hb c _ p hp q _ first second
  obtain ⟨u, ⟨hu, leu⟩, rfl⟩ := first
  obtain ⟨v, ⟨hv, lev⟩, rfl⟩ := second
  by_cases zero : u + v - u*v = 0
  · have left : u = 0 := by nlinarith
    have right : v = 0 := by nlinarith
    rw [left, right, mix_zero, mix_zero]
    exact ⟨a, ha, ⟨0, left_mem_Icc.mpr zero_le_one, (mix_zero _ _).symm⟩,
      ⟨1, right_mem_Icc.mpr zero_le_one, (mix_one _ _).symm⟩⟩
  have pos : 0 < u+v-u*v := lt_of_le_of_ne (by nlinarith) (Ne.symm zero)
  have firstBounds : u*(1-v)/(u+v-u*v) ∈ Icc (0 : ℝ) 1 := by
    rw [mem_Icc, div_le_iff₀ pos]
    exact ⟨div_nonneg (mul_nonneg hu (sub_nonneg.mpr lev)) pos.le, by nlinarith⟩
  have otherBounds : v*(1-u)/(u+v-u*v) ∈ Icc (0 : ℝ) 1 := by
    rw [mem_Icc, div_le_iff₀ pos]
    exact ⟨div_nonneg (mul_nonneg hv (sub_nonneg.mpr leu)) pos.le, by nlinarith⟩
  refine ⟨_, convex _ hp _ hb _ firstBounds, ⟨_, firstBounds, rfl⟩, ⟨_, otherBounds, ?_⟩⟩
  ext <;> simp only [mix] <;> field_simp <;> ring

private theorem earlier {a y : Point} {s t : ℝ} (hs : 0 ≤ s) (order : s ≤ t) :
    Bet a (mix a y s) (mix a y t) := by
  by_cases zero : t = 0
  · rw [show s = 0 by linarith, mix_zero]
    exact ⟨0, left_mem_Icc.mpr zero_le_one, (mix_zero _ _).symm⟩
  have pos : 0 < t := lt_of_le_of_ne (hs.trans order) (Ne.symm zero)
  refine ⟨s/t, ⟨div_nonneg hs pos.le, (div_le_one pos).mpr order⟩, ?_⟩
  ext <;> simp only [mix] <;> field_simp <;> ring

private theorem later {a x b y : Point} (first : Bet a x b) (second : Bet a b y) :
    Bet x b y := by
  obtain ⟨t, ⟨ht, atMostOne⟩, rfl⟩ := second
  obtain ⟨s, ⟨hs, les⟩, rfl⟩ := first
  rcases atMostOne.eq_or_lt with rfl | less
  · rw [mix_one]
    exact ⟨1, right_mem_Icc.mpr zero_le_one, (mix_one _ _).symm⟩
  have pos : 0 < 1 - s*t := by nlinarith
  let r := (t-s*t)/(1-s*t)
  have weight : r*(1-s*t) = t-s*t := div_mul_cancel₀ _ pos.ne'
  refine ⟨r, ⟨div_nonneg (by nlinarith) pos.le, (div_le_one pos).mpr
    (by linarith)⟩, ?_⟩
  ext <;> simp only [mix]
  · linear_combination (a.1-y.1)*weight
  · linear_combination (a.2-y.2)*weight

-- On the segment to one chosen upper point, the parameters that still
-- precede every upper point form a nonempty closed subset of [0,1].
-- The greatest of these parameters is at least every lower parameter.
theorem cuts {S : Set Point} (convex : ConvexDomain S) : Continuity S := by
  rintro A _ B subB ⟨a, ha, before⟩
  rcases B.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact ⟨a, ha, by simp⟩
  let candidates := {t : ℝ | ∀ z ∈ B, Bet a (mix a y t) z}
  have closed : IsClosed candidates := by
    have description : candidates =
        ⋂ z ∈ B, mix a y ⁻¹' (mix a z '' Icc (0 : ℝ) 1) := by
      ext t
      simp only [candidates, mem_setOf_eq, Bet, mem_iInter, mem_preimage, mem_image, eq_comm]
    rw [description]
    apply isClosed_iInter
    intro z
    apply isClosed_iInter
    intro _
    exact (isCompact_Icc.image (show Continuous (mix a z) by unfold mix; fun_prop)).isClosed.preimage
      (show Continuous (mix a y) by unfold mix; fun_prop)
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ candidates :=
    ⟨left_mem_Icc.mpr zero_le_one, fun z _ => ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩⟩
  obtain ⟨t, ⟨unit, admissible⟩, greatest⟩ :=
    (isCompact_Icc.inter_right closed).exists_isMaxOn ⟨0, zero⟩ continuous_id.continuousOn
  refine ⟨_, convex _ ha _ (subB hy) t unit, ?_⟩
  intro x hx z hz
  obtain ⟨s, bounds, rfl⟩ := before x hx y hy
  have order : s ≤ t := greatest (show s ∈ Icc (0 : ℝ) 1 ∩ candidates from
    ⟨bounds, before _ hx⟩)
  exact later (earlier bounds.1 order) (admissible z hz)

-- An affine bisector is a line. On it, one of the coordinate
-- projections is injective. Use that projection to order three points.
private theorem orderedOnLine {F : Point → ℝ} (coord : Point → ℝ)
    (linear : ∀ a b t, F (mix a b t) = (1-t)*F a + t*F b)
    (interpolates : ∀ a b t, coord (mix a b t) = (1-t)*coord a + t*coord b)
    (separates : ∀ x y, F x = 0 → F y = 0 → coord x = coord y → x = y)
    {a b c : Point} (ha : F a = 0) (hb : F b = 0) (hc : F c = 0) :
    Collinear a b c := by
  have between {x y z : Point} (hx : F x = 0) (hy : F y = 0) (hz : F z = 0)
      (first : coord x ≤ coord y) (second : coord y ≤ coord z) : Bet x y z := by
    rcases (first.trans second).eq_or_lt with equal | less
    · refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
      rw [mix_zero]
      exact separates y x hy hx (by linarith)
    have pos := sub_pos.mpr less
    refine ⟨(coord y - coord x)/(coord z - coord x),
      ⟨div_nonneg (sub_nonneg.mpr first) pos.le, (div_le_one pos).mpr (by linarith)⟩,
      separates y _ hy ?_ ?_⟩
    · rw [linear, hx, hz]
      ring
    rw [interpolates]
    field_simp [pos.ne']
    ring
  rcases le_total (coord a) (coord b) with ab | ba
  · rcases le_total (coord b) (coord c) with bc | cb
    · exact Or.inl (between ha hb hc ab bc)
    rcases le_total (coord a) (coord c) with ac | ca
    · exact Or.inr (Or.inl (between ha hc hb ac cb).reverse)
    exact Or.inr (Or.inr (between hc ha hb ca ab))
  rcases le_total (coord c) (coord b) with cb | bc
  · exact Or.inl (between hc hb ha cb ba).reverse
  rcases le_total (coord c) (coord a) with ca | ac
  · exact Or.inr (Or.inl (between hb hc ha bc ca))
  exact Or.inr (Or.inr (between hb ha hc ba ac).reverse)

theorem bisector {a b c : Point} (u v w : ℝ)
    (proper : ∃ p : Point, u*p.1 + v*p.2 + w ≠ 0)
    (ha : u*a.1 + v*a.2 + w = 0) (hb : u*b.1 + v*b.2 + w = 0)
    (hc : u*c.1 + v*c.2 + w = 0) : Collinear a b c := by
  let F := fun x : Point => u*x.1 + v*x.2 + w
  have linear (x y : Point) (t : ℝ) : F (mix x y t) = (1-t)*F x + t*F y := by
    simp only [F, mix]
    ring
  by_cases first : u = 0
  · have second : v ≠ 0 := by
      obtain ⟨p, nonzero⟩ := proper
      intro zero
      simp [first, zero] at ha nonzero
      exact nonzero ha
    refine orderedOnLine Prod.fst linear (fun _ _ _ => rfl) ?_ ha hb hc
    intro x y hx hy same
    simp only [F] at hx hy
    apply Prod.ext same
    apply mul_left_cancel₀ second
    rw [same] at hx
    linarith
  refine orderedOnLine Prod.snd linear (fun _ _ _ => rfl) ?_ ha hb hc
  intro x y hx hy same
  simp only [F] at hx hy
  refine Prod.ext (mul_left_cancel₀ first ?_) same
  rw [same] at hx
  linarith

-- To continue the ray AB, take the point B+s(B−A).
def beyond (a b : Point) (s : ℝ) := mix a b (1+s)

theorem extendBet (a b : Point) {s : ℝ} (nonnegative : 0 ≤ s) : Bet a b (beyond a b s) := by
  have pos : 0 < 1+s := by linarith
  refine ⟨1/(1+s), ⟨by positivity, (div_le_one pos).mpr (by linarith)⟩, ?_⟩
  ext <;> simp only [beyond, mix] <;> field_simp [pos.ne'] <;> ring

theorem continueFrom {a b c : Point} (between : Bet a b c) (different : a ≠ b) :
    ∃ s, 0 ≤ s ∧ c = beyond a b s := by
  obtain ⟨t, ⟨nonnegative, atMost⟩, rfl⟩ := between
  rcases nonnegative.eq_or_lt with zero | pos
  · simp [← zero] at different
  refine ⟨(1-t)/t, div_nonneg (sub_nonneg.mpr atMost) pos.le, ?_⟩
  ext <;> simp only [beyond, mix] <;> field_simp [pos.ne'] <;> ring

-- Squared Euclidean separation also serves to compare points of the disk.
def separation (a b : Point) := (a.1 - b.1)^2 + (a.2 - b.2)^2

theorem separation_nonneg (a b : Point) : 0 ≤ separation a b := by
  unfold separation
  positivity

theorem separation_pos {a b : Point} (different : a ≠ b) : 0 < separation a b := by
  unfold separation
  by_cases first : a.1 = b.1
  · have second : a.2 - b.2 ≠ 0 := sub_ne_zero.mpr (fun same => different (Prod.ext first same))
    positivity
  have nonzero := sub_ne_zero.mpr first
  positivity

end
end Zorich.MathematicalAnalysis1.Chapter02.Tarski

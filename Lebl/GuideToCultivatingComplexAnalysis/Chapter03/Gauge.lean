import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Smoothing

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Set Filter
open scoped Topology

namespace Gauge

/-- A tagged subdivision records its sum. Each tag belongs to its cell,
whose two ends lie strictly inside the ball prescribed by the gauge
at that tag. The point case has zero contribution. -/
inductive TaggedSum (δ f : ℝ → ℝ) : ℝ → ℝ → ℝ → Prop
  | point (a : ℝ) : TaggedSum δ f a a 0
  | cell {x y : ℝ} (t : ℝ) (tag : t ∈ Icc x y)
      (left : t - x < δ t) (right : y - t < δ t) :
      TaggedSum δ f x y (f t * (y - x))
  | join {x y z u v : ℝ} (l : TaggedSum δ f x y u) (r : TaggedSum δ f y z v) :
      TaggedSum δ f x z (u + v)

def HasIntegral (f : ℝ → ℝ) (a b v : ℝ) : Prop :=
  a ≤ b ∧ ∀ ε > (0 : ℝ), ∃ δ : ℝ → ℝ, (∀ t ∈ Icc a b, 0 < δ t) ∧
    ∀ s, TaggedSum δ f a b s → |s - v| < ε

variable {f F δ : ℝ → ℝ} {a b i j : ℝ}

lemma TaggedSum.ordered (h : TaggedSum δ f a b i) : a ≤ b := by
  induction h with
  | point => exact le_rfl
  | cell _ tag => exact tag.1.trans tag.2
  | join _ _ l r => exact l.trans r

/-- Cousin's lemma in one dimension. Reach the supremum of the
accessible endpoints by using it as the last tag. Unless this is b,
the same tag also permits another step to the right. -/
lemma subdivision (f : ℝ → ℝ) (le : a ≤ b) (positive : ∀ t ∈ Icc a b, 0 < δ t) :
    ∃ s, TaggedSum δ f a b s := by
  let S := {x ∈ Icc a b | ∃ s, TaggedSum δ f a x s}
  have start : a ∈ S := ⟨left_mem_Icc.mpr le, 0, .point a⟩
  have bounded : b ∈ upperBounds S := fun _ hx => hx.1.2
  let t := sSup S
  have stop : t ∈ Icc a b :=
    ⟨le_csSup ⟨b, bounded⟩ start, csSup_le ⟨a, start⟩ bounded⟩
  have radius := positive t stop
  obtain ⟨x, hx, close⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨a, start⟩)
    (show t - δ t < sSup S from sub_lt_self _ radius)
  have xt : x ≤ t := le_csSup ⟨b, bounded⟩ hx
  obtain ⟨u, first⟩ := hx.2
  have endCell : TaggedSum δ f x t (f t * (t - x)) :=
    .cell t ⟨xt, le_rfl⟩ (by linarith) (by linarith)
  have reached := first.join endCell
  rcases stop.2.eq_or_lt with eq | lt
  · rw [← eq]
    exact ⟨_, reached⟩
  obtain ⟨y, ty, small⟩ := exists_between (lt_min lt (lt_add_of_pos_right t radius))
  have next : TaggedSum δ f t y (f t * (y - t)) :=
    .cell t ⟨le_rfl, ty.le⟩ (by linarith) (by linarith [(lt_min_iff.mp small).2])
  have member : y ∈ S := ⟨⟨stop.1.trans ty.le, (lt_min_iff.mp small).1.le⟩,
    _, reached.join next⟩
  exact (ty.not_ge (le_csSup ⟨b, bounded⟩ member)).elim

lemma TaggedSum.enlarge {η : ℝ → ℝ} (h : TaggedSum δ f a b i)
    (le : ∀ x, δ x ≤ η x) : TaggedSum η f a b i := by
  induction h with
  | point x => exact .point x
  | cell t tag left right => exact .cell t tag (left.trans_le (le t)) (right.trans_le (le t))
  | join _ _ l r => exact l.join r

lemma HasIntegral.unique (h : HasIntegral f a b i) (k : HasIntegral f a b j) : i = j := by
  by_contra ne
  have positive := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨δ, pos, left⟩ := h.2 _ positive
  obtain ⟨η, large, right⟩ := k.2 _ positive
  obtain ⟨s, sum⟩ := subdivision (δ := fun x => min (δ x) (η x)) f h.1
    (fun x hx => lt_min (pos x hx) (large x hx))
  have first := left s (sum.enlarge fun x => min_le_left _ _)
  have last := right s (sum.enlarge fun x => min_le_right _ _)
  rw [abs_sub_comm] at first
  linarith [abs_sub_le i s j]

/-- Each derivative controls the two increments at the ends of a cell
tagged at its own base point. Their errors add with a factor equal to
the cell width, so adjacent cells telescope without a bound on f. -/
lemma fundamental (le : a ≤ b)
    (d : ∀ t ∈ Icc a b, HasDerivWithinAt F (f t) (Icc a b) t) :
    HasIntegral f a b (F b - F a) := by
  refine ⟨le, fun ε pos => ?_⟩
  let η := ε / (b - a + 1)
  have length : 0 ≤ b - a := sub_nonneg.mpr le
  have small : 0 < η := by unfold η; positivity
  have budget : η * (b - a) < ε := by
    have eq : η * (b - a + 1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have localControl (t : ℝ) : ∃ r > 0, t ∈ Icc a b → ∀ x ∈ Icc a b, |x-t| < r →
      |F x - F t - (x-t)*f t| ≤ η * |x-t| := by
    by_cases member : t ∈ Icc a b
    · obtain ⟨r, good, near⟩ := Metric.mem_nhdsWithin_iff.mp
        ((d t member).isLittleO.def small)
      refine ⟨r, good, fun _ x hx close => ?_⟩
      simpa only [mem_setOf_eq, Real.norm_eq_abs, smul_eq_mul] using
        near (show x ∈ Metric.ball t r ∩ Icc a b from
          ⟨Metric.mem_ball.mpr (by rwa [Real.dist_eq]), hx⟩)
    exact ⟨1, one_pos, fun h => (member h).elim⟩
  choose δ positive control using localControl
  refine ⟨δ, fun t _ => positive t, fun s sum => ?_⟩
  suffices estimate : ∀ {x y v}, TaggedSum δ f x y v → a ≤ x → y ≤ b →
      |v - (F y - F x)| ≤ η * (y-x) from
    (estimate sum le_rfl le_rfl).trans_lt budget
  intro x y v tagged
  induction tagged with
  | point => simp
  | @cell x y t tag left right =>
    intro ax yb
    have inside := control t ⟨ax.trans tag.1, tag.2.trans yb⟩
    have low := inside x ⟨ax, tag.1.trans (tag.2.trans yb)⟩
      (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr tag.1)]; exact left)
    have high := inside y ⟨(ax.trans tag.1).trans tag.2, yb⟩
      (by rw [abs_of_nonneg (sub_nonneg.mpr tag.2)]; exact right)
    rw [abs_of_nonpos (sub_nonpos.mpr tag.1), abs_le] at low
    rw [abs_of_nonneg (sub_nonneg.mpr tag.2), abs_le] at high
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | @join x y z u v l r ih jh =>
    intro ax zb
    have first := abs_le.mp (ih ax (r.ordered.trans zb))
    have last := abs_le.mp (jh (ax.trans l.ordered) zb)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Gauge

-- Each closed piece uses its own one-sided endpoint velocities.
inductive GaugePieces (γ : ℝ → ℂ) (f : ℂ → ℂ) : ℝ → ℝ → ℂ → Prop
  | arc {a b : ℝ} {z : ℂ} (h : a < b) (v : ℝ → ℂ)
      (d : ∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t)
      (i : ∀ L : ℂ →L[ℝ] ℝ, Gauge.HasIntegral (fun t => L (f (γ t)*v t)) a b (L z)) :
      GaugePieces γ f a b z
  | join {a b c : ℝ} {z w : ℂ} : GaugePieces γ f a b z → GaugePieces γ f b c w →
      GaugePieces γ f a c (z+w)

theorem p061_l66 {a b : ℝ} {γ : ℝ → ℂ} {f F : ℂ → ℂ} {U : Set ℂ}
    (h : Pieces true γ a b) (m : MapsTo γ (Icc a b) U) (k : Primitive F f U) :
    GaugePieces γ f a b (F (γ b)-F (γ a)) := by
  induction h with
  | arc l v c j D _ =>
    have d := p052_l25 l c j D
    refine .arc l v d (fun L => ?_)
    rw [map_sub]
    apply Gauge.fundamental l.le (F := fun t => L (F (γ t)))
    intro t ht
    have q := (k _ (m ht)).scomp_hasDerivWithinAt t (d t ht)
    simpa [Function.comp_def,smul_eq_mul,mul_comm] using
      L.hasFDerivAt.comp_hasDerivWithinAt t q
  | @join a b c A B i j =>
    have u := i (m.mono_left (Icc_subset_Icc le_rfl B.lt.le))
    have v := j (m.mono_left (Icc_subset_Icc A.lt.le le_rfl))
    convert GaugePieces.join u v using 1
    abel
abbrev GaugeEndpointFormula := @p061_l66

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03

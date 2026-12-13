import Bruckner.ElementaryRealAnalysis.Chapter07.BesicovitchCurve
import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.LeftRightNhds

/-! PDF 462:7–9 (printed 440). A continuous function with no unilateral
derivative, even as an extended real. We work from the right and reflect the
entire subdivision for the left. Half-open intervals assign a vertex to the
piece that runs *away* from it on the side under consideration. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology

namespace Besicovitch

variable {f : ℝ → ℝ} {x a b p q : ℝ} {s : Bool}

private theorem Arc.osc (h : Arc f a b p q) {u v : ℝ} (hu : u ∈ Icc a b)
    (hv : v ∈ Icc a b) : |f u - f v| ≤ height p q := by
  obtain ⟨l, r⟩ := h.within u hu
  obtain ⟨l', r'⟩ := h.within v hv
  unfold height
  rcases le_total p q with hp | hp
  · simp only [min_eq_left hp, max_eq_right hp] at l r l' r'
    rw [abs_of_nonneg (sub_nonneg.mpr hp), abs_le]
    constructor <;> linarith
  · simp only [min_eq_right hp, max_eq_left hp] at l r l' r'
    rw [abs_of_nonpos (sub_nonpos.mpr hp), abs_le]
    constructor <;> linarith

private theorem cover_triple {R : Edges} (h : Triple R s a b p q) (hx : x ∈ Ico a b) :
    ∃ t c d r w, R t c d r w ∧ x ∈ Ico c d ∧ height r w = height p q := by
  obtain ⟨u, v, t, _, _, _, h₁, h₂, h₃, _, _⟩ := h
  rcases lt_or_ge x u with hu | hu
  · exact ⟨_, _, _, _, _, h₁, ⟨hx.1, hu⟩, rfl⟩
  rcases lt_or_ge x v with hv | hv
  · exact ⟨_, _, _, _, _, h₂, ⟨hu, hv⟩, height_swap _ _⟩
  exact ⟨_, _, _, _, _, h₃, ⟨hv, hx.2⟩, rfl⟩

variable (S : Scheme f)

private def Covers (x : ℝ) : Prop :=
  ∃ s a b p q, S.edge s a b p q ∧ x ∈ Ico a b

-- Any condition that can be passed to one child holds at arbitrarily
-- small scales. In particular it cannot keep a fixed endpoint beyond x.
private theorem tiny (P : Edges) (init : ∃ s a b p q, S.edge s a b p q ∧ P s a b p q)
    (step : ∀ {s a b p q}, S.edge s a b p q → P s a b p q →
      ∃ t c d r w, S.edge t c d r w ∧ P t c d r w ∧ height r w = height p q / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s a b p q, S.edge s a b p q ∧ P s a b p q ∧ height p q < ε := by
  have aux (n : ℕ) :
      ∃ s a b p q, S.edge s a b p q ∧ P s a b p q ∧ height p q ≤ (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero =>
      obtain ⟨s, a, b, p, q, e, h⟩ := init
      exact ⟨s, a, b, p, q, e, h, by rw [pow_zero]; exact (S.arc e).bound⟩
    | succ n ih =>
      obtain ⟨s, a, b, p, q, e, h, hh⟩ := ih
      obtain ⟨t, c, d, r, w, e', h', he⟩ := step e h
      exact ⟨t, c, d, r, w, e', h', by rw [he, pow_succ]; linarith⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨s, a, b, p, q, e, h, hh⟩ := aux n
  exact ⟨s, a, b, p, q, e, h, hh.trans_lt hn⟩

private theorem cannot_stay (P : Edges) {B : ℝ} (hxB : x < B)
    (init : ∃ s a p q, S.edge s a B p q ∧ a ≤ x ∧ P s a B p q)
    (step : ∀ {s a p q}, S.edge s a B p q → a ≤ x → P s a B p q →
      ∃ t c r w, S.edge t c B r w ∧ c ≤ x ∧ P t c B r w ∧ height r w = height p q / 2) :
    False := by
  obtain ⟨s, a, p, q, e, hx, h⟩ := init
  have H := tiny S (fun s a b p q => b = B ∧ a ≤ x ∧ P s a b p q)
    ⟨s, a, B, p, q, e, rfl, hx, h⟩ (by
      rintro t c d r w he ⟨rfl, hc, hp⟩
      obtain ⟨t', c', r', w', he', hc', hp', h'⟩ := step he hc hp
      exact ⟨t', c', _, r', w', he', ⟨rfl, hc', hp'⟩, h'⟩) (sub_pos.mpr hxB)
  obtain ⟨t, c, d, r, w, he, ⟨hd, hc, _⟩, hh⟩ := H
  linarith [(S.arc he).width]

private theorem small_edge (C : Covers S x) {ε : ℝ} (hε : 0 < ε) :
    ∃ s a b p q, S.edge s a b p q ∧ x ∈ Ico a b ∧ height p q < ε :=
  tiny S (fun _ a b _ _ => x ∈ Ico a b) C (by
    intro s a b p q e hx
    obtain ⟨hl, hr⟩ := S.split e
    rcases lt_or_ge x ((a + b) / 2) with hm | hm
    · obtain ⟨t, c, d, r, w, he, hy, hh⟩ := cover_triple hl (x := x) ⟨hx.1, hm⟩
      exact ⟨t, c, d, r, w, he, hy, hh.trans (height_left p q)⟩
    · obtain ⟨t, c, d, r, w, he, hy, hh⟩ := cover_triple hr (x := x) ⟨hm, hx.2⟩
      exact ⟨t, c, d, r, w, he, hy, hh.trans (height_right p q)⟩) hε

private theorem near (C : Covers S x) {B : ℝ} (hB : x < B) :
    ∃ s a b p q, S.edge s a b p q ∧ x ∈ Ico a b ∧ b < B := by
  obtain ⟨s, a, b, p, q, e, hx, hh⟩ := small_edge S C (sub_pos.mpr hB)
  exact ⟨s, a, b, p, q, e, hx, by linarith [(S.arc e).width, hx.1]⟩

private theorem right_interval {P : ℝ → Prop} (h : ∀ᶠ y in 𝓝[>] x, P y) :
    ∃ B, x < B ∧ ∀ y ∈ Ioc x B, P y := by
  obtain ⟨B, hxB, hP⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (show {y | P y} ∈ 𝓝[>] x from h)
  exact ⟨B, hxB, fun _ hy => hP hy⟩

private theorem right_continuous (C : Covers S x) : ContinuousWithinAt f (Ioi x) x := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, a, b, p, q, e, hx, hh⟩ := small_edge S C hε
  filter_upwards [Ioc_mem_nhdsGT hx.2] with y hy
  rw [Real.dist_eq]
  exact ((S.arc e).osc ⟨hx.1.trans hy.1.le, hy.2⟩ ⟨hx.1, hx.2.le⟩).trans_lt hh

/-! A finite right derivative would approximate *all* the heights in a small
right interval by a single affine function. A complete last traversal in that
interval has a turn of height one fourth of the parent height, which is too
large for such an approximation. -/

private theorem turn (e : S.edge s a b p q) :
    ∃ u v, a < u ∧ u < v ∧ v < b ∧ f v = f a ∧ |f u - f a| = height p q / 2 := by
  obtain ⟨u, v, _, hu, huv, hv, e₁, _, e₃, _, _⟩ := (S.split e).1
  refine ⟨u, v, hu, huv, by linarith [(S.arc e).lt], ?_, ?_⟩
  · exact (S.arc e₃).start.trans (S.arc e₁).start.symm
  · rw [(S.arc e₁).finish, (S.arc e₁).start]
    exact height_left p q

private theorem affine_turn {d B y u v ε : ℝ} (hy : x < y) (hu : y < u)
    (hv : u < v) (hb : v ≤ B) (he : f v = f y)
    (h : ∀ z ∈ Ioc x B, |f z - f x - d * (z - x)| < ε) : |f u - f y| < 2 * ε := by
  obtain ⟨l, r⟩ := abs_lt.mp (h y ⟨hy, hu.le.trans (hv.le.trans hb)⟩)
  obtain ⟨l', r'⟩ := abs_lt.mp (h u ⟨hy.trans hu, hv.le.trans hb⟩)
  obtain ⟨l'', r''⟩ := abs_lt.mp (h v ⟨(hy.trans hu).trans hv, hb⟩)
  rw [he] at l'' r''
  rw [abs_lt]
  rcases le_total 0 d with hd | hd
  · have hu' := mul_le_mul_of_nonneg_left (sub_le_sub_right hu.le x) hd
    have hv' := mul_le_mul_of_nonneg_left (sub_le_sub_right hv.le x) hd
    constructor <;> linarith
  · have hu' := mul_le_mul_of_nonpos_left (sub_le_sub_right hu.le x) hd
    have hv' := mul_le_mul_of_nonpos_left (sub_le_sub_right hv.le x) hd
    constructor <;> linarith

private theorem no_finite (C : Covers S x) (d : ℝ) (ht : Tendsto (slope f x) (𝓝[>] x) (𝓝 d)) :
    False := by
  have hlim := Metric.tendsto_nhds.mp ht (1 / 16) (by norm_num)
  obtain ⟨B, hxB, hB⟩ := right_interval hlim
  obtain ⟨s, a, b, p, q, e, hx, hb⟩ := near S C hxB
  refine cannot_stay S (fun _ _ _ _ _ => True) hx.2 ⟨s, a, p, q, e, hx.1, trivial⟩ ?_
  intro t c r w E hc _
  obtain ⟨_, y, _, _, _, _, _, _, last, _, _⟩ := (S.split E).2
  refine ⟨_, _, _, _, last, ?_, trivial, height_right r w⟩
  apply le_of_not_gt
  intro hy
  obtain ⟨u, v, hu, hv, hvb, he, hh⟩ := turn S last
  rw [height_right] at hh
  have herr (z : ℝ) (hz : z ∈ Ioc x b) :
      |f z - f x - d * (z - x)| < height r w / 16 := by
    have hd : dist (slope f x z) d < 1 / 16 := hB z ⟨hz.1, hz.2.trans hb.le⟩
    rw [Real.dist_eq] at hd
    have heq : f z - f x - d * (z - x) = (slope f x z - d) * (z - x) := by
      rw [sub_mul, slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hz.1.ne')]
    rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hz.1)]
    linarith [mul_lt_mul_of_pos_right hd (sub_pos.mpr hz.1), hz.2, (S.arc E).width]
  linarith [affine_turn hy hu hv hvb.le he herr, (S.arc E).width, (S.arc E).lt]

/-! On a strict one-sided extremum the first two traversals of a half
are impossible: both enclosing levels will be visited again. The last
traversal has right priority from then on. -/

private def Strict (f : ℝ → ℝ) (x B : ℝ) : Prop :=
  (∀ y ∈ Ioc x B, f x < f y) ∨ (∀ y ∈ Ioc x B, f y < f x)

private theorem Strict.restrict {B : ℝ} (h : Strict f x B) (hb : b ≤ B) : Strict f x b := by
  rcases h with h | h
  · exact Or.inl fun y hy => h y ⟨hy.1, hy.2.trans hb⟩
  · exact Or.inr fun y hy => h y ⟨hy.1, hy.2.trans hb⟩

private theorem strict_last (h : Triple S.edge s a b p q) (hx : x ∈ Ico a b)
    (hs : Strict f x b) :
    ∃ v, S.edge true v b p q ∧ v ≤ x ∧
      (s = true → (b - a) * (1 + height p q) ≤ (b - v) * (1 + 2 * height p q)) := by
  obtain ⟨u, v, t, _, _, hv, e₁, e₂, e₃, hr, _⟩ := h
  refine ⟨v, e₃, ?_, hr⟩
  apply le_of_not_gt
  intro hlt
  have hf : f x ∈ Icc (min p q) (max p q) := by
    rcases le_total x u with hu | hu
    · exact (S.arc e₁).within x ⟨hx.1, hu⟩
    · rw [min_comm, max_comm]
      exact (S.arc e₂).within x ⟨hu, hlt.le⟩
  rw [← (S.arc e₃).start, ← (S.arc e₃).finish] at hf
  rcases hs with hs | hs
  · exact (not_lt_of_ge hf.1) (lt_min (hs v ⟨hlt, hv.le⟩) (hs b ⟨hx.2, le_rfl⟩))
  · exact (not_lt_of_ge hf.2) (max_lt (hs v ⟨hlt, hv.le⟩) (hs b ⟨hx.2, le_rfl⟩))

private def Budget (K a b p q : ℝ) : Prop := height p q * (1 + height p q) ≤ K * (b - a)

private theorem inherit_budget {K w z h : ℝ} (hk : 0 < K) (hh : 0 < h)
    (cap : h * (1 + h) ≤ K * w)
    (part : w / 2 * (1 + h / 2) ≤ z * (1 + h)) :
    h / 2 * (1 + h / 2) ≤ K * z := by
  apply le_of_mul_le_mul_right _ (show 0 < 1 + h by linarith)
  calc
    _ = h * (1 + h) * ((1 + h / 2) / 2) := by ring
    _ ≤ K * w * ((1 + h / 2) / 2) := mul_le_mul_of_nonneg_right cap (by linarith)
    _ = K * (w / 2 * (1 + h / 2)) := by ring
    _ ≤ K * (z * (1 + h)) := mul_le_mul_of_nonneg_left part hk.le
    _ = _ := by ring

private theorem prefer (e : S.edge s a b p q) (hx : x ∈ Ico a b) (hs : Strict f x b) :
    ∃ c d r w, S.edge true c d r w ∧ x ∈ Ico c d ∧ d ≤ b ∧
      height r w = height p q / 2 ∧ (d = b ∨ x < (a + b) / 2) ∧
      (s = true → ∀ K, 0 < K → Budget K a b p q → Budget K c d r w) := by
  have hh := (sub_pos.mpr (S.arc e).lt).trans_le (S.arc e).width
  have hm : (a + b) / 2 ≤ b := by linarith [(S.arc e).lt]
  rcases lt_or_ge x ((a + b) / 2) with h | h
  · obtain ⟨v, he, hv, hr⟩ := strict_last S (S.split e).1 (x := x) ⟨hx.1, h⟩ (hs.restrict hm)
    refine ⟨_, _, _, _, he, ⟨hv, h⟩, hm, height_left p q, Or.inr h, ?_⟩
    intro ht K hk cap
    unfold Budget
    rw [height_left]
    apply inherit_budget hk hh cap
    have hw := hr ht
    rw [height_left, show (a + b) / 2 - a = (b - a) / 2 by ring,
      show 2 * (height p q / 2) = height p q by ring] at hw
    exact hw
  · obtain ⟨v, he, hv, hr⟩ := strict_last S (S.split e).2 (x := x) ⟨h, hx.2⟩ hs
    refine ⟨_, _, _, _, he, ⟨hv, hx.2⟩, le_rfl, height_right p q, Or.inl rfl, ?_⟩
    intro ht K hk cap
    unfold Budget
    rw [height_right]
    apply inherit_budget hk hh cap
    have hw := hr ht
    rw [height_right, show b - (a + b) / 2 = (b - a) / 2 by ring,
      show 2 * (height p q / 2) = height p q by ring] at hw
    exact hw

private theorem no_infinite (C : Covers S x)
    (ht : Tendsto (slope f x) (𝓝[>] x) atTop ∨ Tendsto (slope f x) (𝓝[>] x) atBot) :
    False := by
  have signed : ∃ B, x < B ∧ Strict f x B := by
    rcases ht with ht | ht
    · obtain ⟨B, hb, h⟩ := right_interval (ht.eventually (eventually_gt_atTop 0))
      refine ⟨B, hb, Or.inl ?_⟩
      intro y hy
      have hq : 0 < slope f x y := h y hy
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hy.1)] at hq
      linarith
    · obtain ⟨B, hb, h⟩ := right_interval (ht.eventually (eventually_lt_atBot 0))
      refine ⟨B, hb, Or.inr ?_⟩
      intro y hy
      have hq : slope f x y < 0 := h y hy
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hy.1)] at hq
      linarith
  obtain ⟨B, hxB, hs⟩ := signed
  obtain ⟨s, a, b, p, q, e, hx, hb⟩ := near S C hxB
  obtain ⟨c, d, r, w, he, hy, hd, _, _, _⟩ := prefer S e hx (hs.restrict hb.le)
  let K := height r w * (1 + height r w) / (d - c)
  have hw := sub_pos.mpr (S.arc he).lt
  have hh := hw.trans_le (S.arc he).width
  have hk : 0 < K := div_pos (mul_pos hh (by linarith)) hw
  have cap : Budget K c d r w := by
    unfold Budget K
    rw [div_mul_cancel₀ _ hw.ne']
  have large : ∀ᶠ y in 𝓝[>] x, 2 * K < |slope f x y| := by
    rcases ht with ht | ht
    · exact (ht.eventually (eventually_gt_atTop (2 * K))).mono
        fun _ h => h.trans_le (le_abs_self _)
    · filter_upwards [ht.eventually (eventually_lt_atBot (-(2 * K)))] with y h
      have hneg := neg_lt_neg h
      rw [neg_neg] at hneg
      exact hneg.trans_le (neg_le_abs _)
  obtain ⟨D, hxD, hD⟩ := right_interval large
  obtain ⟨t, u, v, z, j, ev, ⟨ht', hv, hvB, hvK⟩, hvh⟩ :=
    tiny S (fun s a b p q => s = true ∧ x ∈ Ico a b ∧ b ≤ B ∧ Budget K a b p q)
      ⟨true, c, d, r, w, he, rfl, hy, hd.trans hb.le, cap⟩ (by
        rintro t u v z j E ⟨ht', hx', hB', hK'⟩
        obtain ⟨c', d', r', w', he', hy', hd', hh', _, carry⟩ :=
          prefer S E hx' (hs.restrict hB')
        exact ⟨true, c', d', r', w', he', ⟨rfl, hy', hd'.trans hB', carry ht' K hk hK'⟩, hh'⟩)
      (sub_pos.mpr hxD)
  have hvD : v < D := by linarith [(S.arc ev).width, hv.1]
  have big : 2 * K < |slope f x v| := hD v ⟨hv.2, hvD.le⟩
  rw [slope_def_field, abs_div, abs_of_pos (sub_pos.mpr hv.2), lt_div_iff₀ (sub_pos.mpr hv.2)] at big
  refine cannot_stay S (fun s a b p q => s = true ∧ Budget K a b p q) hv.2
    ⟨t, u, z, j, ev, hv.1, ht', hvK⟩ ?_
  rintro t' a' p' q' E ha' ⟨ht'', cap'⟩
  obtain ⟨c', d', r', w', he', hy', _, hh', where', carry⟩ :=
    prefer S E (x := x) ⟨ha', hv.2⟩ (hs.restrict hvB)
  rcases where' with hstay | hmid
  · subst d'
    exact ⟨true, c', r', w', he', hy'.1, ⟨rfl, carry ht'' K hk cap'⟩, hh'⟩
  · have hosc := (S.arc E).osc (u := v) (v := x) (right_mem_Icc.mpr (S.arc E).lt.le) ⟨ha', hv.2.le⟩
    have htime := mul_lt_mul_of_pos_left (show v - a' < 2 * (v - x) by linarith) hk
    unfold Budget at cap'
    nlinarith only [big, hosc, htime, cap', sq_nonneg (height p' q')]

private theorem no_right (C : Covers S x) (d : EReal)
    (h : Tendsto (fun y => (slope f x y : EReal)) (𝓝[>] x) (𝓝 d)) : False := by
  cases d with
  | bot => exact no_infinite S C (Or.inr (EReal.tendsto_coe_nhds_bot_iff.mp h))
  | coe d => exact no_finite S C d (EReal.tendsto_coe.mp h)
  | top => exact no_infinite S C (Or.inl (EReal.tendsto_coe_nhds_top_iff.mp h))

private theorem both (C : Covers S x) (L : Covers S.reflect (-x)) :
    ContinuousAt f x ∧ (¬ ∃ d, HasRightDerivativeOn f d univ x) ∧
      (¬ ∃ d, HasLeftDerivativeOn f d univ x) := by
  have negL : Tendsto (fun y : ℝ => -y) (𝓝[<] x) (𝓝[>] (-x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).neg,
      eventually_nhdsWithin_of_forall fun _ hy => neg_lt_neg (mem_Iio.mp hy)⟩
  have negR : Tendsto (fun y : ℝ => -y) (𝓝[>] (-x)) (𝓝[<] x) := by
    have ht : Tendsto (fun y : ℝ => -y) (𝓝[>] (-x)) (𝓝[<] (- -x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).neg,
        eventually_nhdsWithin_of_forall fun _ hy => neg_lt_neg (mem_Ioi.mp hy)⟩
    rwa [neg_neg] at ht
  refine ⟨continuousAt_iff_continuous_left'_right'.mpr ⟨?_, right_continuous S C⟩, ?_, ?_⟩
  · simpa only [ContinuousWithinAt, Function.comp_apply, neg_neg, Function.comp_def] using
      (right_continuous S.reflect L).tendsto.comp negL
  · rintro ⟨d, _, _, h⟩
    rw [univ_inter] at h
    exact no_right S C d h
  · rintro ⟨d, _, _, h⟩
    rw [univ_inter] at h
    refine no_right S.reflect L (-d) ((h.comp negR).neg.congr' ?_)
    apply Eventually.of_forall
    intro y
    simp only [Function.comp_apply, Pi.neg_apply, slope_def_field, neg_neg, ← EReal.coe_neg]
    rw [show -y - x = -(y - -x) by ring, div_neg, neg_neg]

theorem curve_at (x : ℝ) :
    ContinuousAt curve x ∧ (¬ ∃ d, HasRightDerivativeOn curve d univ x) ∧
      (¬ ∃ d, HasLeftDerivativeOn curve d univ x) := by
  refine both (scheme curve) ⟨_, _, _, _, _, unit_edge ⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩ ?_
  refine ⟨_, _, _, _, _, (scheme curve).reflect_edge (unit_edge (⌈x⌉ - 1)), ?_, ?_⟩
  · rw [Int.cast_sub, Int.cast_one]
    linarith [Int.le_ceil x]
  · rw [Int.cast_sub, Int.cast_one]
    linarith [Int.ceil_lt_add_one x]

end Besicovitch

theorem p462_l07 :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ x : ℝ,
      (¬ ∃ d : EReal, HasRightDerivativeOn f d univ x) ∧
      (¬ ∃ d : EReal, HasLeftDerivativeOn f d univ x) :=
  ⟨Besicovitch.curve, continuous_iff_continuousAt.mpr fun x => (Besicovitch.curve_at x).1,
    fun x => (Besicovitch.curve_at x).2⟩

abbrev ContinuousWithNoFiniteOrInfiniteOneSidedDerivative := p462_l07

end Bruckner.ElementaryRealAnalysis.Chapter07

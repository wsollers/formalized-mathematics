import Bruckner.ElementaryRealAnalysis.Chapter13.PeanoEuler
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UniformSpace.HeineCantor

/-! §13.12.6, Figure 13.8 and (34)–(35). Shrink the horizontal sides *after*
bounding the field, so the full double cone over the projection fits in the
original rectangle. No regularity of the field beyond continuity is used. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter04 Chapter08 Filter Set Topology

variable {f : ℝ × ℝ → ℝ} {c y r M ε δ : ℝ} {u : ℕ → ℝ} {n : ℕ}

abbrev p925_l16_rectangle (c y r M : ℝ) :=
  Icc (c - r) (c + r) ×ˢ Icc (y - M * r) (y + M * r)

abbrev PeanoRectangle := p925_l16_rectangle

structure Peano.Box (f : ℝ × ℝ → ℝ) (c y r M : ℝ) : Prop where
  radius : 0 < r
  one : 1 ≤ M
  cont : ContinuousOn f (PeanoRectangle c y r M)
  bound : ∀ z ∈ PeanoRectangle c y r M, |f z| ≤ M

theorem p925_l16 {D : Set (ℝ × ℝ)} (ho : IsOpen D) (hf : ContinuousOn f D)
    (hc : (c, y) ∈ D) :
    ∃ r M, Peano.Box f c y r M ∧ PeanoRectangle c y r M ⊆ D := by
  obtain ⟨d, hd, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hc)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (c, y) d).exists_bound_of_continuousOn (hf.mono hs)
  let M := max 1 C
  have hm : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := zero_lt_one.trans_le hm
  let r := d / M
  have hr : 0 < r := div_pos hd hM
  have he : M * r = d := mul_div_cancel₀ d hM.ne'
  have hrd : r ≤ d := (le_mul_of_one_le_left hr.le hm).trans_eq he
  have hsub : PeanoRectangle c y r M ⊆ Metric.closedBall (c, y) d := by
    rintro ⟨x, z⟩ ⟨⟨ha, hb⟩, ⟨hu, hv⟩⟩
    simp only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨r, M, ⟨hr, hm, hf.mono (hsub.trans hs), fun z hz => ?_⟩, hsub.trans hs⟩
  simpa only [Real.norm_eq_abs] using (hC z (hsub hz)).trans (le_max_right 1 C)

abbrev PeanoCenteredRectangleAndBound := @p925_l16

def p925_l18 (c y r M : ℝ) : Set (ℝ × ℝ) :=
  PeanoRectangle c y r M ∩ {z | |z.2 - y| ≤ M * |z.1 - c|}

abbrev PeanoWedge := p925_l18

namespace Peano.Box

theorem pos (h : Box f c y r M) : 0 < M := zero_lt_one.trans_le h.one

theorem mem (h : Box f c y r M) {x z : ℝ} (hx : x ∈ Icc (c - r) (c + r))
    (hz : |z - y| ≤ M * |x - c|) : (x, z) ∈ PeanoWedge c y r M := by
  have hxr : |x - c| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hl, hu⟩ := abs_le.mp (hz.trans (mul_le_mul_of_nonneg_left hxr h.pos.le))
  exact ⟨⟨hx, by constructor <;> linarith⟩, hz⟩

theorem right (h : Box f c y r M) : c < c + r := lt_add_of_pos_right _ h.radius

theorem widen (h : Box f c y r M) :
    Icc c (c + r) ⊆ Icc (c - r) (c + r) :=
  Icc_subset_Icc (sub_le_self _ h.radius.le) le_rfl

end Peano.Box

theorem figure_13_8 (h : Peano.Box f c y r M) :
    Prod.fst '' PeanoWedge c y r M = Icc (c - r) (c + r) ∧
      ∀ x ∈ Icc (c - r) (c + r), ∀ z, (x, z) ∈ PeanoWedge c y r M ↔
        |z - y| ≤ M * |x - c| := by
  refine ⟨Subset.antisymm ?_ ?_, fun _ hx _ => ⟨fun hz => hz.2, h.mem hx⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.1.1
  · intro x hx
    refine ⟨(x, y), h.mem hx ?_, rfl⟩
    simpa only [sub_self, abs_zero] using mul_nonneg h.pos.le (abs_nonneg (x - c))

abbrev PeanoConeAndItsProjection := @figure_13_8

/-- Merely intersecting an arbitrary centered rectangle with the cone
does not shorten its projection. Even arbitrarily fine meshes cannot fix
the resulting escape for the constant field one. -/
theorem p926_l32_counterexample :
    let R := Icc (-2 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1
    let W := R ∩ {z : ℝ × ℝ | |z.2 - 0| ≤ 1 * |z.1 - 0|}
    let F := fun _ : ℝ × ℝ => (1 : ℝ)
    Continuous F ∧ (∀ z ∈ R, |F z| ≤ 1) ∧ Prod.fst '' W = Icc (-2 : ℝ) 2 ∧
      ∀ n u, IntervalPartition 0 2 n u → (2, EulerPolygon F 0 u n 2) ∉ W := by
  intro R W F
  refine ⟨continuous_const, fun _ _ => by norm_num [F], Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.1.1
  · intro x hx
    refine ⟨(x, 0), ⟨⟨hx, by norm_num [Set.mem_Icc]⟩, ?_⟩, rfl⟩
    change |(0 : ℝ) - 0| ≤ 1 * |x - 0|
    simpa only [sub_zero, abs_zero, one_mul] using abs_nonneg x
  · intro n u hp hw
    let k := EulerPolygon F 0 u n
    have he (j : ℕ) (hj : j ≤ n) : k (u j) = u j := by
      induction j with
      | zero =>
        rw [hp.2.1]
        exact (p924_l17 hp F 0).2.1
      | succ j ih =>
        have hr : k (u (j + 1)) = k (u j) + 1 * (u (j + 1) - u j) :=
          p924_l13 hp F 0 hj
        rw [hr, ih (Nat.le_of_succ_le hj)]
        ring
    have hend := he n le_rfl
    rw [hp.2.2.1] at hend
    have hle : k 2 ≤ 1 := hw.1.2.2
    linarith

abbrev ArbitraryRectangleMayLoseEulerGraph := p926_l32_counterexample

theorem p925_l21 (h : Peano.Box f c y r M) :
    IsCompact (PeanoWedge c y r M) ∧ UniformContinuousOn f (PeanoWedge c y r M) := by
  have hk : IsCompact (PeanoWedge c y r M) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_snd.sub continuous_const).abs
        (continuous_const.mul (continuous_fst.sub continuous_const).abs))
  exact ⟨hk, hk.uniformContinuousOn_of_continuous (h.cont.mono inter_subset_left)⟩

abbrev CompactPeanoWedgeAndUniformContinuity := @p925_l21

theorem p925_l22 (h : Peano.Box f c y r M) (hε : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ PeanoWedge c y r M, ∀ w ∈ PeanoWedge c y r M,
      |z.1 - w.1| < δ → |z.2 - w.2| < δ → |f z - f w| < ε := by
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp (p925_l21 h).2 ε hε
  refine ⟨min d (1 / 2), ⟨lt_min hd (by norm_num), (min_le_right _ _).trans_lt
    (by norm_num)⟩, fun z hz w hw hx hy => ?_⟩
  rw [← Real.dist_eq]
  apply hu z hz w hw
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (hx.trans_le (min_le_left _ _)) (hy.trans_le (min_le_left _ _))

abbrev PeanoCoordinateModulus := @p925_l22

private theorem joinSlopeBounds {k : ℝ → ℝ} {a d b : ℝ} (had : a ≤ d) (hdb : d ≤ b)
    (hl : ∀ s ∈ Icc a d, ∀ t ∈ Icc a d, |k s - k t| ≤ M * |s - t|)
    (hr : ∀ s ∈ Icc d b, ∀ t ∈ Icc d b, |k s - k t| ≤ M * |s - t|) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |k s - k t| ≤ M * |s - t| := by
  have cross (s t : ℝ) (hs : s ∈ Icc a d) (ht : t ∈ Icc d b) :
      |k s - k t| ≤ M * |s - t| := by
    refine (abs_sub_le (k s) (k d) (k t)).trans ?_
    refine (add_le_add (hl s hs d ⟨had, le_rfl⟩) (hr d ⟨le_rfl, hdb⟩ t ht)).trans ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr ht.1),
      abs_of_nonpos (sub_nonpos.mpr (hs.2.trans ht.1))]
    exact le_of_eq (by ring)
  intro s hs t ht
  rcases le_total s d with hsd | hds <;> rcases le_total t d with htd | hdt
  · exact hl _ ⟨hs.1, hsd⟩ _ ⟨ht.1, htd⟩
  · exact cross _ _ ⟨hs.1, hsd⟩ ⟨hdt, ht.2⟩
  · rw [abs_sub_comm (k s), abs_sub_comm s]
    exact cross _ _ ⟨ht.1, htd⟩ ⟨hds, hs.2⟩
  · exact hr _ ⟨hds, hs.2⟩ _ ⟨hdt, ht.2⟩

theorem p926_l32_corrected (h : Peano.Box f c y r M) (hp : IntervalPartition c (c + r) n u) :
    let k := EulerPolygon f y u n
    (∀ x ∈ Icc c (c + r), (x, k x) ∈ PeanoWedge c y r M) ∧
    ∀ s ∈ Icc c (c + r), ∀ t ∈ Icc c (c + r), |k s - k t| ≤ M * |s - t| := by
  intro k
  obtain ⟨_, h0, he⟩ := p924_l17 hp f y
  have step (j : ℕ) (hj : j ≤ n) :
      ∀ s ∈ Icc c (u j), ∀ t ∈ Icc c (u j), |k s - k t| ≤ M * |s - t| := by
    induction j with
    | zero =>
      rw [hp.2.1, Icc_self]
      simp
    | succ j ih =>
      have hj' : j < n := hj
      have hu := hp.2.2.2 j hj'
      have hx := cellSubset hp hj' (left_mem_Icc.mpr hu.le)
      have hl := ih hj'.le
      have hb := hl (u j) ⟨hx.1, le_rfl⟩ c ⟨le_rfl, hx.1⟩
      change |k (u j) - k c| ≤ _ at hb
      have hk0 : k c = y := h0
      rw [hk0] at hb
      have hw := h.mem (h.widen hx) hb
      have hm : |f (u j, k (u j))| ≤ M := h.bound _ hw.1
      apply joinSlopeBounds hx.1 hu.le hl
      intro s hs t ht
      have hd : k s - k t = f (u j, k (u j)) * (s - t) := by
        have hks : k s = k (u j) + f (u j, k (u j)) * (s - u j) := he j hj' s hs
        have hkt : k t = k (u j) + f (u j, k (u j)) * (t - u j) := he j hj' t ht
        rw [hks, hkt]
        ring
      rw [hd, abs_mul]
      exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  have hk := step n le_rfl
  rw [hp.2.2.1] at hk
  refine ⟨fun x hx => h.mem (h.widen hx) ?_, hk⟩
  have hb := hk x hx c (left_mem_Icc.mpr h.right.le)
  have hk0 : k c = y := h0
  rwa [hk0] at hb

abbrev EulerGraphsInWedgeAndSlopeBound := @p926_l32_corrected

theorem p926_l37 (hp : IntervalPartition c (c + r) n u) {x : ℝ} (hx : x ∈ Icc c (c + r))
    (hne : x ∉ u '' Iic n) :
    ∃ i < n, x ∈ Ioo (u i) (u (i + 1)) := by
  rw [(p268_l06 hp).1] at hx
  obtain ⟨i, hi, hs, ht⟩ := mem_iUnion₂.mp hx
  exact ⟨i, hi, hs.lt_of_ne (fun e => hne ⟨i, hi.le, e⟩),
    ht.lt_of_ne (fun e => hne ⟨i + 1, hi, e.symm⟩)⟩

abbrev EulerNonvertexInsideSomeCell := @p926_l37

theorem p926_l39 (h : Peano.Box f c y r M) (hp : IntervalPartition c (c + r) n u)
    (hm : MeshBelow n u (δ / M)) {i : ℕ} (hi : i < n) {x : ℝ}
    (hx : x ∈ Icc (u i) (u (i + 1))) :
    let k := EulerPolygon f y u n
    |u i - x| < δ ∧ |k (u i) - k x| ≤ M * |u i - x| ∧ M * |u i - x| < δ := by
  have hle : |u i - x| ≤ u (i + 1) - u i := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact sub_le_sub hx.2 le_rfl
  have ht := (lt_div_iff₀ h.pos).mp (hle.trans_lt (hm i hi))
  rw [mul_comm] at ht
  have hs := cellSubset hp hi
  exact ⟨lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) h.one) ht,
    (p926_l32_corrected h hp).2 _ (hs ⟨le_rfl, hx.1.trans hx.2⟩) _ (hs hx), ht⟩

abbrev EulerCellVariationsBelowDelta := @p926_l39

theorem p927_l05 (h : Peano.Box f c y r M) (hp : IntervalPartition c (c + r) n u)
    (hm : MeshBelow n u (δ / M))
    (hu : ∀ z ∈ PeanoWedge c y r M, ∀ w ∈ PeanoWedge c y r M,
      |z.1 - w.1| < δ → |z.2 - w.2| < δ → |f z - f w| < ε)
    {x : ℝ} (hx : x ∈ Icc c (c + r)) (hne : x ∉ u '' Iic n) :
    let k := EulerPolygon f y u n
    HasDerivAt k (deriv k x) x ∧ ContinuousAt (deriv k) x ∧ |deriv k x - f (x, k x)| < ε := by
  intro k
  obtain ⟨i, hi, ht⟩ := p926_l37 hp hx hne
  have hd := p924_l19 hp f y hi ht
  have he : deriv k x = f (u i, k (u i)) := hd.deriv
  have hc : deriv k =ᶠ[𝓝 x] fun _ => f (u i, k (u i)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t hti
    exact (p924_l19 hp f y hi hti).deriv
  have hw := (p926_l32_corrected h hp).1
  obtain ⟨hs, hk, hl⟩ := p926_l39 h hp hm hi (Ioo_subset_Icc_self ht)
  rw [he]
  exact ⟨hd, (continuousAt_congr hc).mpr continuousAt_const,
    hu _ (hw _ (cellSubset hp hi (left_mem_Icc.mpr (hp.2.2.2 i hi).le))) _
      (hw _ hx) hs (hk.trans_lt hl)⟩

abbrev EulerDerivativeResidualOffVertices := @p927_l05

end Bruckner.ElementaryRealAnalysis.Chapter13

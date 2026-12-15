import Bartle.RealAnalysis.Chapter02.Absolute
import Bartle.RealAnalysis.Chapter08.Supremum
import Mathlib.Analysis.Oscillation
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace Bartle.RealAnalysis.AppendixC
noncomputable section
open Chapter05 Filter Metric Set Topology

variable {A U T : Set ℝ} {c x y ε r M : ℝ} {f : ℝ → ℝ}

abbrev definition_c_2 (f : ℝ → ℝ) (U : Set ℝ) := diam (f '' U)
abbrev W := definition_c_2

theorem oscBound (B : Bounded f A) (s : U ⊆ A) (hx : x ∈ U) (hy : y ∈ U) :
    |f x - f y| ≤ W f U := by
  rw [← Real.dist_eq]
  exact dist_le_diam_of_mem ((p141_l81.mp B).subset (image_mono s))
    (mem_image_of_mem f hx) (mem_image_of_mem f hy)

theorem oscLe (p : 0 ≤ ε) (h : ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ ε) : W f U ≤ ε := by
  apply diam_le_of_forall_dist_le p
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [Real.dist_eq]
  exact h x hx y hy

theorem p360_l47 (B : Bounded f A) (s : U ⊆ A) :
    W f U = sSup (image2 (fun x y => |f x - f y|) U U) := by
  rcases U.eq_empty_or_nonempty with rfl|⟨z, hz⟩
  · simp [W, definition_c_2]
  have b : BddAbove (image2 (fun x y => |f x - f y|) U U) := by
    refine ⟨W f U, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact oscBound B s hx hy
  apply le_antisymm
  · apply oscLe ((abs_nonneg (f z - f z)).trans (le_csSup b ⟨z, hz, z, hz, rfl⟩))
    exact fun x hx y hy => le_csSup b ⟨x, hx, y, hy, rfl⟩
  apply csSup_le ⟨_, mem_image2_of_mem hz hz⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact oscBound B s hx hy

theorem p360_l50 (B : Bounded f A) (s : U ⊆ A) :
    W f U = sSup (image2 (fun x y => f x - f y) U U) := by
  rcases U.eq_empty_or_nonempty with rfl|⟨z, hz⟩
  · simp [W, definition_c_2]
  have upper : W f U ∈ upperBounds (image2 (fun x y => f x - f y) U U) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (le_abs_self _).trans (oscBound B s hx hy)
  have H (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
      f x - f y ≤ sSup (image2 (fun x y => f x - f y) U U) :=
    le_csSup ⟨_, upper⟩ ⟨x, hx, y, hy, rfl⟩
  refine le_antisymm (oscLe (by simpa using H z hz z hz) ?_)
    (csSup_le ⟨_, mem_image2_of_mem hz hz⟩ upper)
  exact fun x hx y hy => abs_le.mpr ⟨by linarith [H y hy x hx], H x hx y hy⟩

theorem p360_l51 (B : Bounded f A) (s : U ⊆ A) :
    W f U = sSup (f '' U) - sInf (f '' U) :=
  Real.diam_eq ((p141_l81.mp B).subset (image_mono s))

theorem oscMono (B : Bounded f A) (h : U ⊆ T) (s : T ⊆ A) : W f U ≤ W f T :=
  diam_mono (image_mono h) ((p141_l81.mp B).subset (image_mono s))

theorem oscTwice (hM : 0 ≤ M) (m : ∀ x ∈ A, |f x| ≤ M) (s : U ⊆ A) :
    W f U ≤ 2 * M := by
  apply oscLe (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM)
  intro x hx y hy
  linarith [abs_sub (f x) (f y), m x (s hx), m y (s hy)]

theorem p360_l53 (B : Bounded f A) (h : U ⊆ T) (s : T ⊆ A) :
    0 ≤ W f U ∧ W f U ≤ W f T ∧ W f T ≤ 2 * Chapter08.SupNorm A f :=
  ⟨diam_nonneg, oscMono B h s, oscTwice (Chapter08.supNonneg B)
    (fun _ hx => Chapter08.leSup B hx) s⟩

abbrev p360_l55 (A : Set ℝ) (c r : ℝ) := Chapter02.definition_2_2_7 c r ∩ A
abbrev V := p360_l55

theorem memV : x ∈ V A c r ↔ |x - c| < r ∧ x ∈ A :=
  and_congr (Chapter02.p045_l27 x c r).1 Iff.rfl

def definition_c_3 (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) :=
  sInf ((fun r => W f (V A c r)) '' Ioi (0 : ℝ))
abbrev pointOsc := definition_c_3

theorem localValues (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) :
    ((fun r => W f (V A c r)) '' Ioi (0 : ℝ)).Nonempty :=
  ⟨_, mem_image_of_mem _ (mem_Ioi.mpr zero_lt_one)⟩

theorem pointNonneg (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) : 0 ≤ pointOsc f A c := by
  apply le_csInf (localValues f A c)
  rintro _ ⟨r, _, rfl⟩
  exact diam_nonneg

theorem pointLe (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) (hr : 0 < r) :
    pointOsc f A c ≤ W f (V A c r) := by
  refine csInf_le ⟨0, ?_⟩ ⟨r, hr, rfl⟩
  rintro _ ⟨s, _, rfl⟩
  exact diam_nonneg

theorem belowRadius (h : pointOsc f A c < ε) : ∃ r > 0, W f (V A c r) < ε := by
  obtain ⟨_, ⟨r, hr, rfl⟩, t⟩ := exists_lt_of_csInf_lt (localValues f A c) h
  exact ⟨r, hr, t⟩

theorem p360_l60 (B : Bounded f A) (c : ℝ) :
    ENNReal.ofReal (pointOsc f A c) = oscillationWithin f A c := by
  have e (r : ℝ) : ENNReal.ofReal (W f (V A c r)) = ediam (f '' V A c r) := by
    have s : V A c r ⊆ A := inter_subset_right
    rw [p360_l51 B s, Real.ediam_eq ((p141_l81.mp B).subset (image_mono s))]
  apply le_antisymm
  · unfold oscillationWithin
    refine le_iInf fun U => le_iInf fun hU => ?_
    obtain ⟨r, hr, i⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.mem_map.mp hU)
    exact (ENNReal.ofReal_le_ofReal (pointLe f A c hr)).trans
      ((e r).le.trans (ediam_mono (image_subset_iff.mpr i)))
  by_contra! h
  obtain ⟨t, _, u, v⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨r, hr, w⟩ := belowRadius ((ENNReal.ofReal_lt_ofReal_iff'.mp u).1)
  have H : V A c r ∈ 𝓝[A] c := Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, Subset.rfl⟩
  have E : oscillationWithin f A c ≤ ediam (f '' V A c r) :=
    biInf_le ediam (image_mem_map H)
  exact v.not_ge (E.trans ((e r).ge.trans (ENNReal.ofReal_le_ofReal w.le)))

theorem p361_l03 (B : Bounded f A) (c : ℝ) :
    MonotoneOn (fun r => W f (V A c r)) (Ioi 0) ∧
    Tendsto (fun r => W f (V A c r)) (𝓝[>] 0) (𝓝 (pointOsc f A c)) := by
  have m : MonotoneOn (fun r => W f (V A c r)) (Ioi 0) := by
    intro r _ s _ h
    have i : V A c r ⊆ V A c s := fun _ hx => ⟨ball_subset_ball h hx.1, hx.2⟩
    exact oscMono B i inter_subset_right
  refine ⟨m, Metric.tendsto_nhdsWithin_nhds.mpr fun ε he => ?_⟩
  obtain ⟨r, hr, h⟩ := belowRadius (lt_add_of_pos_right (pointOsc f A c) he)
  refine ⟨r, hr, fun t ht d => ?_⟩
  change 0 < t at ht
  rw [Real.dist_eq, sub_zero, abs_of_pos ht] at d
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (pointLe f A c ht))]
  linarith [show W f (V A c t) ≤ W f (V A c r) from m ht hr d.le]

theorem p361_l09 (hc : c ∈ A) (C : ContinuousWithinAt f A c) (he : 0 < ε) :
    ∃ r > 0, (∀ x ∈ V A c r, |f x - f c| < ε / 2) ∧
      (∀ x ∈ V A c r, ∀ y ∈ V A c r, |f x - f y| < ε) ∧
      0 ≤ pointOsc f A c ∧ pointOsc f A c ≤ W f (V A c r) ∧ W f (V A c r) ≤ ε := by
  obtain ⟨r, hr, h⟩ := (definition_5_1_1 hc).mp C (ε / 2) (by positivity)
  have H (x) (hx : x ∈ V A c r) := h x hx.2 (memV.mp hx).1
  have D (x) (hx : x ∈ V A c r) (y) (hy : y ∈ V A c r) : |f x - f y| < ε := by
    have d := abs_sub_le (f x) (f c) (f y)
    rw [abs_sub_comm (f c) (f y)] at d
    linarith [H x hx, H y hy]
  exact ⟨r, hr, H, D, pointNonneg f A c, pointLe f A c hr,
    oscLe he.le (fun x hx y hy => (D x hx y hy).le)⟩

theorem p361_l12 (B : Bounded f A) (hc : c ∈ A) (h : pointOsc f A c = 0) (he : 0 < ε) :
    ∃ s > 0, W f (V A c s) < ε ∧ ∀ x ∈ V A c s, |f x - f c| < ε := by
  obtain ⟨s, hs, k⟩ := belowRadius (h.trans_lt he)
  have i : c ∈ V A c s := ⟨mem_ball_self hs, hc⟩
  exact ⟨s, hs, k, fun _ hx => (oscBound B inter_subset_right hx i).trans_lt k⟩

theorem lemma_c_4 (B : Bounded f A) (hc : c ∈ A) :
    ContinuousWithinAt f A c ↔ pointOsc f A c = 0 := by
  constructor
  · intro C
    refine le_antisymm ?_ (pointNonneg f A c)
    by_contra! h
    obtain ⟨_, _, _, _, _, l, u⟩ := p361_l09 hc C (half_pos h)
    linarith
  intro z
  apply (definition_5_1_1 hc).mpr
  intro ε he
  obtain ⟨s, hs, _, H⟩ := p361_l12 B hc z he
  exact ⟨s, hs, fun x hx d => H x (memV.mpr ⟨d, hx⟩)⟩

abbrev OscillationOnSet := @definition_c_2
abbrev AbsolutePairSupremum := @p360_l47
abbrev SignedPairSupremum := @p360_l50
abbrev OscillationByExtremes := @p360_l51
abbrev NestedOscillationBounds := @p360_l53
abbrev RelativeRadiusNeighborhood := @p360_l55
abbrev PointOscillation := @definition_c_3
abbrev FilterOscillationBridge := @p360_l60
abbrev RightLimitOfLocalDiameters := @p361_l03
abbrev HalfToleranceBall := @p361_l09
abbrev SmallBallFromZeroOscillation := @p361_l12
abbrev RelativeContinuityByOscillation := @lemma_c_4

end
end Bartle.RealAnalysis.AppendixC

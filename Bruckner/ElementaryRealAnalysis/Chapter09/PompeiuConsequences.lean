import Bruckner.ElementaryRealAnalysis.Chapter06.NullExercises
import Bruckner.ElementaryRealAnalysis.Chapter07.ConvexExercisesInflection
import Bruckner.ElementaryRealAnalysis.Chapter07.DerivativeContinuityNowhere
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannLebesgue
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannProperties
import Bruckner.ElementaryRealAnalysis.Chapter08.VolterraFTC
import Bruckner.ElementaryRealAnalysis.Chapter09.BaireContinuity
import Bruckner.ElementaryRealAnalysis.Chapter09.PompeiuInverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.Real.Irrational

/-! §9.7, PDF 606–608 (printed 584–586), Note 247 on PDF 614, and the
example promised in §8.9. Dense discontinuities alone would not exclude
Riemann integrability. Instead we tag every cell at a zero of the derivative. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Filter Set
open scoped Topology

noncomputable section

variable {q : ℕ → ℝ} {a b c d : ℝ}

abbrev p605_l37 := Chapter07.note_168
abbrev HistoricalContinuousExampleWithoutFiniteDerivatives := p605_l37

/-- Note 247 works on any subinterval. At the initial point we use the
zero-length convention; the other values come from ordinary tagged sums. -/
theorem note_247 {F f : ℝ → ℝ} (hi : Chapter08.RiemannIntegrable f a b)
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x)
    (hz : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → ∃ t ∈ Ioo u v, f t = 0) :
    ∀ x ∈ Icc a b, Chapter08.OrientedRiemannIntegral f a x (F x - F a) ∧
      F x - F a = Chapter08.IndefiniteIntegral f a x ∧ F x - F a = 0 := by
  intro x hx
  rcases hx.1.eq_or_lt with he | hax
  · subst x
    simp [Chapter08.OrientedRiemannIntegral, Chapter08.p492_l15, (Chapter08.p547_l48 hi).1]
  have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have hi' : Chapter08.RiemannIntegrable f a x :=
    ⟨_, (Chapter08.p547_l48 hi).2 x ⟨hax, hx.2⟩⟩
  have hI := Chapter08.theorem_8_27 (F := F) hi' (fun y hy => (hF y (hs hy)).mono hs)
  refine ⟨?_, (Chapter08.theorem_8_17_value hI).2, ?_⟩
  · rwa [Chapter08.OrientedRiemannIntegral, Chapter08.p492_l15, if_pos hax]
  by_contra hne
  obtain ⟨δ, hδ, hclose⟩ := hI.2 _ (abs_pos.mpr hne)
  obtain ⟨n, p, hp, hm⟩ := Chapter05.p344_l24 hax hδ
  have htag (i : ℕ) (hi : i < n) : ∃ t ∈ Icc (p i) (p (i + 1)), f t = 0 := by
    have hcell := Chapter08.cellSubset hp hi
    have hlt := hp.2.2.2 i hi
    obtain ⟨t, ht, he⟩ := hz _ _ (hcell (left_mem_Icc.mpr hlt.le)).1 hlt
      ((hcell (right_mem_Icc.mpr hlt.le)).2.trans hx.2)
    exact ⟨t, Ioo_subset_Icc_self ht, he⟩
  obtain ⟨t, ht, he⟩ := Chapter08.p533_l34 (n := n) (x := p) (fun _ z => f z = 0) htag
  have hsum : Chapter08.TaggedSum f n p t = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [he i (Finset.mem_range.mp hi), mul_zero]
  have h := hclose n p t hp hm ht
  rw [hsum, zero_sub, abs_neg] at h
  exact (lt_irrefl _) h

abbrev DenseZeroTagsForceEveryPrimitiveIncrementToVanish := @note_247

private theorem flatPointBetween (hq : PompeiuEnumeration q)
    (hc : PompeiuSeries q 0 ≤ c) (hcd : c < d) (hd : d ≤ PompeiuSeries q 1) :
    ∃ t ∈ Ioo c d, deriv (PompeiuInverse q) t = 0 := by
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hcd
  have hcl : x ∈ closure (PompeiuRationalImage q) := by
    rw [exercise_9_7_7 hq]
    exact ⟨hc.trans hx.1.le, hx.2.le.trans hd⟩
  obtain ⟨t, ht, htS⟩ := mem_closure_iff.mp hcl _ isOpen_Ioo hx
  exact ⟨t, ht, (exercise_9_7_10 hq t htS).deriv⟩

private theorem noIntegralOn {f : ℝ → ℝ} (hq : PompeiuEnumeration q)
    (hc : PompeiuSeries q 0 ≤ c) (hcd : c < d) (hd : d ≤ PompeiuSeries q 1)
    (he : EqOn f (deriv (PompeiuInverse q)) (Icc c d)) :
    ¬ Chapter08.RiemannIntegrable f c d := by
  intro hi
  have hs : Icc c d ⊆ PompeiuInterval q := Icc_subset_Icc hc hd
  have hF (x : ℝ) (hx : x ∈ Icc c d) :
      HasDerivWithinAt (PompeiuInverse q) (f x) (Icc c d) x := by
    rw [he hx]
    exact ((exercise_9_7_12 hq).2.1 x (hs hx)).1.hasDerivAt.hasDerivWithinAt
  have hz (u v : ℝ) (hu : c ≤ u) (huv : u < v) (hv : v ≤ d) :
      ∃ t ∈ Ioo u v, f t = 0 := by
    obtain ⟨t, ht, ht'⟩ := flatPointBetween hq (hc.trans hu) huv (hv.trans hd)
    exact ⟨t, ht, (he ⟨hu.trans ht.1.le, ht.2.le.trans hv⟩).trans ht'⟩
  have hinc := (note_247 hi hF hz d (right_mem_Icc.mpr hcd.le)).2.2
  have hlt := (exercise_9_7_9 hq).2 (hs (left_mem_Icc.mpr hcd.le))
    (hs (right_mem_Icc.mpr hcd.le)) hcd
  exact (sub_pos.mpr hlt).ne' hinc

theorem p606_l08 (hq : PompeiuEnumeration q) :
    ∀ c d : ℝ, PompeiuSeries q 0 ≤ c → c < d → d ≤ PompeiuSeries q 1 →
      ¬ Chapter08.RiemannIntegrable (deriv (PompeiuInverse q)) c d :=
  fun _ _ hc hcd hd => noIntegralOn hq hc hcd hd (fun _ _ => rfl)

abbrev PompeiuDerivativeNotRiemannIntegrableOnAnySubinterval := @p606_l08

theorem exercise_9_7_15 (hq : PompeiuEnumeration q) :
    ¬ Chapter08.RiemannIntegrable (deriv (PompeiuInverse q))
      (PompeiuSeries q 0) (PompeiuSeries q 1) :=
  p606_l08 hq _ _ le_rfl (exercise_9_7_6 hq).1 le_rfl

abbrev PompeiuDerivativeNotRiemannIntegrable := @exercise_9_7_15

/-- The same conclusion with the relative endpoint derivatives of `p606_l29`. -/
theorem p606_l31 (hq : PompeiuEnumeration q) :
    ¬ Chapter08.RiemannIntegrable (derivWithin (PompeiuInverse q) (PompeiuInterval q))
      (PompeiuSeries q 0) (PompeiuSeries q 1) :=
  noIntegralOn hq le_rfl (exercise_9_7_6 hq).1 le_rfl
    (fun x hx => ((exercise_9_7_12 hq).2.1 x hx).2)

abbrev PompeiuRelativeDerivativeNotRiemannIntegrable := @p606_l31

theorem p553_l04 :
    ∃ (F f : ℝ → ℝ) (a b : ℝ), a < b ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) ∧
      (∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) ∧
      ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → ¬ Chapter08.RiemannIntegrable f c d := by
  obtain ⟨q, hq⟩ := p606_l19_exists
  obtain ⟨_, hd, M, _, hb⟩ := exercise_9_7_12 hq
  refine ⟨PompeiuInverse q, deriv (PompeiuInverse q), PompeiuSeries q 0, PompeiuSeries q 1,
    (exercise_9_7_6 hq).1, fun x hx => (hd x hx).1.hasDerivAt.hasDerivWithinAt,
    ⟨M, ?_⟩, p606_l08 hq⟩
  intro x hx
  rw [abs_of_nonneg (hb x hx).1]
  exact (hb x hx).2

abbrev BoundedDerivativeNowhereRiemannIntegrable := p553_l04

theorem exercise_9_7_16 (hq : PompeiuEnumeration q) :
    ¬ Chapter06.IsNullSet {x ∈ PompeiuInterval q | deriv (PompeiuInverse q) x ≠ 0} := by
  intro hn
  have hab := (exercise_9_7_6 hq).1
  obtain ⟨_, hd, M, hM, hb⟩ := exercise_9_7_12 hq
  have hL : LipschitzOnWith ⟨M, hM.le⟩ (PompeiuInverse q) (PompeiuInterval q) := by
    refine (convex_Icc _ _).lipschitzOnWith_of_nnnorm_deriv_le
      (fun x hx => (hd x hx).1) ?_
    intro x hx
    change ‖deriv (PompeiuInverse q) x‖ ≤ M
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x hx).1]
    exact (hb x hx).2
  have hz : Chapter06.IsNullSet {x ∈ PompeiuInterval q |
      ¬ HasDerivWithinAt (PompeiuInverse q) 0 (PompeiuInterval q) x} := by
    refine Chapter06.exercise_6_8_1 ?_ hn
    rintro x ⟨hx, hx'⟩
    exact ⟨hx, fun he => hx' ((hd x hx).1.hasDerivAt.congr_deriv he).hasDerivWithinAt⟩
  obtain ⟨k, hk⟩ := Chapter08.p549_l40 hab.le hL hz
  have ha := left_mem_Icc.mpr hab.le
  have hb' := right_mem_Icc.mpr hab.le
  exact ((exercise_9_7_9 hq).2 ha hb' hab).ne ((hk _ ha).trans (hk _ hb').symm)

abbrev PompeiuNonzeroDerivativeSetIsNotNull := @exercise_9_7_16

private theorem continuityOutsideCountable {g : ℝ → ℝ} {S : Set ℝ} (hab : a < b)
    (hd : DifferentiableOn ℝ g (Ioo a b)) (hS : S.Countable) :
    ∃ x ∈ Ioo a b, x ∉ S ∧ ContinuousAt (deriv g) x := by
  let U := Ioo a b
  have ho : IsOpen U := isOpen_Ioo
  letI : BaireSpace U := ho.baireSpace
  letI : Nonempty U := (nonempty_Ioo.mpr hab).to_subtype
  have havoid : (⋂ y ∈ S, (Subtype.val : U → ℝ) ⁻¹' ({y}ᶜ : Set ℝ)) ∈ residual U := by
    refine (countable_bInter_mem hS).mpr fun y _ => ?_
    exact residual_of_dense_open (isOpen_compl_singleton.preimage continuous_subtype_val)
      ((dense_compl_singleton y).preimage ho.isOpenMap_subtype_val)
  obtain ⟨x, hx, he⟩ := (dense_of_mem_residual (inter_mem (corollary_9_40 hd).1 havoid)).nonempty
  refine ⟨x.val, x.property, ?_, hx⟩
  intro h
  have hne : x.val ∉ ({x.val} : Set ℝ) := mem_iInter₂.mp he x.val h
  exact hne rfl

/-- A single pair witnesses both assertions: at the irrational preimage
of this flat point a finite slope would make the identity have derivative zero. -/
theorem exercise_9_7_17 (hq : PompeiuEnumeration q) :
    ∃ x ∈ Ioo (PompeiuSeries q 0) (PompeiuSeries q 1),
      x ∉ PompeiuRationalImage q ∧ HasDerivAt (PompeiuInverse q) 0 x ∧
      ∃ t ∈ Icc (0 : ℝ) 1, Irrational t ∧ PompeiuSeries q t = x ∧
        Tendsto (slope (PompeiuSeries q) t) (𝓝[≠] t) atTop := by
  have hr : Chapter04.RationalPoints.Countable := countable_range ((↑) : ℚ → ℝ)
  have hS : (PompeiuRationalImage q).Countable :=
    (hr.mono inter_subset_right).image (PompeiuSeries q)
  obtain ⟨x, hx, hxS, hc⟩ := continuityOutsideCountable (exercise_9_7_6 hq).1
    ((exercise_9_7_12 hq).1.mono Ioo_subset_Icc_self) hS
  have hx' : x ∈ PompeiuInterval q := Ioo_subset_Icc_self hx
  have hcl : x ∈ closure (PompeiuRationalImage q) := by rwa [exercise_9_7_7 hq]
  have hz : deriv (PompeiuInverse q) x = 0 :=
    hc.continuousWithinAt.eq_const_of_mem_closure hcl
      (fun z hz => (exercise_9_7_10 hq z hz).deriv)
  have hflat := ((exercise_9_7_12 hq).2.1 x hx').1.hasDerivAt.congr_deriv hz
  rw [← (exercise_9_7_6 hq).2] at hx'
  obtain ⟨t, ht, he⟩ := hx'
  refine ⟨x, hx, hxS, hflat, t, ht, fun h => hxS ⟨t, ⟨ht, h⟩, he⟩, he, ?_⟩
  obtain ⟨_, _, hd⟩ := exercise_9_7_11 hq
  rcases hd t ht with ⟨d, _, hdt⟩ | htop
  · have hid : PompeiuInverse q ∘ PompeiuSeries q = id := funext (exercise_9_7_8 hq).1
    have hcomp := hflat.comp_of_eq t hdt he.symm
    rw [hid, zero_mul] at hcomp
    exact (zero_ne_one (hcomp.unique (hasDerivAt_id t))).elim
  · exact htop

abbrev IrrationalVerticalTangentAndFlatInverseOutsideRationalImage := @exercise_9_7_17

theorem exercise_9_7_18 (hq : PompeiuEnumeration q) {J : Set ℝ}
    (hJ : J ⊆ PompeiuInterval q) (hn : J.Nontrivial) :
    ¬ ConvexOn ℝ J (PompeiuInverse q) ∧ ¬ ConcaveOn ℝ J (PompeiuInverse q) := by
  obtain ⟨u, hu, v, hv, huv⟩ := hn.exists_lt
  have hd (x : ℝ) (hx : x ∈ J) := ((exercise_9_7_12 hq).2.1 x (hJ hx)).1
  have hno := p606_l08 hq u v (hJ hu).1 huv (hJ hv).2
  constructor
  · intro h
    have hs : Icc u v ⊆ J := h.1.ordConnected.out hu hv
    exact hno (Chapter08.corollary_8_20 huv
      (Or.inl (fun _ hx _ hy hxy => h.monotoneOn_deriv hd (hs hx) (hs hy) hxy)))
  · intro h
    have hs : Icc u v ⊆ J := h.1.ordConnected.out hu hv
    exact hno (Chapter08.corollary_8_20 huv
      (Or.inr (fun _ hx _ hy hxy => h.antitoneOn_deriv hd (hs hx) (hs hy) hxy)))

abbrev PompeiuInverseNeitherConvexNorConcaveOnAnyInterval := @exercise_9_7_18

/-- Only the tangent-crossing convention calls an interior flat point
an inflection. A change of curvature and a strict derivative extremum both
fail. None of the three two-sided tests admits an endpoint. -/
theorem exercise_9_7_18_inflection (hq : PompeiuEnumeration q) {x : ℝ}
    (hx : x ∈ PompeiuInterval q) (hz : deriv (PompeiuInverse q) x = 0) :
    ¬ Chapter07.InflectionA (PompeiuInverse q) (PompeiuSeries q 0) (PompeiuSeries q 1) x ∧
    ¬ Chapter07.InflectionB (PompeiuInverse q) (PompeiuSeries q 0) (PompeiuSeries q 1) x ∧
    (Chapter07.InflectionC (PompeiuInverse q) (PompeiuSeries q 0) (PompeiuSeries q 1) x ↔
      x ∈ Ioo (PompeiuSeries q 0) (PompeiuSeries q 1)) := by
  have hB : ¬ Chapter07.InflectionB (PompeiuInverse q)
      (PompeiuSeries q 0) (PompeiuSeries q 1) x := by
    rintro ⟨l, hl, r, hr, h⟩
    obtain ⟨y, hy, he⟩ := flatPointBetween hq hl.1 hl.2 hx.2
    have hy' : y ∈ Ioo l r := ⟨hy.1, hy.2.trans hr.1⟩
    rcases h with h | h
    · exact (h y hy' hy.2.ne).ne (he.trans hz.symm)
    · exact (h y hy' hy.2.ne).ne (hz.trans he.symm)
  refine ⟨fun h => hB (Chapter07.exercise_7_10_14_a
    ((exercise_9_7_12 hq).1.mono Ioo_subset_Icc_self) h), hB, ?_⟩
  constructor
  · rintro ⟨l, hl, r, hr, _⟩
    exact ⟨hl.1.trans_lt hl.2, hr.1.trans_le hr.2⟩
  · intro hi
    have hm := (exercise_9_7_9 hq).2
    refine ⟨PompeiuSeries q 0, ⟨le_rfl, hi.1⟩, PompeiuSeries q 1,
      ⟨hi.2, le_rfl⟩, Or.inr ⟨?_, ?_⟩⟩
    · intro y hy
      simpa only [hz, zero_mul, add_zero] using
        (hm ⟨hy.1.le, hy.2.le.trans hx.2⟩ hx hy.2).le
    · intro y hy
      simpa only [hz, zero_mul, add_zero] using
        (hm hx ⟨hx.1.trans hy.1.le, hy.2.le⟩ hy.1).le

abbrev PompeiuFlatPointsCrossTheTangentWithoutCurvatureChange := @exercise_9_7_18_inflection

end

end Bruckner.ElementaryRealAnalysis.Chapter09

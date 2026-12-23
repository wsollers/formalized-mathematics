import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Boundary
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Reparametrization
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Crossings
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Set Filter Metric Bornology Chapter03
open scoped Topology

theorem p117_l16 {x y : ℝ → ℝ} {a v : ℝ} (dx : ContDiffAt ℝ 1 x a)
    (dy : ContDiffAt ℝ 1 y a) (d : HasDerivAt x v a) (n : v ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ 1 g (x a) ∧ (∀ᶠ t in 𝓝 a, y t = g (x t)) ∧
      ∀ᶠ u in 𝓝 (x a), ∃ t, x t = u ∧ y t = g u := by
  have e := d.hasFDerivAt_equiv n
  let F := dx.toOpenPartialHomeomorph x e one_ne_zero
  have b : a ∈ F.source := dx.mem_toOpenPartialHomeomorph_source e one_ne_zero
  have i : F.symm (x a) = a := F.left_inv b
  have k : ContDiffAt ℝ 1 F.symm (x a) := dx.to_localInverse e one_ne_zero
  refine ⟨y ∘ F.symm,(show ContDiffAt ℝ 1 y (F.symm (x a)) by rw [i]; exact dy).comp _ k,?_,?_⟩
  · filter_upwards [F.open_source.mem_nhds b] with t ht
    exact congrArg y (F.left_inv ht).symm
  · filter_upwards [F.open_target.mem_nhds (F.map_source b)] with u hu
    exact ⟨_,F.right_inv hu,rfl⟩
abbrev RegularCoordinateChart := @p117_l16

theorem p117_l43 {D : Set ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (c : IsPreconnected D) (a : ContinuousOn f D) (b : ContinuousOn g D)
    (h : ∀ t ∈ D, f t ≠ g t) (m : x ∈ D) (l : f x < g x) : ∀ t ∈ D, f t < g t := by
  intro t ht
  by_contra! w
  obtain ⟨u,i,e⟩ := c.intermediate_value m ht (a.sub b)
    (show (0:ℝ) ∈ Icc (f x-g x) (f t-g t) from ⟨sub_nonpos.mpr l.le,sub_nonneg.mpr w⟩)
  exact h u i (sub_eq_zero.mp e)
abbrev BranchOrderAtCusp := @p117_l43

def p119_l03 (q v : ℂ) (_ : v ≠ 0) := (fun r : ℝ => q + r • v) '' Ici 0
abbrev RayFrom := p119_l03

def TwoSided (K : Set ℂ) :=
  ∀ p ∈ K, ∃ W L R : Set ℂ, IsOpen W ∧ p ∈ W ∧ IsPreconnected L ∧ IsPreconnected R ∧
    W \ K = L ∪ R ∧ W ∩ K ⊆ closure L ∧ W ∩ K ⊆ closure R

variable {K : Set ℂ} {x y : ℂ}

lemma componentFrontier (k : IsClosed K) (h : x ∉ K) :
    frontier (connectedComponentIn Kᶜ x) ⊆ K := by
  intro p hp
  by_contra b
  obtain ⟨r,l,m⟩ := Metric.mem_nhds_iff.mp (k.isOpen_compl.mem_nhds b)
  obtain ⟨z,i,j⟩ := mem_closure_iff_nhds.mp hp.1 _ (ball_mem_nhds _ l)
  apply hp.2
  rw [connectedComponentIn_eq j]
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ l)
    ((convex_ball _ _).isPreconnected.subset_connectedComponentIn i m))

private lemma spread {W S : Set ℂ} (m : S ⊆ W \ K) (c : IsPreconnected S)
    (e : W ∩ K ⊆ closure S) {z : ℂ} (u : z ∈ S) (v : z ∈ connectedComponentIn Kᶜ x) :
    W ∩ K ⊆ closure (connectedComponentIn Kᶜ x) := by
  rw [connectedComponentIn_eq v]
  exact e.trans (closure_mono (c.subset_connectedComponentIn u fun _ h => (m h).2))

theorem p119_l31 (k : IsClosed K) (c : IsConnected K) (s : TwoSided K) (h : x ∉ K) :
    frontier (connectedComponentIn Kᶜ x) = K := by
  let C := connectedComponentIn Kᶜ x
  have n : C ≠ univ := by
    obtain ⟨z,hz⟩ := c.nonempty
    intro e
    exact connectedComponentIn_subset _ _ (show z ∈ C by rw [e]; trivial) hz
  obtain ⟨p,hp⟩ := nonempty_frontier_iff.mpr
    (show C.Nonempty ∧ C ≠ univ from ⟨⟨x,mem_connectedComponentIn h⟩,n⟩)
  refine Subset.antisymm (componentFrontier k h) ?_
  intro t ht
  have r : p ∈ closure C → t ∈ closure C := by
    apply c.isPreconnected.induction₂' (fun u v => u ∈ closure C → v ∈ closure C)
      _ _ (componentFrontier k h hp) ht
    · intro u hu
      obtain ⟨W,L,R,o,a,b,d,e,f,g⟩ := s u hu
      have lift (v : ℂ) (i : v ∈ W) (j : v ∈ closure C) : W ∩ K ⊆ closure C := by
        obtain ⟨z,w,l⟩ := mem_closure_iff_nhds.mp j _ (o.mem_nhds i)
        have m : z ∈ W \ K := ⟨w,connectedComponentIn_subset _ _ l⟩
        rw [e] at m
        exact m.elim (fun x => spread (e.symm ▸ subset_union_left) b f x l)
          (fun y => spread (e.symm ▸ subset_union_right) d g y l)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds a),self_mem_nhdsWithin] with v i j
      exact ⟨fun z => lift u a z ⟨i,j⟩,fun z => lift v i z ⟨a,hu⟩⟩
    · exact fun _ _ _ _ _ _ i j => j ∘ i
  exact ⟨r hp.1,fun j => connectedComponentIn_subset _ _ (interior_subset j) ht⟩
abbrev PropagateComponentFrontier := @p119_l31

theorem p119_l39 (k : IsClosed K) (c : IsConnected K) (s : TwoSided K) :
    ∃ L R : Set ℂ, ∀ z ∉ K, connectedComponentIn Kᶜ z = L ∨ connectedComponentIn Kᶜ z = R := by
  obtain ⟨p,hp⟩ := c.nonempty
  obtain ⟨W,L,R,o,a,b,d,e,_,_⟩ := s p hp
  let extend := fun D : Set ℂ => ⋃ z ∈ D, connectedComponentIn Kᶜ z
  have same {D : Set ℂ} (h : IsPreconnected D) (m : D ⊆ W \ K)
      {z : ℂ} (i : z ∈ D) : connectedComponentIn Kᶜ z = extend D := by
    refine Subset.antisymm (subset_iUnion₂_of_subset z i Subset.rfl) ?_
    apply iUnion₂_subset
    intro x hx
    exact (connectedComponentIn_eq
      (h.subset_connectedComponentIn i (show D ⊆ Kᶜ from fun _ n => (m n).2) hx)).symm.subset
  refine ⟨extend L,extend R,fun z hz => ?_⟩
  have t : p ∈ frontier (connectedComponentIn Kᶜ z) := by rw [p119_l31 k c s hz]; exact hp
  obtain ⟨w,i,j⟩ := mem_closure_iff_nhds.mp t.1 _ (o.mem_nhds a)
  have m : w ∈ W \ K := ⟨i,connectedComponentIn_subset _ _ j⟩
  rw [connectedComponentIn_eq j]
  rw [e] at m
  exact m.imp (same b (e.symm ▸ subset_union_left)) (same d (e.symm ▸ subset_union_right))
abbrev AtMostTwoSides := @p119_l39

open Complex MeasureTheory
open scoped Real
variable {a b : ℝ} {γ : ℝ → ℂ}

-- Omit the finitely many joins and the critical values of the height on each arc.
private lemma exceptionalHeights (path : Pieces true γ a b) :
    ∃ bad : Set ℝ, volume bad = 0 ∧
      ∀ t ∈ Icc a b, (γ t).im ∉ bad →
        t ∈ Ioo a b ∧ ∃ v, HasDerivAt γ v t ∧ v.im ≠ 0 := by
  induction path with
  | @arc a b _ velocity _ _ tangent _ =>
    let horizontal := {t ∈ Ioo a b | (velocity t).im = 0}
    let height := fun t => (γ t).im
    have criticalNull : volume (height '' horizontal) = 0 := by
      apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
        (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) volume
      · intro t ht
        have vertical : HasDerivAt height (velocity t).im t :=
          imCLM.hasFDerivAt.comp_hasDerivAt t (tangent t ht.1)
        rw [ht.2] at vertical
        simpa using vertical.hasFDerivAt.hasFDerivWithinAt (s := horizontal)
      · simp
    refine ⟨{height a, height b} ∪ height '' horizontal,
      measure_union_null ((Set.finite_singleton _).insert _ |>.measure_zero volume) criticalNull, ?_⟩
    intro t ht regular
    have inside : t ∈ Ioo a b := by
      refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
      · rintro rfl
        exact regular (.inl (by simp [height]))
      · rintro rfl
        exact regular (.inl (by simp [height]))
    exact ⟨inside, velocity t, tangent t inside,
      fun flat => regular (.inr ⟨t, ⟨inside, flat⟩, rfl⟩)⟩
  | @join a c b left right first second =>
    obtain ⟨L, nullL, goodL⟩ := first
    obtain ⟨R, nullR, goodR⟩ := second
    refine ⟨L ∪ R, measure_union_null nullL nullR, ?_⟩
    intro t ht regular
    rcases le_total t c with before | after
    · obtain ⟨inside, tangent⟩ := goodL t ⟨ht.1, before⟩ (fun h => regular (.inl h))
      exact ⟨⟨inside.1, inside.2.trans (Pieces.lt right)⟩, tangent⟩
    · obtain ⟨inside, tangent⟩ := goodR t ⟨after, ht.2⟩ (fun h => regular (.inr h))
      exact ⟨⟨(Pieces.lt left).trans inside.1, inside.2⟩, tangent⟩

-- If the trace lay on one horizontal line, a real coordinate strictly between
-- the starting value and an interior value would occur on both subarcs.
private lemma heightVaries (loop : SimpleLoop γ a b) :
    ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, (γ s).im < (γ t).im := by
  by_contra! flat
  have span := Pieces.lt loop.1.1
  obtain ⟨c, ac, cb⟩ := exists_between span
  have start := left_mem_Icc.mpr span.le
  have mid : c ∈ Icc a b := ⟨ac.le, cb.le⟩
  have same (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      (γ s).im = (γ t).im := le_antisymm (flat t ht s hs) (flat s hs t ht)
  have distinct : (γ a).re ≠ (γ c).re := by
    intro equal
    exact ac.ne' (loopInterior loop c ⟨ac, cb⟩ a start
      (Complex.ext equal (same a c start mid)).symm)
  have realCont := continuous_re.comp_continuousOn (p052_l28 loop.1.1)
  let x := ((γ a).re + (γ c).re) / 2
  have between : x ∈ uIcc (γ a).re (γ c).re := by
    rw [mem_uIcc]
    rcases distinct.lt_or_gt with h | h
    · left; unfold x; constructor <;> linarith
    · right; unfold x; constructor <;> linarith
  obtain ⟨s, hs, es⟩ := intermediate_value_uIcc
    (a := a) (b := c) (realCont.mono (by rw [uIcc_of_le ac.le]; exact Icc_subset_Icc_right cb.le))
    between
  rw [loop.1.2] at between
  obtain ⟨t, ht, et⟩ := intermediate_value_uIcc
    (a := b) (b := c) (realCont.mono (by rw [uIcc_of_ge cb.le]; exact Icc_subset_Icc_left ac.le))
    between
  rw [uIcc_of_le ac.le] at hs
  rw [uIcc_of_ge cb.le] at ht
  change (γ s).re = x at es
  change (γ t).re = x at et
  have interior : s ∈ Ioo a c := by
    refine ⟨hs.1.lt_of_ne ?_, hs.2.lt_of_ne ?_⟩ <;> intro eq <;> subst s <;>
      unfold x at es <;> apply distinct <;> linarith
  have hst := loop.2 ⟨interior.1, hs.2.trans cb.le⟩ ⟨ac.trans_le ht.1, ht.2⟩
    (Complex.ext (es.trans et.symm)
      (same s t ⟨hs.1, hs.2.trans cb.le⟩ ⟨ac.le.trans ht.1, ht.2⟩))
  exact (interior.2.trans_le ht.1).ne hst

private lemma firstCrossing (loop : SimpleLoop γ a b) :
    ∃ q : ℂ, ∃ t ∈ Ioo a b, (γ t - q).re < 0 ∧ (γ t - q).im = 0 ∧
      (∃ v, HasDerivAt γ v t ∧ v.im ≠ 0) ∧
      ∀ s ∈ Icc a b, s ≠ t → γ s - q ∈ Slit := by
  let height := fun s => (γ s).im
  let position := fun s => (γ s).re
  have heightCont : ContinuousOn height (Icc a b) :=
    continuous_im.comp_continuousOn (p052_l28 loop.1.1)
  have positionCont : ContinuousOn position (Icc a b) :=
    continuous_re.comp_continuousOn (p052_l28 loop.1.1)
  obtain ⟨bad, negligible, regular⟩ := exceptionalHeights loop.1.1
  obtain ⟨u, hu, w, hw, rising⟩ := heightVaries loop
  have existsHeight : ¬ Ioo (height u) (height w) ⊆ bad := by
    intro covered
    have emptyMeasure := measure_mono_null covered negligible
    rw [Real.volume_Ioo] at emptyMeasure
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr rising)).ne' emptyMeasure
  obtain ⟨y, between, good⟩ := not_subset.mp existsHeight
  obtain ⟨s, hs, hit⟩ := isPreconnected_Icc.intermediate_value hu hw heightCont
    (Ioo_subset_Icc_self between)
  let level := Icc a b ∩ height ⁻¹' {y}
  have compact : IsCompact level := isCompact_Icc.of_isClosed_subset
    (heightCont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht, leftmost⟩ := compact.exists_isMinOn ⟨s, hs, hit⟩
    (positionCont.mono inter_subset_left)
  have crosses : height t = y := ht.2
  have avoids : height t ∉ bad := crosses.symm ▸ good
  obtain ⟨inside, v, tangent, transverse⟩ := regular t ht.1 avoids
  -- The height derivative isolates the first crossing. Compactness then
  -- leaves a genuine gap before the next intersection, if there is one.
  have vertical : HasDerivAt height v.im t := imCLM.hasFDerivAt.comp_hasDerivAt t tangent
  have isolated : ∀ᶠ r in 𝓝[≠] t, height r ≠ y := vertical.eventually_ne transverse
  obtain ⟨V, openV, contains, unique⟩ := mem_nhdsWithin.mp isolated
  have gap : ∃ x, position t < x ∧ ∀ s ∈ level, s ≠ t → x < position s := by
    by_cases another : (level \ V).Nonempty
    · obtain ⟨r, hr, next⟩ := (compact.diff openV).exists_isMinOn another
        (positionCont.mono (fun _ h => h.1.1))
      have strict : position t < position r := by
        refine (show position t ≤ position r from leftmost hr.1).lt_of_ne ?_
        intro equal
        have same := loopInterior loop t inside r hr.1.1
          (Complex.ext equal (crosses.trans (show height r = y from hr.1.2).symm))
        exact hr.2 (same ▸ contains)
      obtain ⟨x, less, more⟩ := exists_between strict
      exact ⟨x, less, fun s onLevel different =>
        more.trans_le (next ⟨onLevel, fun near => unique ⟨near, different⟩ onLevel.2⟩)⟩
    · refine ⟨position t + 1, by linarith, ?_⟩
      intro s onLevel different
      exact (another ⟨s, onLevel, fun near => unique ⟨near, different⟩ onLevel.2⟩).elim
  obtain ⟨x, rightOf, beforeOthers⟩ := gap
  refine ⟨⟨x, y⟩, t, inside, sub_neg.mpr rightOf, sub_eq_zero.mpr crosses,
    ⟨v, tangent, transverse⟩, ?_⟩
  intro r hr different
  rw [Slit, p091_l15, mem_slitPlane_iff]
  exact or_iff_not_imp_right.mpr fun equal =>
    sub_pos.mpr (beforeOthers r ⟨hr, sub_eq_zero.mp (not_not.mp equal)⟩ different)

-- As in Exercise 4.1.9, compare a continuous logarithm with the principal
-- branch. Splitting at the cut keeps the original parameter and basepoint.
theorem logarithmJump {F : ℝ → ℂ} (pathCont : ContinuousOn γ (Icc a b))
    (closed : γ a = γ b) {q : ℂ} {t : ℝ} (inside : t ∈ Ioo a b)
    (liftLog : follows γ q a b F)
    (offCut : ∀ s ∈ Icc a b, s ≠ t → γ s - q ∈ Slit)
    {before after : ℂ}
    (leftLimit : Tendsto (fun s => log (γ s - q)) (𝓝[<] t) (𝓝 before))
    (rightLimit : Tendsto (fun s => log (γ s - q)) (𝓝[>] t) (𝓝 after)) :
    F b - F a = before - after := by
  have span := (inside.1.trans inside.2).le
  have start := left_mem_Icc.mpr span
  have finish := right_mem_Icc.mpr span
  have constantOn {S : Set ℝ} (connected : IsPreconnected S)
      (part : S ⊆ Icc a b) (miss : t ∉ S) {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) :
      F u - log (γ u - q) = F v - log (γ v - q) := by
    have slit : ∀ s ∈ S, γ s - q ∈ Slit := fun s hs =>
      offCut s (part hs) (fun eq => miss (eq ▸ hs))
    exact differenceConstant connected (liftLog.1.mono part)
      (((pathCont.mono part).sub continuousOn_const).clog slit)
      (fun s hs => (liftLog.2 s (part hs)).trans (exp_log (slitPlane_ne_zero (slit s hs))).symm)
      hu hv
  have along := (liftLog.1.continuousAt (Icc_mem_nhds inside.1 inside.2)).tendsto
  have left : F t - before = F a - log (γ a - q) := by
    apply tendsto_nhds_unique (((along.mono_left nhdsWithin_le_nhds).sub leftLimit))
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT inside.1] with s hs
    exact constantOn isPreconnected_Ico
      (Ico_subset_Icc_self.trans (Icc_subset_Icc_right inside.2.le))
      (fun h => lt_irrefl t h.2) ⟨le_rfl, inside.1⟩ ⟨hs.1.le, hs.2⟩
  have right : F t - after = F b - log (γ b - q) := by
    apply tendsto_nhds_unique ((along.mono_left nhdsWithin_le_nhds).sub rightLimit)
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT inside.2] with s hs
    exact constantOn isPreconnected_Ioc
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left inside.1.le))
      (fun h => lt_irrefl t h.1) ⟨inside.2, le_rfl⟩ ⟨hs.1, hs.2.le⟩
  rw [closed] at left
  linear_combination left - right

private lemma crossingJump (loop : ClosedPath γ a b) {q : ℂ} {t : ℝ}
    (inside : t ∈ Ioo a b) (away : q ∉ γ '' Icc a b)
    (offCut : ∀ s ∈ Icc a b, s ≠ t → γ s - q ∈ Slit)
    {before after : ℂ}
    (leftLimit : Tendsto (fun s => log (γ s - q)) (𝓝[<] t) (𝓝 before))
    (rightLimit : Tendsto (fun s => log (γ s - q)) (𝓝[>] t) (𝓝 after)) :
    Line γ a b (poleAt q) = before - after := by
  have pathCont := p052_l28 loop.1
  have span := (Pieces.lt loop.1).le
  have start := left_mem_Icc.mpr span
  obtain ⟨F, liftLog, _⟩ := p093_l32 span pathCont away
    (exp_log (sub_ne_zero.mpr (fun eq => away ⟨a, start, eq⟩)))
  rw [p095_l03 loop.1 away liftLog]
  exact logarithmJump pathCont loop.2 inside liftLog offCut leftLimit rightLimit

theorem p119_l04 (loop : SimpleLoop γ a b) :
    ∃ q : ℂ, q ∉ γ '' Icc a b ∧
      (∃ t ∈ Ioo a b, (γ t - q).re < 0 ∧ (γ t - q).im = 0 ∧
        (∃ v, HasDerivAt γ v t ∧ v.im ≠ 0) ∧
        ∀ s ∈ Icc a b, s ≠ t → γ s - q ∈ Slit) ∧
      (τ⁻¹ * Line γ a b (poleAt q) = 1 ∨ τ⁻¹ * Line γ a b (poleAt q) = -1) := by
  obtain ⟨q, t, inside, west, level, ⟨v, tangent, transverse⟩, offCut⟩ := firstCrossing loop
  have away : q ∉ γ '' Icc a b := by
    rintro ⟨s, hs, hit⟩
    by_cases eq : s = t
    · subst s
      simp [hit] at west
    exact slitPlane_ne_zero (offCut s hs eq) (sub_eq_zero.mpr hit)
  refine ⟨q, away, ⟨t, inside, west, level, ⟨v, tangent, transverse⟩, offCut⟩, ?_⟩
  let offset := fun s => γ s - q
  have cont : ContinuousAt offset t := (tangent.sub_const q).continuousAt
  have vertical : HasDerivAt (fun s => (offset s).im) v.im t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t (tangent.sub_const q)
  have slopeLimit : Tendsto (fun s => (offset s).im / (s - t)) (𝓝[≠] t) (𝓝 v.im) := by
    have zeroHeight : (offset t).im = 0 := level
    apply (hasDerivAt_iff_tendsto_slope.mp vertical).congr'
    exact Eventually.of_forall fun s => by simp only [slope_def_field, zeroHeight, sub_zero]
  have upper {S : Set ℝ} (positive : ∀ᶠ s in 𝓝[S] t, 0 < (offset s).im) :
      Tendsto (fun s => log (γ s - q)) (𝓝[S] t) (𝓝 (↑(Real.log ‖γ t - q‖) + ↑π * I)) :=
    (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero west level).comp
      (show Tendsto offset (𝓝[S] t) (𝓝[{z | 0 ≤ z.im}] (offset t)) from
        tendsto_nhdsWithin_iff.mpr ⟨cont.tendsto.mono_left nhdsWithin_le_nhds,
          positive.mono fun _ h => h.le⟩)
  have lower {S : Set ℝ} (negative : ∀ᶠ s in 𝓝[S] t, (offset s).im < 0) :
      Tendsto (fun s => log (γ s - q)) (𝓝[S] t) (𝓝 (↑(Real.log ‖γ t - q‖) - ↑π * I)) :=
    (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero west level).comp
      (show Tendsto offset (𝓝[S] t) (𝓝[{z | z.im < 0}] (offset t)) from
        tendsto_nhdsWithin_iff.mpr ⟨cont.tendsto.mono_left nhdsWithin_le_nhds, negative⟩)
  rcases transverse.lt_or_gt with down | up
  · have falling := slopeLimit.eventually (eventually_lt_nhds down)
    have before : ∀ᶠ s in 𝓝[<] t, 0 < (offset s).im := by
      filter_upwards [nhdsLT_le_nhdsNE t falling, self_mem_nhdsWithin] with s slope (hs : s < t)
      simpa using (div_lt_iff_of_neg (sub_neg.mpr hs)).mp slope
    have after : ∀ᶠ s in 𝓝[>] t, (offset s).im < 0 := by
      filter_upwards [nhdsGT_le_nhdsNE t falling, self_mem_nhdsWithin] with s slope (hs : t < s)
      simpa using (div_lt_iff₀ (sub_pos.mpr hs)).mp slope
    left
    rw [crossingJump loop.1 inside away offCut (upper before) (lower after), inv_mul_eq_one₀ tau_ne]
    unfold τ
    ring
  · have rising := slopeLimit.eventually (eventually_gt_nhds up)
    have before : ∀ᶠ s in 𝓝[<] t, (offset s).im < 0 := by
      filter_upwards [nhdsLT_le_nhdsNE t rising, self_mem_nhdsWithin] with s slope (hs : s < t)
      simpa using (lt_div_iff_of_neg (sub_neg.mpr hs)).mp slope
    have after : ∀ᶠ s in 𝓝[>] t, 0 < (offset s).im := by
      filter_upwards [nhdsGT_le_nhdsNE t rising, self_mem_nhdsWithin] with s slope (hs : t < s)
      simpa using (lt_div_iff₀ (sub_pos.mpr hs)).mp slope
    right
    have turn : Line γ a b (poleAt q) = -τ := by
      rw [crossingJump loop.1 inside away offCut (lower before) (upper after)]
      unfold τ
      ring
    rw [turn, mul_neg, inv_mul_cancel₀ tau_ne]

abbrev SingleTransverseCrossing := @p119_l04

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04

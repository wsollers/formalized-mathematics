import Lebl.BasicAnalysis2.Chapter10.Green
import Lebl.BasicAnalysis2.Background.Charts

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set Complex Filter Metric Bornology
open Lebl.BasicAnalysis2.Background.PlanePaths
open Lebl.BasicAnalysis2.Background.PlaneCycles
open scoped Real Topology Classical

variable {γ : ℝ → ℂ} {a b t ε : ℝ} {v : ℂ}

-- Use the tangent as real axis. The quotient of the two displacements
-- sends the short segment between the normal offsets to the logarithm cut.
private def normalRatio (ε : ℝ) (z : ℂ) := (z - ε * I) / (z + ε * I)

private lemma ratioImaginary (ε : ℝ) (z : ℂ) :
    (normalRatio ε z).im = -(2 * ε * z.re) / normSq (z + ε * I) := by
  rw [normalRatio, div_im, ← sub_div]
  congr 1
  simp
  ring

private lemma ratioSlit {z : ℂ} (positive : 0 < ε)
    (miss : z.re ≠ 0 ∨ ε < ‖z‖) :
    z + ε * I ≠ 0 ∧ normalRatio ε z ∈ Slit := by
  have nonzero : z + ε * I ≠ 0 := by
    intro eq
    have bad := eq_neg_of_add_eq_zero_left eq
    rw [bad] at miss
    simp [abs_of_pos positive] at miss
  refine ⟨nonzero, mem_slitPlane_iff.mpr ?_⟩
  rcases miss with offAxis | far
  · right
    rw [ratioImaginary]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by positivity) offAxis))
      (normSq_pos.mpr nonzero).ne'
  · left
    rw [normalRatio, div_re, ← add_div]
    apply div_pos _ (normSq_pos.mpr nonzero)
    have bound := pow_lt_pow_left₀ far positive.le (by decide : (2:ℕ) ≠ 0)
    rw [← normSq_eq_norm_sq, normSq_apply] at bound
    simp
    nlinarith

private lemma shortNormal (loop : SimpleLoop γ a b) (inside : t ∈ Ioo a b)
    (tangent : HasDerivAt γ v t) (regular : v ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s ∈ Icc a b, s ≠ t →
      ((γ s - γ t) / v).re ≠ 0 ∨ ε < ‖(γ s - γ t) / v‖ := by
  let u := fun s => (γ s - γ t) / v
  have normalized : HasDerivAt u 1 t := by
    simpa [div_self regular] using (tangent.sub_const (γ t)).div_const v
  have realPart : HasDerivAt (fun s => (u s).re) 1 t :=
    reCLM.hasFDerivAt.comp_hasDerivAt t normalized
  obtain ⟨W, openW, here, isolated⟩ :=
    mem_nhdsWithin.mp (realPart.eventually_ne (c := 0) one_ne_zero)
  by_cases remains : (Icc a b \ W).Nonempty
  · have cont : ContinuousOn u (Icc a b) :=
      ((continuousAcrossCorners loop.1.1).sub continuousOn_const).div_const v
    obtain ⟨r, hr, nearest⟩ := (isCompact_Icc.diff openW).exists_isMinOn remains
      (cont.norm.mono sdiff_subset)
    have away : 0 < ‖u r‖ := norm_pos_iff.mpr (div_ne_zero
      (sub_ne_zero.mpr fun eq => hr.2 ((loopInterior loop t inside r hr.1 eq.symm) ▸ here)) regular)
    filter_upwards [Ioo_mem_nhdsGT away] with ε small
    intro s hs different
    by_cases near : s ∈ W
    · exact .inl (isolated ⟨near, different⟩)
    exact .inr (small.2.trans_le (nearest ⟨hs, near⟩))
  exact Eventually.of_forall fun _ s hs different =>
    .inl (isolated ⟨by_contra fun far => remains ⟨s, hs, far⟩, different⟩)

private lemma normalJump (loop : SimpleLoop γ a b) (inside : t ∈ Ioo a b)
    (tangent : HasDerivAt γ v t) (regular : v ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      let left := γ t + (ε : ℂ) * I * v
      let right := γ t - (ε : ℂ) * I * v
      left ∉ γ '' Icc a b ∧ right ∉ γ '' Icc a b ∧
      Winding (loopChain loop) left - Winding (loopChain loop) right = 1 := by
  filter_upwards [shortNormal loop inside tangent regular, self_mem_nhdsWithin]
    with ε small (positive : 0 < ε)
  let u := fun s => (γ s - γ t) / v
  let ratio := normalRatio ε ∘ u
  let left := γ t + (ε : ℂ) * I * v
  let right := γ t - (ε : ℂ) * I * v
  have start : u t = 0 := by simp [u]
  have offset : (ε : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr positive.ne') I_ne_zero
  have center : ratio t = -1 := by
    simp [ratio, normalRatio, start, neg_div, div_self offset]
  have denominator (s) (hs : s ∈ Icc a b) : u s + ε * I ≠ 0 := by
    by_cases eq : s = t
    · simpa [eq, start] using offset
    exact (ratioSlit positive (small s hs eq)).1
  have slit (s) (hs : s ∈ Icc a b) (different : s ≠ t) : ratio s ∈ Slit :=
    (ratioSlit positive (small s hs different)).2
  have rightDisplacement (s) : γ s - right = (u s + ε * I) * v := by
    unfold right u
    rw [add_mul, div_mul_cancel₀ _ regular]
    ring
  have leftDisplacement (s) : γ s - left = (u s - ε * I) * v := by
    unfold left u
    rw [sub_mul, div_mul_cancel₀ _ regular]
    ring
  have quotient (s) : (γ s - left) / (γ s - right) = ratio s := by
    rw [rightDisplacement, leftDisplacement, mul_div_mul_right _ _ regular]
    rfl
  have avoidLeft : left ∉ γ '' Icc a b := by
    rintro ⟨s, hs, hit⟩
    have zero : ratio s = 0 := by rw [← quotient, hit, sub_self, zero_div]
    by_cases eq : s = t
    · rw [eq, center] at zero
      norm_num at zero
    exact slitPlane_ne_zero (slit s hs eq) zero
  have avoidRight : right ∉ γ '' Icc a b := by
    rintro ⟨s, hs, hit⟩
    exact mul_ne_zero (denominator s hs) regular
      ((rightDisplacement s).symm.trans (sub_eq_zero.mpr hit))
  refine ⟨avoidLeft, avoidRight, ?_⟩
  have span := (Pieces.lt loop.1.1).le
  have cont := continuousAcrossCorners loop.1.1
  have base := left_mem_Icc.mpr span
  obtain ⟨F, first, _⟩ := followFromChosenSheet span cont avoidLeft
    (exp_log (sub_ne_zero.mpr fun hit => avoidLeft ⟨a, base, hit⟩))
  obtain ⟨G, second, _⟩ := followFromChosenSheet span cont avoidRight
    (exp_log (sub_ne_zero.mpr fun hit => avoidRight ⟨a, base, hit⟩))
  have liftRatio : follows ratio 0 a b (F - G) := by
    refine ⟨first.1.sub second.1, ?_⟩
    intro s hs
    rw [Pi.sub_apply, exp_sub, first.2 s hs, second.2 s hs, quotient, sub_zero]
  have ratioCont : ContinuousOn ratio (Icc a b) := by
    have continuousU : ContinuousOn u (Icc a b) :=
      (cont.sub continuousOn_const).div_const v
    exact (continuousU.sub continuousOn_const).div
      (continuousU.add continuousOn_const) denominator
  have through : ContinuousAt ratio t := ratioCont.continuousAt (Icc_mem_nhds inside.1 inside.2)
  have normalized : HasDerivAt u 1 t := by
    simpa [div_self regular] using (tangent.sub_const (γ t)).div_const v
  have forward : HasDerivAt (fun s => (u s).re) 1 t :=
    reCLM.hasFDerivAt.comp_hasDerivAt t normalized
  have increasing : ∀ᶠ s in 𝓝[≠] t, 0 < (u s).re / (s - t) := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp forward).eventually
      (eventually_gt_nhds zero_lt_one)] with s hs
    simpa only [slope_def_field, start, zero_re, sub_zero] using hs
  have before : Tendsto (fun s => log (ratio s - 0)) (𝓝[<] t) (𝓝 (↑π * I)) := by
    have upper : Tendsto ratio (𝓝[<] t) (𝓝[{z | 0 ≤ z.im}] (-1:ℂ)) := by
      rw [← center]
      refine tendsto_nhdsWithin_iff.mpr ⟨through.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsLT_le_nhdsNE t increasing, self_mem_nhdsWithin] with s slope (hs : s < t)
      have neg : (u s).re < 0 := by simpa using (lt_div_iff_of_neg (sub_neg.mpr hs)).mp slope
      change 0 ≤ (normalRatio ε (u s)).im
      rw [ratioImaginary]
      exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg.le))
        (normSq_nonneg _)
    simpa [Function.comp_def] using
      (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
        (z := -1) (by simp) (by simp)).comp upper
  have after : Tendsto (fun s => log (ratio s - 0)) (𝓝[>] t) (𝓝 (-(↑π * I))) := by
    have lower : Tendsto ratio (𝓝[>] t) (𝓝[{z | z.im < 0}] (-1:ℂ)) := by
      rw [← center]
      refine tendsto_nhdsWithin_iff.mpr ⟨through.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsGT_le_nhdsNE t increasing, Ioo_mem_nhdsGT inside.2] with s slope hs
      have pos : 0 < (u s).re := by simpa using (lt_div_iff₀ (sub_pos.mpr hs.1)).mp slope
      change (normalRatio ε (u s)).im < 0
      rw [ratioImaginary]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
        (normSq_pos.mpr (denominator s ⟨(inside.1.trans hs.1).le, hs.2.le⟩))
    simpa [Function.comp_def] using
      (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
        (z := -1) (by simp) (by simp)).comp lower
  have closed : ratio a = ratio b := by simp only [ratio, Function.comp_apply, u, loop.1.2]
  have jump := logarithmJump ratioCont closed inside liftRatio
    (fun s hs different => by rw [sub_zero]; exact slit s hs different) before after
  simp only [Pi.sub_apply] at jump
  change Winding (loopChain loop) left - Winding (loopChain loop) right = 1
  simp only [Winding, Along, loopChain, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Int.cast_one, one_mul, add_zero, Track.run]
  rw [Lebl.BasicAnalysis2.Background.PlaneCycles.branchTelescoping loop.1.1 avoidLeft first, Lebl.BasicAnalysis2.Background.PlaneCycles.branchTelescoping loop.1.1 avoidRight second, ← mul_sub,
    inv_mul_eq_one₀ tau_ne]
  unfold τ
  linear_combination -jump

open Chapter08 hiding I

def planeChart : Plane ≃ₜ ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := ![z.re, z.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv z := rfl
  continuous_toFun := by
    have formula : (fun x : Plane => (⟨x 0, x 1⟩ : ℂ)) =
        (fun x : Plane => (x 0 : ℂ) + (x 1 : ℂ) * I) := funext fun x =>
      (Complex.re_add_im ⟨x 0, x 1⟩).symm
    rw [formula]
    fun_prop
  continuous_invFun := continuous_pi fun i => by fin_cases i <;>
    simp [continuous_re, continuous_im]

def Loop.complexPath (loop : Loop) := planeChart ∘ xy ∘ loop.path

private lemma velocityChart {g : ℝ → E 2} {w : E 2} (d : HasDerivAt g w t) :
    HasDerivAt (planeChart ∘ xy ∘ g) (planeChart (xy w)) t := by
  have first := (((coord 0 : E 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t d)).ofReal_comp
  have second := (((coord 1 : E 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t d)).ofReal_comp
  have coordinates : planeChart ∘ xy ∘ g = fun y =>
      ((coord 0 (g y) : ℝ) : ℂ) + ((coord 1 (g y) : ℝ) : ℂ) * I :=
    funext fun y => (Complex.re_add_im (planeChart (xy (g y)))).symm
  rw [coordinates, ← Complex.re_add_im (planeChart (xy w))]
  exact first.add (second.mul_const I)

private lemma chartNonzero {w : E 2} (nonzero : w ≠ 0) : planeChart (xy w) ≠ 0 := by
  intro eq
  have zero := planeChart.injective (eq.trans (show (0 : ℂ) = planeChart 0 from rfl))
  exact nonzero (WithLp.ofLp_injective 2 zero)

lemma Loop.complexSimple (loop : Loop) : SimpleLoop loop.complexPath loop.a loop.b := by
  have regular : RegularPath loop.complexPath loop.a loop.b := by
    refine loop.pieces.induct (P := fun a b => RegularPath loop.complexPath a b)
      (fun _ _ _ _ _ _ _ left right => Pieces.join left right) ?_
    rintro x y _ _ ⟨span, velocity, ⟨derivative, cont⟩, nonzero⟩
    have chartCont : Continuous (planeChart ∘ xy) := planeChart.continuous.comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
    exact .arc span (planeChart ∘ xy ∘ velocity)
      (chartCont.comp_continuousOn fun t ht => (derivative t ht).continuousWithinAt)
      (chartCont.comp_continuousOn cont)
      (fun t ht => velocityChart ((derivative t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2))) (fun _ t ht => chartNonzero (nonzero t ht))
  have simple : InjOn loop.path (Ico loop.a loop.b) :=
    loop.simple.elim (fun h => h.mono Ico_subset_Icc_self) And.left
  have closed : loop.path loop.a = loop.path loop.b := loop.closed
  refine ⟨⟨regular, congrArg (planeChart ∘ xy) closed⟩, ?_⟩
  intro s hs u hu eq
  have same : loop.path s = loop.path u := WithLp.ofLp_injective 2 (planeChart.injective eq)
  rcases hs.2.eq_or_lt with last | earlier <;> rcases hu.2.eq_or_lt with stop | before
  · exact last.trans stop.symm
  · subst s
    exact (hu.1.ne (simple (left_mem_Ico.mpr loop.pieces.1) ⟨hu.1.le, before⟩
      (closed.trans same))).elim
  · subst u
    exact (hs.1.ne (simple (left_mem_Ico.mpr loop.pieces.1) ⟨hs.1.le, earlier⟩
      (closed.trans same.symm))).elim
  exact simple ⟨hs.1.le, earlier⟩ ⟨hu.1.le, before⟩ same

private lemma regularVelocity {g : ℝ → E 2} {w : E 2} (path : Chapter09.Pieces g a b)
    (within : t ∈ Icc a b) (velocity : HasDerivAt g w t) : w ≠ 0 := by
  refine path.induct (P := fun x y => t ∈ Icc x y → w ≠ 0) ?_ ?_ within
  · intro x y z _ _ _ _ left right ht
    exact (le_total t y).elim (fun le => left ⟨ht.1, le⟩) (fun le => right ⟨le, ht.2⟩)
  rintro x y _ _ ⟨span, v, ⟨tangent, _⟩, positive⟩ ht
  have same := (uniqueDiffOn_Icc span t ht).eq_deriv _ velocity.hasDerivWithinAt (tangent t ht)
  exact same.symm ▸ positive t ht

private lemma windingLevels (loop : SimpleLoop γ a b) :
    ∃ high : ℂ, (high = 1 ∨ high = 0) ∧
      ∀ z ∉ γ '' Icc a b, Winding (loopChain loop) z = high ∨
        Winding (loopChain loop) z = high - 1 := by
  obtain ⟨inner, outer, _, _, _, split, unit, zero⟩ := piecewiseJordanCurveTheorem loop
  have location (z) (hz : z ∉ γ '' Icc a b) : z ∈ inner ∨ z ∈ outer := by
    have here : z ∈ connectedComponentIn (γ '' Icc a b)ᶜ z := mem_connectedComponentIn hz
    exact (split z hz).imp (fun e => e.subset here) (fun e => e.subset here)
  rcases unit with positive | negative
  · exact ⟨1, .inl rfl, fun z hz => (location z hz).imp (positive z)
      (fun h => by rw [zero z h, sub_self])⟩
  exact ⟨0, .inr rfl, fun z hz => (location z hz).symm.imp (zero z)
    (fun h => by rw [negative z h, zero_sub])⟩

private lemma normalLevels (loop : SimpleLoop γ a b) {high : ℂ}
    (levels : ∀ z ∉ γ '' Icc a b, Winding (loopChain loop) z = high ∨
      Winding (loopChain loop) z = high - 1)
    (inside : t ∈ Ioo a b) (tangent : HasDerivAt γ v t) (regular : v ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
      let left := γ t + (ε : ℂ) * I * v
      let right := γ t - (ε : ℂ) * I * v
      left ∉ γ '' Icc a b ∧ right ∉ γ '' Icc a b ∧
      Winding (loopChain loop) left = high ∧ Winding (loopChain loop) right = high - 1 := by
  filter_upwards [normalJump loop inside tangent regular] with ε jump
  obtain ⟨first, second, diff⟩ := jump
  refine ⟨first, second, ?_⟩
  rcases levels _ first with low | low <;> rcases levels _ second with upper | upper
  · rw [low, upper, sub_self] at diff
    exact (zero_ne_one diff).elim
  · exact ⟨low, upper⟩
  · rw [low, upper] at diff
    have impossible : (-1 : ℂ) = 1 := by linear_combination diff
    norm_num at impossible
  · rw [low, upper, sub_self] at diff
    exact (zero_ne_one diff).elim

-- On a sufficiently small neighborhood no other component occurs.
-- Only one local side meets the domain. Its index agrees with the index
-- everywhere in the domain, by connectedness.
private lemma localSide {D V : Set ℂ} {p : ℂ}
    (loop : SimpleLoop γ a b) (onLoop : p ∈ γ '' Icc a b)
    (closedOff : γ '' Icc a b ⊆ frontier D) (openD : IsOpen D)
    (here : p ∈ V) (openV : IsOpen V) (only : V ∩ frontier D ⊆ γ '' Icc a b)
    (access : p ∈ closure (closure D)ᶜ) :
    ∃ W : Set ℂ, IsOpen W ∧ p ∈ W ∧ IsPreconnected (W ∩ (closure D)ᶜ) ∧
      W \ (γ '' Icc a b) ⊆ D ∪ (closure D)ᶜ := by
  obtain ⟨W, part, _, openW, center, L, H, first, second, _, cover, _⟩ :=
    loopSides loop onLoop V openV here
  have either : W \ (γ '' Icc a b) ⊆ D ∪ (closure D)ᶜ := by
    rintro z ⟨near, off⟩
    exact or_iff_not_imp_left.mpr fun out hit =>
      off (only ⟨part near, hit, fun inside => out (interior_subset inside)⟩)
  have exterior : W ∩ (closure D)ᶜ ⊆ W \ (γ '' Icc a b) :=
    fun _ h => ⟨h.1, fun k => h.2 (closedOff k).1⟩
  have disjoint : Disjoint D (closure D)ᶜ :=
    disjoint_left.mpr fun _ inside outside => outside (subset_closure inside)
  obtain ⟨u, nearU, inU⟩ := mem_closure_iff_nhds.mp (closedOff onLoop).1 _ (openW.mem_nhds center)
  obtain ⟨w, nearW, outside⟩ := mem_closure_iff_nhds.mp access _ (openW.mem_nhds center)
  have hit : u ∈ L ∪ H := cover.subset ⟨nearU, fun h =>
    (closedOff h).2 (openD.interior_eq.symm ▸ inU)⟩
  have miss := cover.subset (exterior ⟨nearW, outside⟩)
  have classify {A : Set ℂ} (con : IsConnected A) (sub : A ⊆ L ∪ H) :
      A ⊆ D ∨ A ⊆ (closure D)ᶜ := con.isPreconnected.subset_or_subset openD
    isClosed_closure.isOpen_compl disjoint (sub.trans (cover.symm.subset.trans either))
  have recover {A B : Set ℂ} (inside : A ⊆ D) (out : B ⊆ (closure D)ᶜ)
      (eq : W \ (γ '' Icc a b) = A ∪ B) : W ∩ (closure D)ᶜ = B :=
    Subset.antisymm (fun _ h => (eq.subset (exterior h)).resolve_left
      fun k => h.2 (subset_closure (inside k))) (fun _ h => ⟨(eq.symm.subset (.inr h)).1, out h⟩)
  refine ⟨W, openW, center, ?_, either⟩
  rcases classify first subset_union_left with l | l <;>
    rcases classify second subset_union_right with h | h
  · exact (outside (subset_closure (union_subset l h miss))).elim
  · rw [recover l h cover]; exact second.isPreconnected
  · rw [recover h l (cover.trans (union_comm ..))]; exact first.isPreconnected
  · exact (union_subset l h hit (subset_closure inU)).elim

def TurnIndex (loop : Loop) (x : Plane) :=
  Winding (loopChain loop.complexSimple) (planeChart x)

private lemma loopImage (loop : Loop) :
    loop.complexPath '' Icc loop.a loop.b = planeChart '' loop.trace := by
  rw [Loop.trace, image_image]
  rfl

private lemma loopCompact (loop : Loop) : IsCompact loop.trace := by
  have compact := isCompact_Icc.image_of_continuousOn (continuousAcrossCorners loop.complexSimple.1.1)
  rw [loopImage] at compact
  simpa [image_image] using compact.image planeChart.symm.continuous

private lemma neighborhood {p : ℂ} {s : Set Plane} (domain : PiecewiseDomain s)
    {n : ℕ} (paths : Fin n → Loop) (apart : Pairwise (Function.onFun Disjoint fun j => (paths j).trace))
    (boundary : frontier s = ⋃ j, (paths j).trace) (i : Fin n)
    (onLoop : p ∈ (paths i).complexPath '' Icc (paths i).a (paths i).b) :
    ∃ W : Set ℂ, IsOpen W ∧ p ∈ W ∧
      IsPreconnected (W ∩ (closure (planeChart '' s))ᶜ) ∧
      W \ ((paths i).complexPath '' Icc (paths i).a (paths i).b) ⊆
        planeChart '' s ∪ (closure (planeChart '' s))ᶜ := by
  let V := (⋃ j ∈ Finset.univ.erase i, (paths j).trace)ᶜ
  have openV : IsOpen V := (isClosed_biUnion_finset (fun j _ => (loopCompact (paths j)).isClosed)).isOpen_compl
  have frame : frontier (planeChart '' s) = planeChart '' frontier s :=
    (planeChart.image_frontier s).symm
  have closedOff : (paths i).complexPath '' Icc (paths i).a (paths i).b ⊆
      frontier (planeChart '' s) := by
    rw [loopImage, frame, boundary]
    exact image_mono (subset_iUnion (fun j => (paths j).trace) i)
  have localOnly : (planeChart '' V) ∩ frontier (planeChart '' s) ⊆
      (paths i).complexPath '' Icc (paths i).a (paths i).b := by
    rw [loopImage, frame, boundary, ← image_inter planeChart.injective]
    apply image_mono
    rintro x ⟨near, onBoundary⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp onBoundary
    by_cases same : j = i
    · exact same ▸ hj
    exact (near (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨same, Finset.mem_univ _⟩, hj⟩)).elim
  have here : p ∈ planeChart '' V := by
    rw [loopImage] at onLoop
    obtain ⟨x, hx, rfl⟩ := onLoop
    refine ⟨x, ?_, rfl⟩
    intro hit
    obtain ⟨j, hj, member⟩ := mem_iUnion₂.mp hit
    exact disjoint_left.mp (apart (Finset.mem_erase.mp hj).1) member hx
  have access : frontier (planeChart '' s) ⊆ closure (closure (planeChart '' s))ᶜ := by
    rw [frame, ← planeChart.image_closure, ← planeChart.image_compl, ← planeChart.image_closure]
    exact image_mono domain.2.2.2.1
  exact localSide (paths i).complexSimple onLoop closedOff
    (planeChart.isOpenMap _ domain.2.2.1) here (planeChart.isOpenMap _ openV) localOnly
    (access (closedOff onLoop))

def DomainOnLeft (s : Set Plane) (loop : Loop) :=
  ∀ t ∈ Ioo loop.a loop.b, ∀ w, HasDerivAt loop.path w t →
    ∀ᶠ ε in 𝓝[>] (0:ℝ), xy (loop.path t) + ε • LeftNormal (xy w) ∈ s ∧
      xy (loop.path t) - ε • LeftNormal (xy w) ∉ closure s

def DomainOnRight (s : Set Plane) (loop : Loop) :=
  ∀ t ∈ Ioo loop.a loop.b, ∀ w, HasDerivAt loop.path w t →
    ∀ᶠ ε in 𝓝[>] (0:ℝ), xy (loop.path t) - ε • LeftNormal (xy w) ∈ s ∧
      xy (loop.path t) + ε • LeftNormal (xy w) ∉ closure s

private lemma sideIndices {s : Set Plane} (domain : PiecewiseDomain s)
    {n : ℕ} (paths : Fin n → Loop) (apart : Pairwise (Function.onFun Disjoint fun j => (paths j).trace))
    (boundary : frontier s = ⋃ j, (paths j).trace) (i : Fin n)
    {x : Plane} (inside : x ∈ s) :
    ∃ high : ℂ, (high = 1 ∨ high = 0) ∧
      ((TurnIndex (paths i) x = high ∧ DomainOnLeft s (paths i)) ∨
       (TurnIndex (paths i) x = high - 1 ∧ DomainOnRight s (paths i))) ∧
      (∀ z ∉ (paths i).trace, TurnIndex (paths i) z = high ∨ TurnIndex (paths i) z = high - 1) ∧
      ∀ y ∈ s, TurnIndex (paths i) y = TurnIndex (paths i) x := by
  let loop := paths i
  let K := loop.complexPath '' Icc loop.a loop.b
  let D := planeChart '' s
  let index := Winding (loopChain loop.complexSimple)
  obtain ⟨high, unit, levels⟩ := windingLevels loop.complexSimple
  have traceSub : loop.trace ⊆ frontier s :=
    (subset_iUnion (fun j => (paths j).trace) i).trans boundary.symm.subset
  have off : D ⊆ Kᶜ := by
    rintro _ ⟨y, hy, rfl⟩ hit
    rw [show K = _ from loopImage loop, planeChart.injective.mem_set_image] at hit
    exact (traceSub hit).2 (domain.2.2.1.interior_eq.symm ▸ hy)
  have constant {A : Set ℂ} (connected : IsPreconnected A) (part : A ⊆ Kᶜ)
      {y z} (hy : y ∈ A) (hz : z ∈ A) : index y = index z :=
    indexConstant (loopCycle loop.complexSimple) connected (by rw [loopTrace]; exact part) hy hz
  have throughout (z) (hz : z ∈ D) : index z = TurnIndex loop x :=
    constant (domain.2.1.image planeChart planeChart.continuous.continuousOn).isPreconnected
      off hz (mem_image_of_mem _ inside)
  have allLevels (z) (hz : z ∉ loop.trace) :
      TurnIndex loop z = high ∨ TurnIndex loop z = high - 1 :=
    levels (planeChart z) (by rw [loopImage, planeChart.injective.mem_set_image]; exact hz)
  refine ⟨high, unit, ?_, allLevels, fun y hy => throughout _ (mem_image_of_mem _ hy)⟩
  have nearNormal (t) (ht : t ∈ Ioo loop.a loop.b) (w) (deriv : HasDerivAt loop.path w t) :
      ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ),
        let left := xy (loop.path t) + ε • LeftNormal (xy w)
        let right := xy (loop.path t) - ε • LeftNormal (xy w)
        (left ∈ s ∧ right ∉ closure s ∧ TurnIndex loop x = high) ∨
        (right ∈ s ∧ left ∉ closure s ∧ TurnIndex loop x = high - 1) := by
    let z := loop.complexPath t
    let velocity := planeChart (xy w)
    obtain ⟨W, openW, here, exterior, sides⟩ := neighborhood domain paths apart boundary i
      (show z ∈ K from ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
    have pair := normalLevels loop.complexSimple levels ht (velocityChart deriv)
      (chartNonzero (regularVelocity loop.pieces (Ioo_subset_Icc_self ht) deriv))
    have approach : Tendsto (fun ε : ℝ => (ε : ℂ) * I * velocity) (𝓝[>] 0) (𝓝 0) := by
      have atZero : ContinuousAt (fun ε : ℝ => (ε : ℂ) * I * velocity) 0 := by fun_prop
      simpa using atZero.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have leftNear : Tendsto (fun ε : ℝ => z + (ε : ℂ) * I * velocity) (𝓝[>] 0) (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z)).add approach
    have rightNear : Tendsto (fun ε : ℝ => z - (ε : ℂ) * I * velocity) (𝓝[>] 0) (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z)).sub approach
    filter_upwards [pair, leftNear (openW.mem_nhds here), rightNear (openW.mem_nhds here)]
      with ε data leftNearW rightNearW
    obtain ⟨leftOff, rightOff, leftIndex, rightIndex⟩ := data
    let l := xy (loop.path t) + ε • LeftNormal (xy w)
    let r := xy (loop.path t) - ε • LeftNormal (xy w)
    have leftEq : z + (ε : ℂ) * I * velocity = planeChart l := by
      apply Complex.ext
      · change (z + (ε : ℂ) * I * velocity).re = z.re + ε * (-velocity.im)
        simp
      · change (z + (ε : ℂ) * I * velocity).im = z.im + ε * velocity.re
        simp
    have rightEq : z - (ε : ℂ) * I * velocity = planeChart r := by
      apply Complex.ext
      · change (z - (ε : ℂ) * I * velocity).re = z.re - ε * (-velocity.im)
        simp
      · change (z - (ε : ℂ) * I * velocity).im = z.im - ε * velocity.re
        simp
    have distinct : index (planeChart l) ≠ index (planeChart r) := by
      rw [← leftEq, ← rightEq]
      exact fun equal => one_ne_zero (sub_eq_self.mp
        (rightIndex.symm.trans (equal.symm.trans leftIndex)))
    have classify (u : Plane) (near : planeChart u ∈ W) (miss : planeChart u ∉ K) :
        u ∈ s ∨ u ∉ closure s := by
      have split := sides ⟨near, miss⟩
      rw [← planeChart.image_closure, mem_union, mem_compl_iff,
        planeChart.injective.mem_set_image, planeChart.injective.mem_set_image] at split
      exact split
    have leftW : planeChart l ∈ W := by rw [← leftEq]; exact leftNearW
    have rightW : planeChart r ∈ W := by rw [← rightEq]; exact rightNearW
    have leftCut : planeChart l ∉ K := by rw [← leftEq]; exact leftOff
    have rightCut : planeChart r ∉ K := by rw [← rightEq]; exact rightOff
    have fromLeft (h : l ∈ s) := throughout (planeChart l) (mem_image_of_mem _ h)
    have fromRight (h : r ∈ s) := throughout (planeChart r) (mem_image_of_mem _ h)
    rcases classify l leftW leftCut with li | lo <;> rcases classify r rightW rightCut with ri | ro
    · exact (distinct ((fromLeft li).trans (fromRight ri).symm)).elim
    · left
      exact ⟨li, ro, (fromLeft li).symm.trans (by rw [← leftEq]; exact leftIndex)⟩
    · right
      exact ⟨ri, lo, (fromRight ri).symm.trans (by rw [← rightEq]; exact rightIndex)⟩
    · have outside (y) (hy : y ∉ closure s) : planeChart y ∉ closure D := by
        unfold D
        rwa [← planeChart.image_closure, planeChart.injective.mem_set_image]
      have avoid : W ∩ (closure D)ᶜ ⊆ Kᶜ := by
        rintro _ ⟨_, out⟩ hit
        rw [show K = _ from loopImage loop] at hit
        apply out
        unfold D
        rw [← planeChart.image_closure]
        exact image_mono (traceSub.trans frontier_subset_closure) hit
      exact (distinct (constant exterior avoid ⟨leftW, outside l lo⟩ ⟨rightW, outside r ro⟩)).elim
  have possible : index (planeChart x) = high ∨ index (planeChart x) = high - 1 :=
    levels _ (off (mem_image_of_mem _ inside))
  rcases possible with left | right
  · refine .inl ⟨left, fun t ht w d => ?_⟩
    filter_upwards [nearNormal t ht w d] with ε h
    exact h.elim (fun l => ⟨l.1, l.2.1⟩) fun r =>
      (one_ne_zero (sub_eq_self.mp (r.2.2.symm.trans left))).elim
  · refine .inr ⟨right, fun t ht w d => ?_⟩
    filter_upwards [nearNormal t ht w d] with ε h
    exact h.elim (fun l => (one_ne_zero (sub_eq_self.mp (right.symm.trans l.2.2))).elim)
      fun r => ⟨r.1, r.2.1⟩

theorem p128_l19 {s : Set Plane} (domain : PiecewiseDomain s)
    {n : ℕ} (paths : Fin n → Loop) (apart : Pairwise (Function.onFun Disjoint fun j => (paths j).trace))
    (boundary : frontier s = ⋃ j, (paths j).trace) (i : Fin n) :
    DomainOnLeft s (paths i) ∨ DomainOnRight s (paths i) := by
  obtain ⟨x, hx⟩ := domain.2.1.nonempty
  obtain ⟨_, _, orientation, _⟩ := sideIndices domain paths apart boundary i hx
  exact orientation.imp And.right And.right

abbrev ConsistentBoundarySide := @p128_l19

/-- Inside is the bounded component of a simple loop's complement. -/
def Encloses (loop : Loop) (x : Plane) := x ∉ loop.trace ∧
  IsBounded (connectedComponentIn (planeChart '' loop.trace)ᶜ (planeChart x))

private lemma indexInside (loop : Loop) (x : Plane) (off : x ∉ loop.trace) :
    (Encloses loop x ↔ TurnIndex loop x ≠ 0) ∧
      (TurnIndex loop x = 0 ∨ TurnIndex loop x = 1 ∨ TurnIndex loop x = -1) := by
  obtain ⟨inner, outer, ⟨_, bounded⟩, ⟨_, unbounded⟩, _, split, unit, zero⟩ :=
    piecewiseJordanCurveTheorem loop.complexSimple
  have misses : planeChart x ∉ loop.complexPath '' Icc loop.a loop.b := by
    rwa [loopImage, planeChart.injective.mem_set_image]
  have here := mem_connectedComponentIn (show planeChart x ∈
    (loop.complexPath '' Icc loop.a loop.b)ᶜ from misses)
  unfold Encloses TurnIndex
  rw [← loopImage]
  rcases split _ misses with inside | outside
  · have index := unit.imp (fun h => h _ (inside.subset here)) (fun h => h _ (inside.subset here))
    exact ⟨⟨fun _ => index.elim (fun h => h.symm ▸ one_ne_zero) (fun h => h.symm ▸ neg_ne_zero.mpr one_ne_zero),
      fun _ => ⟨off, inside.symm ▸ bounded⟩⟩, .inr index⟩
  · rw [zero _ (outside.subset here), outside]
    simp [unbounded]

private lemma oneBoundary {s : Set Plane} (domain : PiecewiseDomain s)
    {n : ℕ} (paths : Fin n → Loop) (apart : Pairwise (Function.onFun Disjoint fun j => (paths j).trace))
    (boundary : frontier s = ⋃ j, (paths j).trace) (i : Fin n)
    (connected : IsConnected (frontier s)) {x : Plane} (inside : x ∈ s) :
    Encloses (paths i) x := by
  let others := ⋃ j ∈ Finset.univ.erase i, (paths j).trace
  have closed : IsClosed others := isClosed_biUnion_finset
    fun j _ => (loopCompact (paths j)).isClosed
  have full : frontier s ⊆ (paths i).trace := by
    have covers {z} (hz : z ∈ frontier s) : z ∈ (paths i).trace ∨ z ∈ others := by
      obtain ⟨j, onJ⟩ := mem_iUnion.mp (boundary.subset hz)
      by_cases same : j = i
      · exact .inl (same ▸ onJ)
      exact .inr (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨same, Finset.mem_univ _⟩, onJ⟩)
    have disjoint : Disjoint (paths i).trace others := by
      apply disjoint_left.mpr
      intro z here hit
      obtain ⟨j, hj, onJ⟩ := mem_iUnion₂.mp hit
      exact disjoint_left.mp (apart (Finset.mem_erase.mp hj).1) onJ here
    let y := xy ((paths i).path (paths i).a)
    have member : y ∈ (paths i).trace :=
      ⟨_, left_mem_Icc.mpr (paths i).pieces.1.le, rfl⟩
    intro z hz
    by_contra off
    obtain ⟨w, edge, outside, away⟩ := connected.isPreconnected _ _
      closed.isOpen_compl (loopCompact (paths i)).isClosed.isOpen_compl
      (fun _ h => (covers h).imp (fun h => disjoint_left.mp disjoint h)
        (fun h => disjoint_left.mp disjoint.symm h))
      ⟨y, boundary.symm.subset (mem_iUnion.mpr ⟨i, member⟩), disjoint_left.mp disjoint member⟩
      ⟨z, hz, off⟩
    exact (covers edge).elim away outside
  have off : x ∉ (paths i).trace := fun hit =>
    (boundary.symm.subset (mem_iUnion.mpr ⟨i, hit⟩)).2 (domain.2.2.1.interior_eq.symm ▸ inside)
  have miss : planeChart x ∉ planeChart '' (paths i).trace := by
    rwa [planeChart.injective.mem_set_image]
  have contained : connectedComponentIn (planeChart '' (paths i).trace)ᶜ (planeChart x) ⊆
      planeChart '' s := by
    apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (planeChart.isOpenMap _ domain.2.2.1)
      ⟨planeChart x, mem_connectedComponentIn miss, mem_image_of_mem _ inside⟩
    rintro y ⟨near, inComponent⟩
    by_contra outside
    have edge : y ∈ frontier (planeChart '' s) :=
      ⟨near, fun h => outside (interior_subset h)⟩
    rw [← planeChart.image_frontier] at edge
    exact connectedComponentIn_subset _ _ inComponent (image_mono full edge)
  exact ⟨off, (domain.1.isCompact_closure.image planeChart.continuous).isBounded.subset
    (contained.trans (image_mono subset_closure))⟩

private lemma movingPoint (loop : Loop) :
    ∃ t ∈ Ioo loop.a loop.b, ∃ w, HasDerivAt loop.path w t := by
  apply loop.pieces.induct (P := fun a b => ∃ t ∈ Ioo a b, ∃ w, HasDerivAt loop.path w t)
  · rintro a b c _ _ bc _ ⟨t, ht, w, velocity⟩ _
    exact ⟨t, ⟨ht.1, ht.2.trans bc⟩, w, velocity⟩
  rintro a b _ _ ⟨span, velocity, ⟨derivative, _⟩, _⟩
  obtain ⟨t, before, after⟩ := exists_between span
  exact ⟨t, ⟨before, after⟩, _, (derivative t ⟨before.le, after.le⟩).hasDerivAt
    (Icc_mem_nhds before after)⟩

theorem p129_l03 {s : Set Plane} (domain : PiecewiseDomain s)
    {n : ℕ} (paths : Fin n → Loop) (apart : Pairwise (Function.onFun Disjoint fun j => (paths j).trace))
    (boundary : frontier s = ⋃ j, (paths j).trace) (i : Fin n)
    (positive : PositiveLoop s (paths i)) {x : Plane} (inside : x ∈ s) :
    (IsConnected (frontier s) → Encloses (paths i) x) ∧
    (∀ y ∈ s, Encloses (paths i) y ↔ Encloses (paths i) x) ∧
    ∀ z, Encloses (paths i) z → TurnIndex (paths i) z =
      if Encloses (paths i) x then 1 else -1 := by
  obtain ⟨high, unit, side, levels, constant⟩ := sideIndices domain paths apart boundary i inside
  have misses (y) (hy : y ∈ s) : y ∉ (paths i).trace := fun hit =>
    (boundary.symm.subset (mem_iUnion.mpr ⟨i, hit⟩)).2 (domain.2.2.1.interior_eq.symm ▸ hy)
  refine ⟨fun connected => oneBoundary domain paths apart boundary i connected inside, ?_, ?_⟩
  · intro y hy
    rw [(indexInside _ _ (misses y hy)).1, (indexInside _ _ (misses x inside)).1, constant y hy]
  have index : TurnIndex (paths i) x = high := by
    rcases side with left | right
    · exact left.1
    obtain ⟨t, ht, w, speed⟩ := movingPoint (paths i)
    obtain ⟨ε, leftIn, _, leftOut⟩ := ((positive t ht w speed).and (right.2 t ht w speed)).exists
    exact (leftOut (subset_closure leftIn)).elim
  intro z enclosed
  have nonzero := (indexInside _ _ enclosed.1).1.mp enclosed
  rw [(indexInside _ _ (misses x inside)).1, index]
  rcases unit with rfl | rfl
  · rw [if_pos one_ne_zero]
    exact (levels z enclosed.1).resolve_right fun eq => nonzero (eq.trans (sub_self _))
  · rw [if_neg (not_not.mpr rfl)]
    exact ((levels z enclosed.1).resolve_left nonzero).trans (zero_sub _)

abbrev PositiveOuterAndHoleDirections := @p129_l03

end Lebl.BasicAnalysis2.Chapter10

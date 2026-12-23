import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Boundary
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Crossings
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Reversal
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Filter Set Metric Chapter03
open scoped Real Topology RealInnerProductSpace
variable {a b c r : ℝ} {γ : ℝ → ℂ} {p : ℂ}

-- On a sufficiently short initial arc, the secant and the velocity make
-- an acute angle. The squared distance therefore increases strictly.
private lemma radialIncrease (path : Pieces true γ a b) :
    ∃ d ∈ Ioc a b, StrictMonoOn (fun s => ‖γ s - γ a‖) (Icc a d) := by
  induction path with
  | @join a u b left right first _ =>
    obtain ⟨d, hd, increases⟩ := first
    exact ⟨d, ⟨hd.1, hd.2.trans (Pieces.lt right).le⟩, increases⟩
  | @arc a b span v cont velocityCont tangent nonzero =>
    have near : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
      nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT span) Ioo_subset_Icc_self)
    have atStart := (velocityCont a (left_mem_Icc.mpr span.le)).tendsto.mono_left near
    have endpoint : HasDerivWithinAt γ (v a) (Ici a) a := by
      apply hasDerivWithinAt_Ici_of_tendsto_deriv
        (fun t ht => (tangent t ht).differentiableAt.differentiableWithinAt)
        ((cont a (left_mem_Icc.mpr span.le)).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT span)
      exact atStart.congr' ((eventually_mem_set.mpr (Ioo_mem_nhdsGT span)).mono
        fun t ht => (tangent t ht).deriv.symm)
    have secants := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl a)).mp endpoint.Ioi_of_Ici
    have acute : ∀ᶠ t in 𝓝[>] a, 0 < ⟪slope γ a t, v t⟫ :=
      (secants.inner atStart).eventually
        (eventually_gt_nhds (real_inner_self_pos.mpr (nonzero rfl a (left_mem_Icc.mpr span.le))))
    obtain ⟨d, positive, hd⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      (acute.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT span)))
    have bound := (hd (right_mem_Ioc.mpr positive)).2.2
    have growth : StrictMonoOn (fun t => ‖γ t - γ a‖ ^ 2) (Icc a d) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..)
        (((cont.mono (Icc_subset_Icc_right bound.le)).sub continuousOn_const).norm.pow 2)
      rw [interior_Icc]
      intro t ht
      obtain ⟨angle, arc⟩ := hd (Ioo_subset_Ioc_self ht)
      change 0 < deriv (fun t => ‖γ t - γ a‖ ^ 2) t
      rw [((tangent t arc).sub_const (γ a)).norm_sq.deriv]
      have secant := mul_pos (sub_pos.mpr ht.1) angle
      rw [← real_inner_smul_left, sub_smul_slope] at secant
      exact mul_pos (by norm_num) secant
    refine ⟨d, ⟨positive, bound.le⟩, ?_⟩
    intro s hs t ht lt
    exact lt_of_not_ge fun le => (growth hs ht lt).not_ge
      (pow_le_pow_left₀ (norm_nonneg _) le 2)

-- The radius is a coordinate on this branch, including at the initial point.
private lemma radialBranch (path : Pieces true γ a b) (injective : InjOn γ (Icc a b)) :
    ∃ R > 0, ∃ f : ℝ → ℂ, ContinuousOn f (Icc 0 R) ∧
      (∀ r ∈ Icc 0 R, ‖f r - γ a‖ = r ∧ f r ∈ γ '' Icc a b) ∧
      ∀ t ∈ Icc a b, ‖γ t - γ a‖ < R → γ t = f ‖γ t - γ a‖ := by
  obtain ⟨d, hd, growth⟩ := radialIncrease path
  let ρ := fun t => ‖γ t - γ a‖
  have initial : ρ a = 0 := by simp [ρ]
  have positive : 0 < ρ d := by
    rw [← initial]
    exact growth (left_mem_Icc.mpr hd.1.le) (right_mem_Icc.mpr hd.1.le) hd.1
  have cont := (p052_l28 path).mono (Icc_subset_Icc_right hd.2)
  have radiusCont : ContinuousOn ρ (Icc a d) := (cont.sub continuousOn_const).norm
  have maps : MapsTo ρ (Icc a d) (Icc 0 (ρ d)) := fun t ht =>
    ⟨norm_nonneg _, growth.monotoneOn ht (right_mem_Icc.mpr hd.1.le) ht.2⟩
  let forward : Icc a d → Icc 0 (ρ d) := fun t => ⟨ρ t, maps t.property⟩
  have increasing : StrictMono forward := fun s t lt => growth s.property t.property lt
  have onto : Function.Surjective forward := by
    intro r
    obtain ⟨s, hs, eq⟩ := intermediate_value_Icc hd.1.le radiusCont
      (show r.val ∈ Icc (ρ a) (ρ d) by rw [initial]; exact r.property)
    exact ⟨⟨s, hs⟩, Subtype.ext eq⟩
  let inverse := (StrictMono.orderIsoOfSurjective forward increasing onto).symm
  let time := fun r => if h : r ∈ Icc 0 (ρ d) then (inverse ⟨r,h⟩).val else a
  have timeCont : ContinuousOn time (Icc 0 (ρ d)) := by
    rw [continuousOn_iff_continuous_restrict]
    convert continuous_subtype_val.comp inverse.continuous using 1
    ext r
    change time r.val = (inverse r).val
    simp only [time, dif_pos r.property]
  have times : MapsTo time (Icc 0 (ρ d)) (Icc a d) := by
    intro r hr
    simpa only [time, dif_pos hr] using (inverse ⟨r,hr⟩).property
  have radiusTime (r) (hr : r ∈ Icc 0 (ρ d)) : ρ (time r) = r := by
    simp only [time, dif_pos hr]
    exact congrArg Subtype.val (inverse.symm_apply_apply ⟨r,hr⟩)
  have whole : ContinuousOn ρ (Icc a b) :=
    ((p052_l28 path).sub continuousOn_const).norm
  obtain ⟨u, hu, nearest⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hd.2) (whole.mono (Icc_subset_Icc_left hd.1.le))
  have away : 0 < ρ u := norm_pos_iff.mpr (sub_ne_zero.mpr fun eq =>
    (hd.1.trans_le hu.1).ne' (injective ⟨hd.1.le.trans hu.1, hu.2⟩
      (left_mem_Icc.mpr path.lt.le) eq))
  have restrictRadius : Icc 0 (min (ρ d) (ρ u)) ⊆ Icc 0 (ρ d) :=
    Icc_subset_Icc_right (min_le_left ..)
  refine ⟨min (ρ d) (ρ u), lt_min positive away, γ ∘ time,
    (cont.comp timeCont times).mono restrictRadius, ?_, ?_⟩
  · exact fun r hr => ⟨radiusTime r (restrictRadius hr), time r,
      Icc_subset_Icc_right hd.2 (times (restrictRadius hr)), rfl⟩
  intro t ht small
  have before : t ≤ d := le_of_not_gt fun later =>
    (lt_min_iff.mp small).2.not_ge (nearest ⟨later.le, ht.2⟩)
  have within := maps (show t ∈ Icc a d from ⟨ht.1, before⟩)
  exact congrArg γ (growth.injOn ⟨ht.1, before⟩ (times within) (radiusTime (ρ t) within).symm)

private structure RadialPair (K : Set ℂ) (p : ℂ) (R : ℝ) (f g : ℝ → ℂ) : Prop where
  positive : 0 < R
  center : p ∈ K
  first : ContinuousOn f (Ioo 0 R)
  second : ContinuousOn g (Ioo 0 R)
  firstRadius : ∀ r ∈ Ioo 0 R, ‖f r - p‖ = r
  secondRadius : ∀ r ∈ Ioo 0 R, ‖g r - p‖ = r
  distinct : ∀ r ∈ Ioo 0 R, f r ≠ g r
  trace : ∀ z, ‖z - p‖ ∈ Ioo 0 R → (z ∈ K ↔ z = f ‖z - p‖ ∨ z = g ‖z - p‖)

private lemma twoBranches (path : RegularPath γ a b) (injective : InjOn γ (Icc a b))
    (inside : c ∈ Ioo a b) {ε : ℝ} (small : 0 < ε) :
    ∃ R ≤ ε, ∃ f g, RadialPair (γ '' Icc a b) (γ c) R f g := by
  let left : Track univ := ⟨a, c, γ, Pieces.sub path le_rfl inside.1 inside.2.le,
    fun _ _ => trivial⟩
  have reverse : Pieces true (fun t => γ (-t)) (-c) (-a) := left.back.path
  have before {t : ℝ} (ht : t ∈ Icc (-c) (-a)) : -t ∈ Icc a c :=
    ⟨le_neg.mpr ht.2, neg_le.mpr ht.1⟩
  have leftPart : Icc a c ⊆ Icc a b := Icc_subset_Icc_right inside.2.le
  have rightPart : Icc c b ⊆ Icc a b := Icc_subset_Icc_left inside.1.le
  have reverseInj : InjOn (fun t => γ (-t)) (Icc (-c) (-a)) := by
    intro t ht s hs eq
    exact neg_injective (injective (leftPart (before ht)) (leftPart (before hs)) eq)
  obtain ⟨A, posA, f, cf, first, coverLeft⟩ := radialBranch reverse reverseInj
  simp only [neg_neg] at first coverLeft
  obtain ⟨B, posB, g, cg, second, coverRight⟩ := radialBranch
    (Pieces.sub path inside.1.le inside.2 le_rfl) (injective.mono rightPart)
  let R := min ε (min A B)
  have inA {r} (hr : r ∈ Ioo 0 R) : r ∈ Icc 0 A :=
    ⟨hr.1.le, hr.2.le.trans ((min_le_right ..).trans (min_le_left ..))⟩
  have inB {r} (hr : r ∈ Ioo 0 R) : r ∈ Icc 0 B :=
    ⟨hr.1.le, hr.2.le.trans ((min_le_right ..).trans (min_le_right ..))⟩
  refine ⟨R, min_le_left .., f, g, ⟨lt_min small (lt_min posA posB),
    ⟨c, Ioo_subset_Icc_self inside, rfl⟩, cf.mono (fun _ => inA), cg.mono (fun _ => inB),
    fun r hr => (first r (inA hr)).1, fun r hr => (second r (inB hr)).1, ?_, ?_⟩⟩
  · intro r hr same
    obtain ⟨radius, s, hs, es⟩ := first r (inA hr)
    obtain ⟨t, ht, et⟩ := (second r (inB hr)).2
    have eq := injective (leftPart (before hs)) (rightPart ht) (es.trans (same.trans et.symm))
    have atCenter := le_antisymm (before hs).2 (ht.1.trans_eq eq.symm)
    change γ (-s) = f r at es
    rw [← es, atCenter, sub_self, norm_zero] at radius
    exact hr.1.ne radius
  intro z hz
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases le_total s c with earlier | later
    · left
      simpa only [neg_neg] using coverLeft (-s) ⟨neg_le_neg earlier, neg_le_neg hs.1⟩
        (by simpa only [neg_neg] using (lt_min_iff.mp (lt_min_iff.mp hz.2).2).1)
    · exact .inr (coverRight s ⟨later, hs.2⟩ (lt_min_iff.mp (lt_min_iff.mp hz.2).2).2)
  · rintro (leftHit | rightHit)
    · obtain ⟨s, hs, eq⟩ := (first _ (inA hz)).2
      exact ⟨-s, leftPart (before hs), eq.trans leftHit.symm⟩
    · obtain ⟨s, hs, eq⟩ := (second _ (inB hz)).2
      exact ⟨s, rightPart hs, eq.trans rightHit.symm⟩

namespace RadialPair
variable {K : Set ℂ} {R : ℝ} {f g : ℝ → ℂ} (pair : RadialPair K p R f g)
include pair

-- Cut each circle at its first intersection. The angle of the second
-- intersection then varies continuously, even if the two arcs form a cusp.
private def rotateFrom (p : ℂ) (f : ℝ → ℂ) (r θ : ℝ) :=
  p + (p - f r) * exp (θ * I)

private def relativeAngle (p : ℂ) (f : ℝ → ℂ) (z : ℂ) :=
  arg ((z - p) / (p - f ‖z - p‖))

private lemma radius (hr : r ∈ Ioo 0 R) (θ : ℝ) :
    ‖rotateFrom p f r θ - p‖ = r := by
  rw [rotateFrom, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I,
    mul_one, norm_sub_rev, pair.firstRadius r hr]

private lemma denominator (hr : r ∈ Ioo 0 R) : p - f r ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_sub_rev, pair.firstRadius r hr]; exact hr.1)

private lemma angleAt (hr : r ∈ Ioo 0 R) {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) :
    relativeAngle p f (rotateFrom p f r θ) = θ := by
  rw [relativeAngle, pair.radius hr, rotateFrom, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (pair.denominator hr), ← log_im]
  rw [log_exp (by simpa using hθ.1) (by simpa using hθ.2.le)]
  simp

private lemma polar {z : ℂ} (hz : ‖z - p‖ ∈ Ioo 0 R) :
    rotateFrom p f ‖z - p‖ (relativeAngle p f z) = z := by
  let ratio := (z - p) / (p - f ‖z - p‖)
  have unit : ‖ratio‖ = 1 := by
    unfold ratio
    rw [norm_div, norm_sub_rev p, pair.firstRadius _ hz,
      div_self hz.1.ne']
  have repr := norm_mul_exp_arg_mul_I ratio
  rw [unit, ofReal_one, one_mul] at repr
  change rotateFrom p f ‖z - p‖ (arg ratio) = z
  rw [rotateFrom, repr]
  unfold ratio
  rw [mul_div_cancel₀ _ (pair.denominator hz), add_sub_cancel]

private lemma angleRange {z : ℂ} (hz : ‖z - p‖ ∈ Ioo 0 R) (miss : z ≠ f ‖z - p‖) :
    relativeAngle p f z ∈ Ioo (-π) π := by
  refine ⟨neg_pi_lt_arg _, (arg_le_pi _).lt_of_ne ?_⟩
  intro eq
  have repr := pair.polar hz
  rw [relativeAngle, eq, rotateFrom, exp_pi_mul_I] at repr
  exact miss (by linear_combination -repr)

private lemma angleContinuous {D : Set ℂ} (range : ∀ z ∈ D, ‖z - p‖ ∈ Ioo 0 R)
    (miss : ∀ z ∈ D, z ≠ f ‖z - p‖) : ContinuousOn (relativeAngle p f) D := by
  have displacement : ContinuousOn (fun z => z - p) D := continuousOn_id.sub continuousOn_const
  apply continuousOn_arg.comp (displacement.div
    (continuousOn_const.sub (pair.first.comp displacement.norm range))
    (fun z hz => pair.denominator (range z hz)))
  intro z hz
  exact mem_slitPlane_iff_arg.mpr ⟨(pair.angleRange (range z hz) (miss z hz)).2.ne,
    div_ne_zero (norm_pos_iff.mp (range z hz).1) (pair.denominator (range z hz))⟩

private def angleBound (p : ℂ) (f g : ℝ → ℂ) (r : ℝ) := relativeAngle p f (g r)

private lemma boundRange (hr : r ∈ Ioo 0 R) : angleBound p f g r ∈ Ioo (-π) π :=
  pair.angleRange (z := g r) (by rwa [pair.secondRadius r hr])
    (by rw [pair.secondRadius r hr]; exact (pair.distinct r hr).symm)

private lemma boundCont : ContinuousOn (angleBound p f g) (Ioo 0 R) := by
  apply ContinuousOn.comp (g := relativeAngle p f) (s := Ioo 0 R) (t := g '' Ioo 0 R)
    _ pair.second (mapsTo_image _ _)
  apply pair.angleContinuous
  · rintro _ ⟨t, ht, rfl⟩
    rwa [pair.secondRadius t ht]
  · rintro _ ⟨t, ht, rfl⟩
    rw [pair.secondRadius t ht]
    exact (pair.distinct t ht).symm

private def sector (p : ℂ) (R : ℝ) (f : ℝ → ℂ) (lo hi : ℝ → ℝ) :=
  {z | ‖z - p‖ ∈ Ioo 0 R ∧ z ≠ f ‖z - p‖ ∧
    relativeAngle p f z ∈ Ioo (lo ‖z - p‖) (hi ‖z - p‖)}

private lemma sectorFacts {lo hi : ℝ → ℝ} (low : ContinuousOn lo (Ioo 0 R))
    (high : ContinuousOn hi (Ioo 0 R))
    (range : ∀ r ∈ Ioo 0 R, -π ≤ lo r ∧ lo r < hi r ∧ hi r ≤ π) :
    IsConnected (sector p R f lo hi) ∧ p ∈ closure (sector p R f lo hi) ∧
      ∀ r ∈ Ioo 0 R, rotateFrom p f r (lo r) ∈ closure (sector p R f lo hi) ∧
        rotateFrom p f r (hi r) ∈ closure (sector p R f lo hi) := by
  let S := sector p R f lo hi
  let sweep := fun w : ℝ × ℝ => rotateFrom p f w.1 (lo w.1 + w.2 * (hi w.1 - lo w.1))
  let box := Ioo 0 R ×ˢ Ioo (0:ℝ) 1
  have radial : ContinuousOn Prod.fst box := continuous_fst.continuousOn
  have into : MapsTo Prod.fst box (Ioo 0 R) := fun _ h => h.1
  have sweepCont : ContinuousOn sweep box := by
    have angle := (low.comp radial into).add (continuous_snd.continuousOn.mul
      ((high.comp radial into).sub (low.comp radial into)))
    exact continuousOn_const.add ((continuousOn_const.sub (pair.first.comp radial into)).mul
      (((continuous_ofReal.comp_continuousOn angle).mul continuousOn_const).cexp))
  have onCircle {r θ : ℝ} (hr : r ∈ Ioo 0 R) (between : θ ∈ Ioo (lo r) (hi r)) :
      rotateFrom p f r θ ∈ S := by
    obtain ⟨left, _, right⟩ := range r hr
    have bounds : θ ∈ Ioo (-π) π := ⟨left.trans_lt between.1, between.2.trans_le right⟩
    have angle := pair.angleAt hr bounds
    refine ⟨by rwa [pair.radius hr], ?_, by rwa [pair.radius hr, angle]⟩
    rw [pair.radius hr]
    intro eq
    have slit := expSlit bounds.1 bounds.2
    have turn : exp (θ * I) = -1 := by
      apply mul_left_cancel₀ (pair.denominator hr)
      unfold rotateFrom at eq
      linear_combination eq
    rw [turn] at slit
    norm_num [Slit, p091_l15, mem_slitPlane_iff] at slit
  have covers : sweep '' box = S := by
    ext z
    constructor
    · rintro ⟨⟨r,u⟩, ⟨hr,hu⟩, rfl⟩
      have width := (range r hr).2.1
      apply onCircle hr
      change lo r < lo r + u * (hi r - lo r) ∧ lo r + u * (hi r - lo r) < hi r
      constructor <;> nlinarith [hu.1, hu.2]
    · rintro ⟨hr, _, lowAngle, highAngle⟩
      let r := ‖z - p‖
      let θ := relativeAngle p f z
      have width := sub_pos.mpr (range r hr).2.1
      refine ⟨(r, (θ - lo r) / (hi r - lo r)), ⟨hr, div_pos (sub_pos.mpr lowAngle) width,
        (div_lt_one width).mpr (sub_lt_sub_right highAngle _)⟩, ?_⟩
      change rotateFrom p f r (lo r + (θ - lo r) / (hi r - lo r) * (hi r - lo r)) = z
      rw [div_mul_cancel₀ _ width.ne', add_sub_cancel]
      exact pair.polar hr
  have connected : IsConnected S := by
    rw [← covers]
    exact ((isConnected_Ioo pair.positive).prod (isConnected_Ioo zero_lt_one)).image sweep sweepCont
  refine ⟨connected, ?_, ?_⟩
  · apply Metric.mem_closure_iff.mpr
    intro ε pos
    obtain ⟨r, positive, bound⟩ := exists_between (lt_min pair.positive pos)
    have hr := show r ∈ Ioo 0 R from ⟨positive, (lt_min_iff.mp bound).1⟩
    obtain ⟨θ, lower, upper⟩ := exists_between (range r hr).2.1
    exact ⟨_, onCircle hr ⟨lower, upper⟩, by
      rw [dist_comm, dist_eq_norm, pair.radius hr]; exact (lt_min_iff.mp bound).2⟩
  intro r hr
  have circle : Continuous (rotateFrom p f r) := by unfold rotateFrom; fun_prop
  have edge : MapsTo (rotateFrom p f r) (closure (Ioo (lo r) (hi r))) (closure S) :=
    (show MapsTo (rotateFrom p f r) (Ioo (lo r) (hi r)) S from
      fun _ h => onCircle hr h).closure circle
  have width := (range r hr).2.1
  rw [closure_Ioo width.ne] at edge
  exact ⟨edge (left_mem_Icc.mpr width.le), edge (right_mem_Icc.mpr width.le)⟩

end RadialPair

/-- The two sides are exactly the components, and every local trace point
is approached from each side. -/
def SeparatesLocally (K W : Set ℂ) :=
  ∃ L H : Set ℂ, IsConnected L ∧ IsConnected H ∧ Disjoint L H ∧ W \ K = L ∪ H ∧
    W ∩ K ⊆ closure L ∧ W ∩ K ⊆ closure H ∧
    ∀ z ∈ W \ K, connectedComponentIn (W \ K) z = L ∨ connectedComponentIn (W \ K) z = H

namespace RadialPair
variable {K : Set ℂ} {R : ℝ} {f g : ℝ → ℂ} (pair : RadialPair K p R f g)
include pair

private lemma separate : SeparatesLocally K (ball p R) := by
  let θ := angleBound p f g
  let L := sector p R f (fun _ => -π) θ
  let H := sector p R f θ (fun _ => π)
  let D := ball p R \ K
  obtain ⟨lower, lowCenter, lowEdges⟩ := pair.sectorFacts
    (lo := fun _ => -π) continuousOn_const pair.boundCont
    (fun r hr => ⟨le_rfl, (pair.boundRange hr).1, (pair.boundRange hr).2.le⟩)
  obtain ⟨upper, highCenter, highEdges⟩ := pair.sectorFacts
    (hi := fun _ => π) pair.boundCont continuousOn_const
    (fun r hr => ⟨(pair.boundRange hr).1.le, (pair.boundRange hr).2, le_rfl⟩)
  have radiusIn (z) (hz : z ∈ D) : ‖z - p‖ ∈ Ioo 0 R :=
    ⟨norm_pos_iff.mpr (sub_ne_zero.mpr (fun eq => hz.2 (eq.symm ▸ pair.center))),
      by simpa [dist_eq_norm] using hz.1⟩
  have miss (z) (hz : z ∈ D) : z ≠ f ‖z - p‖ := fun eq =>
    hz.2 ((pair.trace z (radiusIn z hz)).mpr (.inl eq))
  have secondAngle {r} (hr : r ∈ Ioo 0 R) :
      rotateFrom p f r (θ r) = g r := by
    have eq := pair.polar (z := g r) (by rwa [pair.secondRadius r hr])
    rw [pair.secondRadius r hr] at eq
    exact eq
  have different (z) (hz : z ∈ D) : relativeAngle p f z ≠ θ ‖z - p‖ := by
    intro equal
    have repr := pair.polar (radiusIn z hz)
    rw [equal, secondAngle (radiusIn z hz)] at repr
    exact hz.2 ((pair.trace z (radiusIn z hz)).mpr (.inr repr.symm))
  have off {z} (hr : ‖z - p‖ ∈ Ioo 0 R) (cut : z ≠ f ‖z - p‖)
      (angle : relativeAngle p f z ≠ θ ‖z - p‖) : z ∈ D := by
    refine ⟨by simpa [dist_eq_norm] using hr.2, fun hit => ?_⟩
    exact angle (congrArg (relativeAngle p f) (((pair.trace z hr).mp hit).resolve_left cut))
  have covers : D = L ∪ H := by
    ext z
    constructor
    · intro hz
      have hr := radiusIn z hz
      have cut := miss z hz
      have bounds := pair.angleRange hr cut
      exact (different z hz).lt_or_gt.imp
        (fun lt => ⟨hr, cut, bounds.1, lt⟩) (fun gt => ⟨hr, cut, gt, bounds.2⟩)
    · exact fun h => h.elim (fun lo => off lo.1 lo.2.1 lo.2.2.2.ne)
        (fun hi => off hi.1 hi.2.1 hi.2.2.1.ne')
  have approach : ball p R ∩ K ⊆ closure L ∩ closure H := by
    intro z hz
    by_cases center : z = p
    · subst z
      exact ⟨lowCenter, highCenter⟩
    have hr : ‖z - p‖ ∈ Ioo 0 R :=
      ⟨norm_pos_iff.mpr (sub_ne_zero.mpr center), by simpa [dist_eq_norm] using hz.1⟩
    obtain ⟨lowFirst, lowSecond⟩ := lowEdges _ hr
    obtain ⟨highSecond, highFirst⟩ := highEdges _ hr
    rcases (pair.trace z hr).mp hz.2 with first | second
    · have start : rotateFrom p f ‖z - p‖ (-π) = z := by
        rw [rotateFrom, ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I, inv_neg, inv_one, ← first]
        ring
      have finish : rotateFrom p f ‖z - p‖ π = z := by
        rw [rotateFrom, exp_pi_mul_I, ← first]; ring
      exact ⟨start ▸ lowFirst, finish ▸ highFirst⟩
    · have eq := (secondAngle hr).trans second.symm
      exact ⟨eq ▸ lowSecond, eq ▸ highSecond⟩
  refine ⟨L, H, lower, upper, disjoint_left.mpr (fun _ low high =>
    low.2.2.2.not_ge high.2.2.1.le), covers,
    fun _ h => (approach h).1, fun _ h => (approach h).2, ?_⟩
  intro z hz
  let C := connectedComponentIn D z
  have sub : C ⊆ D := connectedComponentIn_subset _ _
  have connected : IsPreconnected C := isPreconnected_connectedComponentIn
  have compare := (pair.angleContinuous radiusIn miss).sub
    (pair.boundCont.comp (continuous_id.sub continuous_const).norm.continuousOn radiusIn)
  have ordered {x y} (hx : x ∈ C) (hy : y ∈ C) (low : x ∈ L) (high : y ∈ H) : False := by
    obtain ⟨w, hw, eq⟩ := connected.intermediate_value hx hy (compare.mono sub)
      (show (0:ℝ) ∈ Icc _ _ from ⟨sub_nonpos.mpr low.2.2.2.le, sub_nonneg.mpr high.2.2.1.le⟩)
    exact different w (sub hw) (sub_eq_zero.mp eq)
  have here : z ∈ C := mem_connectedComponentIn hz
  have split : D ⊆ L ∪ H := covers.subset
  rcases split hz with low | high
  · exact .inl (Subset.antisymm (fun w hw => (split (sub hw)).resolve_right (ordered here hw low))
      (lower.isPreconnected.subset_connectedComponentIn low (subset_union_left.trans covers.symm.subset)))
  · exact .inr (Subset.antisymm (fun w hw => (split (sub hw)).resolve_left
      (fun low => ordered hw here low high))
      (upper.isPreconnected.subset_connectedComponentIn high (subset_union_right.trans covers.symm.subset)))

end RadialPair

private lemma separationInBall (path : RegularPath γ a b) (injective : InjOn γ (Icc a b))
    (point : p ∈ γ '' Ioo a b) {V : Set ℂ} (near : V ∈ 𝓝 p) :
    ∃ R > 0, ball p R ⊆ V ∧ SeparatesLocally (γ '' Icc a b) (ball p R) := by
  obtain ⟨c, inside, rfl⟩ := point
  obtain ⟨ε, positive, contained⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨R, bound, f, g, pair⟩ := twoBranches path injective inside positive
  exact ⟨R, pair.positive, (ball_subset_ball bound).trans contained, pair.separate⟩

theorem lemma_4_7_2 (path : RegularPath γ a b) (injective : InjOn γ (Icc a b))
    (point : p ∈ γ '' Ioo a b) {V : Set ℂ} (openV : IsOpen V) (inside : p ∈ V) :
    ∃ W ⊆ V, IsConnected W ∧ IsOpen W ∧ p ∈ W ∧ SeparatesLocally (γ '' Icc a b) W := by
  obtain ⟨R, positive, contained, sides⟩ :=
    separationInBall path injective point (openV.mem_nhds inside)
  exact ⟨_, contained, (convex_ball p R).isConnected ⟨p, mem_ball_self positive⟩,
    isOpen_ball, mem_ball_self positive, sides⟩

abbrev LocalSeparation := @lemma_4_7_2

theorem exercise_4_7_1 (path : RegularPath γ a b) (injective : InjOn γ (Icc a b))
    (point : p ∈ γ '' Ioo a b) {V : Set ℂ} (near : V ∈ 𝓝 p) :
    ∃ R > 0, ball p R ⊆ V ∧ SeparatesLocally (γ '' Icc a b) (ball p R) :=
  separationInBall path injective point near

abbrev DiscSeparation := @exercise_4_7_1

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04

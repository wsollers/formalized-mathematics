import Kinsey.TopologyOfSurfaces.Chapter01.Equivalence
import Kinsey.TopologyOfSurfaces.Chapter01.Logarithms
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Affine
import Mathlib.Tactic.NormNum

noncomputable section
namespace Kinsey.TopologyOfSurfaces.Chapter01
open Set Metric

def arcMap {X : Type*} [TopologicalSpace X] [T2Space X] {f : unitInterval → X}
    (hf : Continuous f) (hi : Function.Injective f) : unitInterval ≃ₜ range f :=
  (hf.isClosedEmbedding hi).isEmbedding.toHomeomorph

def segmentMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (h : x ≠ y) : unitInterval ≃ₜ segment ℝ x y := by
  let f : unitInterval → E := fun t => AffineMap.lineMap x y (t : ℝ)
  have hf : Continuous f := AffineMap.lineMap_continuous.comp continuous_subtype_val
  have hi : Function.Injective f :=
    (AffineMap.lineMap_injective ℝ h).comp Subtype.val_injective
  refine (arcMap hf hi).trans (Homeomorph.setCongr ?_)
  rw [segment_eq_image_lineMap]
  ext z
  exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.property, ht⟩, fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩⟩

theorem p008_l05 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : E} (hab : a ≠ b) (hcd : c ≠ d) :
    definition_1_2 (segment ℝ a b) (segment ℝ c d) :=
  ⟨(segmentMap hab).symm.trans (segmentMap hcd)⟩

abbrev AnyTwoSegments := @p008_l05

theorem p008_l07 (m n : ℝ) :
    definition_1_2 (range fun t : ℝ => (t, m * |t|)) (range fun t : ℝ => (t, n * |t|)) := by
  have h (r : ℝ) := isEmbedding_graph (show Continuous (fun t : ℝ => r * |t|) by fun_prop)
  exact ⟨(h m).toHomeomorph.symm.trans (h n).toHomeomorph⟩

abbrev BentRays := p008_l07

theorem figure_1_1_arcs {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {f : unitInterval → X} {g : unitInterval → Y}
    (hf : Continuous f) (hi : Function.Injective f) (hg : Continuous g)
    (hj : Function.Injective g) : definition_1_2 (range f) (range g) :=
  ⟨(arcMap hf hi).symm.trans (arcMap hg hj)⟩

abbrev SimpleArcImages := @figure_1_1_arcs

theorem figure_1_1_boundaries {s : Set ℂ} (hc : Convex ℝ s)
    (hi : (interior s).Nonempty) (hb : Bornology.IsBounded s) :
    definition_1_2 (frontier s) Circle ∧ definition_1_2 (closure s) Disc := by
  obtain ⟨e, -, he, hf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hb
  exact ⟨⟨(e.image _).trans (Homeomorph.setCongr hf)⟩,
    ⟨(e.image _).trans (Homeomorph.setCongr he)⟩⟩

abbrev ConvexPlaneFigures := @figure_1_1_boundaries

theorem p008_l07_loops {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {f : Circle → X} {g : Circle → Y}
    (hf : Continuous f) (hi : Function.Injective f) (hg : Continuous g)
    (hj : Function.Injective g) : definition_1_2 (range f) (range g) :=
  ⟨(hf.isClosedEmbedding hi).isEmbedding.toHomeomorph.symm.trans
    (hg.isClosedEmbedding hj).isEmbedding.toHomeomorph⟩

abbrev SimpleClosedOutlines := @p008_l07_loops

theorem p008_l15 : ¬ definition_1_2 unitInterval Circle := by
  rintro ⟨e⟩
  let c : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have h : IsPreconnected ({c}ᶜ : Set unitInterval) := by
    rw [← e.isPreconnected_image, e.image_compl, image_singleton]
    exact (Circle.isPathConnected_compl_singleton _).isConnected.isPreconnected
  have h₀ : (0 : unitInterval) ∈ ({c}ᶜ : Set unitInterval) := by
    intro he
    have : (0 : ℝ) = 1 / 2 := congrArg Subtype.val (show (0 : unitInterval) = c from he)
    norm_num at this
  have h₁ : (1 : unitInterval) ∈ ({c}ᶜ : Set unitInterval) := by
    intro he
    have : (1 : ℝ) = 1 / 2 := congrArg Subtype.val (show (1 : unitInterval) = c from he)
    norm_num at this
  exact h.Icc_subset h₀ h₁ (show c ∈ Icc (0 : unitInterval) 1 from c.property) rfl

abbrev ArcIsNotCircle := p008_l15

theorem p008_l18 :
    (sphere (0 : ℂ) 1)ᶜ = ball 0 1 ∪ {z : ℂ | 1 < ‖z‖} ∧
    IsConnected (ball (0 : ℂ) 1) ∧ Bornology.IsBounded (ball (0 : ℂ) 1) ∧
    IsConnected {z : ℂ | 1 < ‖z‖} ∧ ¬ IsPreconnected (sphere (0 : ℂ) 1)ᶜ := by
  let outer : Set ℂ := {z | 1 < ‖z‖}
  have splitSet : (sphere (0 : ℂ) 1)ᶜ = ball 0 1 ∪ outer := by
    ext z
    rw [mem_compl_iff, mem_sphere_zero_iff_norm, mem_union, mem_ball_zero_iff]
    exact ne_iff_lt_or_gt
  let scale (p : Circle × ℝ) := (p.2 : ℂ) * (p.1 : ℂ)
  have hc : Continuous scale :=
    (Complex.continuous_ofReal.comp continuous_snd).mul
      ((show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtype_val).comp continuous_fst)
  have ho : outer = scale '' (univ ×ˢ Ioi 1) := by
    ext z
    constructor
    · intro hz
      have hp : 0 < ‖z‖ := zero_lt_one.trans (show 1 < ‖z‖ from hz)
      have hn := Complex.ofReal_ne_zero.mpr hp.ne'
      let w : Circle := ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_self hp.ne'])⟩
      exact ⟨(w, ‖z‖), ⟨mem_univ _, hz⟩, mul_div_cancel₀ z hn⟩
    · rintro ⟨⟨z, r⟩, ⟨-, hr⟩, rfl⟩
      change 1 < r at hr
      change 1 < ‖(r : ℂ) * (z : ℂ)‖
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (zero_lt_one.trans hr).le]
      exact hr
  have hco : IsConnected outer := by
    rw [ho]
    exact (isConnected_univ.prod isConnected_Ioi).image _ hc.continuousOn
  have hci := isConnected_ball (x := (0 : ℂ)) zero_lt_one
  refine ⟨splitSet, hci, isBounded_ball, hco, ?_⟩
  rw [splitSet]
  intro h
  have hd : Disjoint (ball (0 : ℂ) 1) outer := by
    refine disjoint_left.mpr fun z hz ho' => ?_
    exact (show 1 < ‖z‖ from ho').not_ge (mem_ball_zero_iff.mp hz).le
  obtain ⟨x, hx⟩ := hci.nonempty
  obtain ⟨y, hy⟩ := hco.nonempty
  obtain ⟨z, -, hz⟩ := h (ball 0 1) outer isOpen_ball (isOpen_lt continuous_const continuous_norm)
    Subset.rfl ⟨x, Or.inl hx, hx⟩ ⟨y, Or.inr hy, hy⟩
  exact Set.disjoint_iff.mp hd hz

abbrev CircularSeparation := p008_l18

theorem p008_l20 {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (s : Set X) (a : X) (ha : a ∉ s) :
    IsPreconnected (s ×ˢ ({0} : Set ℝ))ᶜ := by
  let up := (univ : Set X) ×ˢ Ioi (0 : ℝ)
  let down := (univ : Set X) ×ˢ Iio (0 : ℝ)
  let bridge (b : X) := (up ∪ ({b} ×ˢ univ)) ∪ down
  have hc (b : X) : IsPreconnected (bridge b) := by
    have h : IsPreconnected up := isPreconnected_univ.prod isPreconnected_Ioi
    have joined : IsPreconnected (up ∪ ({b} ×ˢ univ)) := by
      refine IsPreconnected.union (b, (1 : ℝ)) ?_ ?_ h
        (isPreconnected_singleton.prod isPreconnected_univ)
      · exact ⟨trivial, mem_Ioi.mpr zero_lt_one⟩
      · exact ⟨rfl, trivial⟩
    refine IsPreconnected.union (b, (-1 : ℝ)) ?_ ?_ joined
      (isPreconnected_univ.prod isPreconnected_Iio)
    · exact Or.inr ⟨rfl, trivial⟩
    · exact ⟨trivial, mem_Iio.mpr neg_one_lt_zero⟩
  have hs (b : X) (hb : b ∉ s) : bridge b ⊆ (s ×ˢ ({0} : Set ℝ))ᶜ := by
    rintro ⟨x, y⟩ ((hu | hm) | hd) ⟨hx, hy⟩
    · exact (show 0 < y from hu.2).ne' hy
    · exact hb ((show x = b from hm.1) ▸ hx)
    · exact (show y < 0 from hd.2).ne hy
  apply isPreconnected_of_forall (a, 1)
  rintro ⟨x, y⟩ h
  have hp (b : X) : (a, (1 : ℝ)) ∈ bridge b :=
    Or.inl (Or.inl ⟨trivial, mem_Ioi.mpr zero_lt_one⟩)
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · exact ⟨_, hs a ha, hp a, Or.inr ⟨trivial, hy⟩, hc a⟩
  · exact ⟨_, hs x (fun hx => h ⟨hx, rfl⟩), hp x, Or.inl (Or.inr ⟨rfl, trivial⟩), hc x⟩
  · exact ⟨_, hs a ha, hp a, Or.inl (Or.inl ⟨trivial, hy⟩), hc a⟩

abbrev ProperFlatBarrierDoesNotSeparate := @p008_l20

theorem p008_l21 :
    ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))ᶜ =
      (univ ×ˢ Ioi 0) ∪ (univ ×ˢ Iio 0) ∧
    ¬ IsPreconnected ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))ᶜ ∧
    IsConnected ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) ∧
    IsConnected ((univ : Set ℝ) ×ˢ Iio (0 : ℝ)) ∧
    ∀ R : ℝ, ∃ p q : ℝ × ℝ, R < ‖p‖ ∧ R < ‖q‖ ∧ 0 < p.2 ∧ q.2 < 0 := by
  refine ⟨?_, ?_, isConnected_univ.prod isConnected_Ioi,
    isConnected_univ.prod isConnected_Iio, ?_⟩
  · ext p
    simp only [mem_compl_iff, mem_prod, mem_univ, true_and, mem_singleton_iff, mem_union,
      mem_Ioi, mem_Iio]
    exact ne_iff_lt_or_gt.trans or_comm
  · intro h
    have hn : ((0 : ℝ), (-1 : ℝ)) ∈ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))ᶜ := by simp
    have hp : ((0 : ℝ), (1 : ℝ)) ∈ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))ᶜ := by simp
    obtain ⟨z, hz, he⟩ := h.intermediate_value hn hp continuous_snd.continuousOn
      (show (0 : ℝ) ∈ Icc (-1) 1 from ⟨neg_one_lt_zero.le, zero_le_one⟩)
    exact hz ⟨trivial, he⟩
  · intro R
    obtain ⟨r, hr⟩ := exists_gt (max R 0)
    obtain ⟨hR, hp⟩ := max_lt_iff.mp hr
    refine ⟨(0, r), (0, -r), ?_, ?_, hp, neg_neg_of_pos hp⟩ <;>
      simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hp, max_eq_right hp.le, hR]

abbrev LineAndUnboundedSides := p008_l21

theorem p008_l25 {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : unitInterval × X → Y)
    (hc : Continuous f) (hi : ∀ t, Function.Injective (fun x => f (t, x))) :
    definition_1_2 (range fun x => f (0, x)) (range fun x => f (1, x)) := by
  have h (t : unitInterval) : Continuous fun x => f (t, x) :=
    hc.comp (continuous_const.prodMk continuous_id)
  exact ⟨((h 0).isClosedEmbedding (hi 0)).isEmbedding.toHomeomorph.symm.trans
    ((h 1).isClosedEmbedding (hi 1)).isEmbedding.toHomeomorph⟩

abbrev NoIdentificationsDuringDeformation := @p008_l25

end Kinsey.TopologyOfSurfaces.Chapter01

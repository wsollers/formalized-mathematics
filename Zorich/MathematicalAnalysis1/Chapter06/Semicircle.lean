import Zorich.MathematicalAnalysis1.Chapter06.Paths

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
variable {a b x : ℝ}

def arcDensity (x : ℝ) := 1/√(1-x^2)

-- 400:4-26 claim SemicircleSpeed | (6.55) Graph speed identity on the open diameter only.
theorem p400_l04 (h : |x| < 1) :
    HasDerivAt (fun t => √(1-t^2)) (-x/√(1-x^2)) x ∧
    √(1+(-x/√(1-x^2))^2) = arcDensity x := by
  have u : 0 < 1-x^2 := by nlinarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
  have v := sqrt_pos.mpr u
  constructor
  · convert! (((hasDerivAt_id' x).pow 2).const_sub 1).sqrt u.ne' using 1 <;> (try simp only [Pi.pow_apply,Pi.div_apply,Pi.neg_apply,Pi.mul_apply]) <;> ring
  · unfold arcDensity
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    field_simp
    nlinarith [sq_sqrt u.le]

-- 400:27-33 claim ImproperDiameter | The graph speed is unbounded approaching 1 from below; its totalized endpoint value is irrelevant.
theorem p400_l27 : ¬ Proper arcDensity (-1) 1 := by
  have D : Tendsto (fun x : ℝ => √(1-x^2)) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (show Continuous (fun x : ℝ => √(1-x^2)) by
      fun_prop).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)) (a := 1)),?_⟩
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (show (-1:ℝ) < 1 by norm_num))] with t (ht : t < 1) (u : -1 < t)
    exact sqrt_pos.mpr (by nlinarith)
  intro h
  obtain ⟨C,B⟩ := proposition_6_1_1 h
  obtain ⟨x,hx,k,w⟩ := ((tendsto_inv_nhdsGT_zero.comp D).eventually (eventually_gt_atTop C)
    |>.and ((show ∀ᶠ x in 𝓝[<] (1:ℝ), x < 1 from self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (show (-1:ℝ) < 1 by norm_num))))).exists
  have := B x ⟨le_of_lt w,le_of_lt k⟩
  exact (not_lt.mpr ((le_abs_self _).trans this)) (by simpa [arcDensity,one_div] using hx)

-- 400:34-43 claim InteriorArc | Proper on every interior truncation, with arcsine increment.
theorem p400_l34 (ha : -1 < a) (hb : b < 1) (h : a < b) :
    Proper arcDensity a b ∧ (∫ t in a..b, arcDensity t) = arcsin b-arcsin a := by
  have p (t : ℝ) (ht : t ∈ Icc a b) : |t| < 1 :=
    abs_lt.mpr ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have I := corollary_6_1_1 h (show ContinuousOn arcDensity (Icc a b) from
    continuousOn_const.div (by fun_prop) fun t ht => (sqrt_pos.mpr
      (show 0 < 1-t^2 by nlinarith [(abs_lt.mp (p t ht)).1,(abs_lt.mp (p t ht)).2])).ne')
  exact ⟨I,integral_eq_sub_of_hasDerivAt_of_le h.le continuous_arcsin.continuousOn
    (fun t ht => (Chapter05.p330_l30 (p t (Ioo_subset_Icc_self ht))).1) (bridge I).1⟩

-- 400:48-55 claim RadiusChord | A unit chord cuts off one third of the upper semicircle.
theorem p400_l48 : π = 3*∫ t in (-(1/2:ℝ))..(1/2), arcDensity t := by
  rw [(p400_l34 (by norm_num) (by norm_num) (by norm_num)).2,arcsin_neg,
    arcsin_eq_of_sin_eq sin_pi_div_six ⟨by linarith [pi_pos],by linarith [pi_pos]⟩]; ring

lemma disk_segment (ha : -1 ≤ a) (hb : b ≤ 1) (h : a ≤ b) :
    (∫ t in a..b, √(1-t^2)) =
      (b*√(1-b^2)+arcsin b)/2-(a*√(1-a^2)+arcsin a)/2 :=
  integral_eq_sub_of_hasDerivAt_of_le h (by fun_prop)
    (fun t ht => p388_l54 (abs_lt.mpr ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩)) ((show Continuous (fun t : ℝ => √(1-t^2)) by fun_prop).intervalIntegrable _ _)

-- 400:56-87 claim ArcArea | Removing the endpoint term converts the singular integral to an ordinary area integral.
theorem p400_l56 (ha : -1 < a) (hb : b < 1) (h : a < b) :
    (∫ t in a..b, arcDensity t) = 2*(∫ t in a..b, √(1-t^2))-(b*√(1-b^2)-a*√(1-a^2)) := by
  rw [(p400_l34 ha hb h).2,disk_segment ha.le hb.le h.le]; ring

-- 400:88-401:12 claim DiameterLimit | The truncated length tends to π, twice the ordinary half-disk integral.
theorem p400_l88 :
    Tendsto (fun δ : ℝ => ∫ t in (-1+δ)..(1-δ), arcDensity t) (𝓝[>] 0) (𝓝 π) ∧
    π = 2*∫ t in (-1:ℝ)..1, √(1-t^2) := by
  refine ⟨?_,by rw [example_6_3_1]; ring⟩
  have C : Continuous (fun δ : ℝ => arcsin (1-δ)-arcsin (-1+δ)) := by fun_prop
  have L : arcsin (1-0)-arcsin (-1+0) = π := by simp [arcsin_neg_one] <;> ring
  have D := C.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0)
  rw [← L]; apply Tendsto.congr' _ D
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with δ (h : 0 < δ) (k : δ < 1)
  exact (p400_l34 (by linarith) (by linarith) (by linarith)).2.symm

-- 401:13-28 claim ArcCosineArea | Endpoints are included in the nonsingular formula. The improper arc is the limit of interior arcs.
theorem p401_l13 (hx : x ∈ Icc (-1:ℝ) 1) :
    arccos x = x*√(1-x^2)+2*(∫ t in x..1, √(1-t^2)) ∧
    Tendsto (fun δ : ℝ => if x = 1 then 0 else ∫ t in (x+δ)..(1-δ), arcDensity t)
      (𝓝[>] 0) (𝓝 (arccos x)) := by
  constructor
  · rw [disk_segment hx.1 le_rfl hx.2]; simp [arccos]; ring
  rcases hx.2.eq_or_lt with rfl|h
  · simp
  · simp only [if_neg h.ne]
    have C : Continuous (fun δ : ℝ => arcsin (1-δ)-arcsin (x+δ)) := by fun_prop
    have D := C.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0)
    have L : arcsin (1-0)-arcsin (x+0) = arccos x := by simp [arccos]
    rw [← L]; apply Tendsto.congr' _ D
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show 0 < (1-x)/2 by linarith))] with δ (k : 0 < δ) (l : δ < (1-x)/2)
    exact (p400_l34 (by linarith [hx.1]) (by linarith) (by linarith)).2.symm
abbrev SemicircleSpeed := @p400_l04
abbrev ImproperDiameter := @p400_l27
abbrev InteriorArc := @p400_l34
abbrev RadiusChord := @p400_l48
abbrev ArcArea := @p400_l56
abbrev DiameterLimit := @p400_l88
abbrev ArcCosineArea := @p401_l13
end
end Zorich.MathematicalAnalysis1.Chapter06

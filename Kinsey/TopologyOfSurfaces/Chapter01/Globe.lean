import Kinsey.TopologyOfSurfaces.Chapter01.Plane
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace Kinsey.TopologyOfSurfaces.Chapter01
open Complex Set
open scoped ComplexConjugate

def shell : Set (ℂ × ℝ) := {p | normSq p.1 + p.2 ^ 2 = 1}
abbrev Globe := ↥shell

private def weight (z : ℂ) := 2 / (1 + normSq z)

private lemma weight_eq (z : ℂ) : weight z * (1 + normSq z) = 2 :=
  div_mul_cancel₀ _ (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg z)))

private lemma weight_continuous : Continuous weight :=
  continuous_const.div (continuous_const.add continuous_normSq)
    (fun z => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg z)))

/-- Two parametrizations with the same equatorial coordinate. -/
def cap (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) : Globe :=
  ⟨((weight z : ℂ) * z, s * (weight z - 1)), by
    change normSq ((weight z : ℂ) * z) + (s * (weight z - 1)) ^ 2 = 1
    rw [normSq_mul, normSq_ofReal, mul_pow, hs, one_mul]
    calc
      _ = weight z * (weight z * (1 + normSq z) - 2) + 1 := by ring
      _ = 1 := by rw [weight_eq]; ring⟩

lemma cap_continuous (s : ℝ) (hs : s ^ 2 = 1) : Continuous (cap s hs) :=
  (((continuous_ofReal.comp weight_continuous).mul continuous_id).prodMk
    (continuous_const.mul (weight_continuous.sub continuous_const))).subtype_mk _

def equator (z : Circle) : Globe := ⟨(z, 0), by simp [shell]⟩

lemma cap_rim (s : ℝ) (hs : s ^ 2 = 1) (z : Circle) : cap s hs (z : ℂ) = equator z := by
  have h : weight z = 1 := by norm_num [weight]
  apply Subtype.ext
  simp [cap, equator, h]

def opposite (p : Globe) : Globe :=
  ⟨-p.val, by
    change normSq (-p.val.1) + (-p.val.2) ^ 2 = 1
    rw [normSq_neg, neg_sq]
    exact p.property⟩

lemma opposite_ne (p : Globe) : opposite p ≠ p := by
  intro he
  have hx : -p.val.1 = p.val.1 := congrArg (fun t : Globe => t.val.1) he
  have hy : -p.val.2 = p.val.2 := congrArg (fun t : Globe => t.val.2) he
  have h : normSq p.val.1 + p.val.2 ^ 2 = 1 := p.property
  simp [neg_eq_self.mp hx, neg_eq_self.mp hy] at h

theorem p012_l23 (T : Circle → ℝ) (hT : Continuous T) :
    ∃ z : Circle, -z ≠ z ∧ T z = T (-z) := by
  have h : Continuous fun z => T (-z) := hT.comp continuous_neg
  suffices ∃ z : Circle, T z = T (-z) by
    obtain ⟨z, hz⟩ := this
    exact ⟨z, z.neg_ne_self, hz⟩
  rcases le_total (T 1) (T (-1)) with hl | hl
  · exact intermediate_value_univ₂ (a := 1) (b := -1) hT h hl (by simpa using hl)
  · exact intermediate_value_univ₂ (a := -1) (b := 1) hT h (by simpa using hl) hl

abbrev EqualOppositeTemperatures := p012_l23

private lemma no_injection (f : Globe → ℂ) (hf : Continuous f) (hi : Function.Injective f) :
    False := by
  let p := cap 1 (by norm_num)
  let d (z : ℂ) := f (p z) - f (opposite (p z))
  have hc : Continuous p := cap_continuous _ _
  have ho : Continuous opposite := (continuous_subtype_val.neg).subtype_mk _
  have hd : Continuous d := (hf.comp hc).sub (hf.comp (ho.comp hc))
  obtain ⟨L, hl⟩ := lift_log 0 d hd
    (fun z h => opposite_ne _ (hi (sub_eq_zero.mp h).symm))
  have hc' : Continuous (fun z : Circle => (L z).im) :=
    continuous_im.comp (L.continuous.comp (show Continuous (fun z : Circle => (z : ℂ)) from
      continuous_subtype_val))
  obtain ⟨z, -, he⟩ := p012_l23 _ hc'
  have hneg : d (↑(-z) : ℂ) = -d z := by
    unfold d p
    rw [cap_rim, cap_rim]
    have hm (w : Circle) : opposite (equator w) = equator (-w) := by
      apply Subtype.ext
      simp [opposite, equator]
    rw [hm, hm, neg_neg, neg_sub]
  have heq : exp (L z - L (↑(-z) : ℂ)) = -1 := by
    rw [exp_sub, hl, hl, hneg, div_neg, div_self]
    exact fun h => exp_ne_zero (L z) ((hl z).trans h)
  have him : (L z - L (↑(-z) : ℂ)).im = 0 := sub_eq_zero.mpr he
  have hr := congrArg Complex.re heq
  rw [exp_re, him, Real.cos_zero, mul_one, neg_re, one_re] at hr
  exact (Real.exp_pos (L z - L (↑(-z) : ℂ)).re).not_ge (hr.le.trans neg_one_lt_zero.le)

theorem figure_1_6 :
    ¬ IsPreconnected shellᶜ ∧
    IsPreconnected (Metric.closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ))ᶜ ∧
    ¬ definition_1_2 Globe Disc := by
  refine ⟨?_, p008_l20 _ 2 ?_, ?_⟩
  · intro h
    let r (p : ℂ × ℝ) := normSq p.1 + p.2 ^ 2
    have hc : Continuous r := (continuous_normSq.comp continuous_fst).add (continuous_snd.pow 2)
    have hx : ((0 : ℂ), (0 : ℝ)) ∈ shellᶜ := by norm_num [shell]
    have hy : ((0 : ℂ), (2 : ℝ)) ∈ shellᶜ := by norm_num [shell]
    obtain ⟨p, hp, he⟩ := h.intermediate_value hx hy hc.continuousOn
      (show 1 ∈ Icc (r (0, 0)) (r (0, 2)) by norm_num [r])
    exact hp he
  · norm_num [Metric.mem_closedBall, Complex.norm_two]
  · rintro ⟨e⟩
    exact no_injection (fun p => (e p).val) (continuous_subtype_val.comp e.continuous)
      (Subtype.val_injective.comp e.injective)

abbrev GlobeAndDisc := figure_1_6

def Tangent (v : Globe → ℂ × ℝ) : Prop :=
  ∀ p, (conj p.val.1 * (v p).1).re + p.val.2 * (v p).2 = 0

private def frame (v : Globe → ℂ × ℝ) (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) :=
  (v (cap s hs z)).1 - z * ((s * (v (cap s hs z)).2 : ℝ) : ℂ)

private lemma frame_cont {v : Globe → ℂ × ℝ} (hc : Continuous v)
    (s : ℝ) (hs : s ^ 2 = 1) : Continuous (frame v s hs) := by
  have h := hc.comp (cap_continuous s hs)
  exact h.fst.sub (continuous_id.mul
    (continuous_ofReal.comp (continuous_const.mul h.snd)))

private lemma frame_ne {v : Globe → ℂ × ℝ} (ht : Tangent v) (hn : ∀ p, v p ≠ 0)
    (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) : frame v s hs z ≠ 0 := by
  intro he
  let p := cap s hs z
  have hv : (v p).1 = z * ((s * (v p).2 : ℝ) : ℂ) := sub_eq_zero.mp he
  have h := ht p
  change (conj ((weight z : ℂ) * z) * (v p).1).re +
    s * (weight z - 1) * (v p).2 = 0 at h
  rw [hv, map_mul, conj_ofReal, ← mul_assoc, mul_assoc (weight z : ℂ),
    ← normSq_eq_conj_mul_self, ← ofReal_mul, ← ofReal_mul, ofReal_re] at h
  have hu : s * (v p).2 = 0 := by
    calc
      _ = (weight z * (1 + normSq z) - 1) * (s * (v p).2) := by rw [weight_eq]; ring
      _ = weight z * normSq z * (s * (v p).2) + s * (weight z - 1) * (v p).2 := by ring
      _ = 0 := h
  have hy := (mul_eq_zero.mp hu).resolve_left (by intro h'; simp [h'] at hs)
  exact hn p (Prod.ext (by rw [hv, hu]; simp) hy)

private lemma transition {v : Globe → ℂ × ℝ} (ht : Tangent v) (z : Circle) :
    -frame v 1 (by norm_num) z =
      (z : ℂ) ^ 2 * conj (frame v (-1) (by norm_num) z) := by
  let w := (v (equator z)).1
  let u := (v (equator z)).2
  have hr : (conj (z : ℂ) * w).re = 0 := by
    have h := ht (equator z)
    change (conj (z : ℂ) * w).re + (0 : ℝ) * u = 0 at h
    simpa using h
  have hv := Complex.add_conj (conj (z : ℂ) * w)
  rw [hr, mul_zero, ofReal_zero, map_mul, starRingEnd_self_apply] at hv
  have hz : (z : ℂ) * conj (z : ℂ) = 1 := by rw [mul_conj, Circle.normSq_coe, ofReal_one]
  have hw : w + (z : ℂ) ^ 2 * conj w = 0 := by
    calc
      _ = (z : ℂ) * (conj (z : ℂ) * w + z * conj w) := by
        rw [mul_add, ← mul_assoc, hz]; ring
      _ = 0 := by rw [hv, mul_zero]
  unfold frame
  rw [cap_rim, cap_rim]
  change -(w - z * ((1 * u : ℝ) : ℂ)) =
    (z : ℂ) ^ 2 * conj (w - z * ((-1 * u : ℝ) : ℂ))
  rw [one_mul, neg_one_mul, ofReal_neg, map_sub, map_mul, map_neg, conj_ofReal]
  calc
    _ = (z : ℂ) ^ 2 * conj w + z * (↑u : ℂ) := by
      rw [show (z : ℂ) ^ 2 * conj w = -w from eq_neg_of_add_eq_zero_left
        ((add_comm _ _).trans hw)]
      ring
    _ = _ := by
      rw [mul_sub, show (z : ℂ) ^ 2 * (conj (z : ℂ) * -(↑u : ℂ)) =
        (z : ℂ) * ((z : ℂ) * conj (z : ℂ)) * -(↑u : ℂ) by ring, hz]
      ring

theorem p012_l32 (v : Globe → ℂ × ℝ) (hc : Continuous v) (ht : Tangent v) :
    ∃ p, v p = 0 := by
  by_contra hn
  have nz (p : Globe) : v p ≠ 0 := fun h => hn ⟨p, h⟩
  let a := frame v 1 (by norm_num)
  let b := frame v (-1) (by norm_num)
  let f (z : ℂ) := -a z / conj (b z)
  have nb (z : ℂ) : conj (b z) ≠ 0 := by
    simpa only [map_ne_zero] using (frame_ne ht nz (-1) (by norm_num) z)
  have cf : Continuous f := (frame_cont hc 1 (by norm_num)).neg.div
    (Complex.continuous_conj.comp (frame_cont hc (-1) (by norm_num))) nb
  have nf (z : ℂ) : f z ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (frame_ne ht nz 1 (by norm_num) z)) (nb z)
  obtain ⟨L, hl⟩ := lift_log 0 f cf nf
  refine no_power_log 2 (by decide) (fun z => L z)
    (L.continuous.comp (show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtype_val)) ?_
  intro z
  rw [hl]
  exact (div_eq_iff (nb z)).mpr (transition ht z)

abbrev HairyBall := p012_l32

theorem p012_l33 {Time : Type*} (wind : Time → Globe → ℂ × ℝ)
    (hc : ∀ t, Continuous (wind t)) (ht : ∀ t, Tangent (wind t)) :
    ∀ t, ∃ p, wind t p = 0 :=
  fun t => p012_l32 _ (hc t) (ht t)

abbrev CalmPointAtEachTime := @p012_l33

end Kinsey.TopologyOfSurfaces.Chapter01

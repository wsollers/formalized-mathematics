import Bruckner.ElementaryRealAnalysis.Chapter12.LoomanRectangles
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Tactic.Ring

/-! Boundary integrals and axial estimates for the localization argument. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12.Looman

open Complex MeasureTheory Set
open scoped Interval

abbrev xy (x y : ℝ) : ℂ := ⟨x,y⟩

theorem continuous_xy : Continuous (fun p : ℝ × ℝ => xy p.1 p.2) :=
  Complex.equivRealProdCLM.symm.continuous

variable {F : ℂ → ℂ} {a b c d ε : ℝ}

def H (F : ℂ → ℂ) (y a b : ℝ) := ∫ x in a..b, F (xy x y)

def V (F : ℂ → ℂ) (x c d : ℝ) := ∫ y in c..d, F (xy x y)

def circuit (F : ℂ → ℂ) (a b c d : ℝ) :=
  H F c a b - H F d a b + I * (V F b c d - V F a c d)

def excess (F : ℂ → ℂ) (ε : ℝ) : Charge :=
  fun a b c d => ‖circuit F a b c d‖ - 24 * ε * (b-a) * (d-c)

theorem row (hf : Continuous F) (y : ℝ) : Continuous (fun x => F (xy x y)) :=
  hf.comp (continuous_xy.comp (continuous_id.prodMk continuous_const))

theorem col (hf : Continuous F) (x : ℝ) : Continuous (fun y => F (xy x y)) :=
  hf.comp (continuous_xy.comp (continuous_const.prodMk continuous_id))

private theorem lineContinuous {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → ℂ} (hf : Continuous f.uncurry)
    {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun p => ∫ t in u p..v p, f p t) := by
  have h (w : X → ℝ) (hw : Continuous w) : Continuous (fun p => ∫ t in (0:ℝ)..w p, f p t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hw
  refine ((h v hv).sub (h u hu)).congr ?_
  intro p
  exact intervalIntegral.integral_interval_sub_left
    ((hf.uncurry_left p).intervalIntegrable 0 (v p))
    ((hf.uncurry_left p).intervalIntegrable 0 (u p))

private theorem contH {X : Type*} [TopologicalSpace X] (hf : Continuous F)
    {y u v : X → ℝ} (hy : Continuous y) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun p => H F (y p) (u p) (v p)) :=
  lineContinuous (f := fun p x => F (xy x (y p)))
    (hf.comp (continuous_xy.comp (continuous_snd.prodMk (hy.comp continuous_fst)))) hu hv

private theorem contV {X : Type*} [TopologicalSpace X] (hf : Continuous F)
    {x u v : X → ℝ} (hx : Continuous x) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun p => V F (x p) (u p) (v p)) :=
  lineContinuous (f := fun p y => F (xy (x p) y))
    (hf.comp (continuous_xy.comp ((hx.comp continuous_fst).prodMk continuous_snd))) hu hv

theorem excess_splits (hf : Continuous F) (ε : ℝ) : Splits (excess F ε) := by
  constructor
  · intro a b c d t
    have hx (y : ℝ) : H F y a b = H F y a t + H F y t b :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((row hf y).intervalIntegrable a t) ((row hf y).intervalIntegrable t b)).symm
    have e : circuit F a b c d = circuit F a t c d + circuit F t b c d := by
      unfold circuit
      rw [hx c, hx d]
      ring
    unfold excess
    rw [e]
    linarith only [norm_add_le (circuit F a t c d) (circuit F t b c d)]
  · intro a b c d t
    have hy (x : ℝ) : V F x c d = V F x c t + V F x t d :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((col hf x).intervalIntegrable c t) ((col hf x).intervalIntegrable t d)).symm
    have e : circuit F a b c d = circuit F a b c t + circuit F a b t d := by
      unfold circuit
      rw [hy b, hy a]
      ring
    unfold excess
    rw [e]
    linarith only [norm_add_le (circuit F a b c t) (circuit F a b t d)]
  · intro a c d
    simp [excess, circuit, H]
  · intro a b c
    simp [excess, circuit, V]
  · have ha : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ => p.1.1) := by fun_prop
    have hb : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ => p.1.2) := by fun_prop
    have hc : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ => p.2.1) := by fun_prop
    have hd : Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ => p.2.2) := by fun_prop
    unfold excess circuit
    exact (((contH hf hc ha hb).sub (contH hf hd ha hb)).add
      ((continuous_const (y := I)).mul ((contV hf hb hc hd).sub (contV hf ha hc hd)))).norm.sub
        (((continuous_const (y := 24 * ε)).mul (hb.sub ha)).mul (hd.sub hc))

theorem wedge_eq (F : ℂ → ℂ) (z w : ℂ) :
    wedgeIntegral z w F + wedgeIntegral w z F = circuit F z.re w.re z.im w.im := by
  rw [wedgeIntegral_add_wedgeIntegral_eq]
  simp only [circuit, H, V, xy, Complex.mk_eq_add_mul_I, smul_eq_mul, mul_sub]
  ring

def remainder (F : ℂ → ℂ) (m : ℂ) (z : ℂ) := F z - m * z

theorem contR (hf : Continuous F) (m : ℂ) : Continuous (remainder F m) :=
  hf.sub (continuous_const.mul continuous_id)

theorem circuit_remainder (hf : Continuous F) (m : ℂ) (a b c d : ℝ) :
    circuit (remainder F m) a b c d = circuit F a b c d := by
  let L : ℂ → ℂ := fun z => m * z
  have hl : Differentiable ℂ L := by unfold L; fun_prop
  have hz : circuit L a b c d = 0 := by
    have hc : IsConservativeOn L univ := hl.differentiableOn.isConservativeOn
    have h := hc (xy a c) (xy b d) (subset_univ _)
    exact (wedge_eq L (xy a c) (xy b d)).symm.trans (eq_neg_iff_add_eq_zero.mp h)
  have h₁ (y : ℝ) : H (remainder F m) y a b = H F y a b - H L y a b :=
    intervalIntegral.integral_sub ((row hf y).intervalIntegrable a b)
      ((row hl.continuous y).intervalIntegrable a b)
  have h₂ (x : ℝ) : V (remainder F m) x c d = V F x c d - V L x c d :=
    intervalIntegral.integral_sub ((col hf x).intervalIntegrable c d)
      ((col hl.continuous x).intervalIntegrable c d)
  calc
    _ = circuit F a b c d - circuit L a b c d := by
      unfold circuit
      rw [h₁ c, h₁ d, h₂ b, h₂ a]
      ring
    _ = _ := by rw [hz, sub_zero]

private theorem lineBound {f g : ℝ → ℂ} {C : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hab : a ≤ b) (he : ∀ t ∈ Icc a b, dist (f t) (g t) ≤ C) :
    ‖(∫ t in a..b, f t) - ∫ t in a..b, g t‖ ≤ C * (b-a) := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)]
  have h : ∀ t ∈ Ι a b, ‖f t - g t‖ ≤ C := by
    intro t ht
    rw [← dist_eq_norm]
    apply he
    rw [uIoc_of_le hab] at ht
    exact Ioc_subset_Icc_self ht
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
    intervalIntegral.norm_integral_le_of_norm_le_const h

/-- An anchor with small axial slopes on each of the four edges controls the
oscillation of the residual there. No estimate inside the rectangle is needed. -/
def Anchor (f : ℝ → ℂ) (a b ε : ℝ) : Prop :=
  ∃ p ∈ Icc a b, ∀ t ∈ Icc a b, dist (f t) (f p) ≤ ε * dist t p

private theorem oscillation {f : ℝ → ℂ} {D : ℝ} (he : 0 ≤ ε) (h : Anchor f a b ε)
    (hd : b-a ≤ D) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dist (f s) (f t) ≤ 2 * ε * D := by
  obtain ⟨p, hp, h'⟩ := h
  have hl (u : ℝ) (hu : u ∈ Icc a b) :=
    (h' u hu).trans (mul_le_mul_of_nonneg_left ((Real.dist_le_of_mem_Icc hu hp).trans hd) he)
  have hh := dist_triangle (f s) (f p) (f t)
  rw [dist_comm (f p)] at hh
  linarith only [hh, hl s hs, hl t ht]

theorem circuit_bound (hf : Continuous F) (he : 0 ≤ ε) (hab : a ≤ b) (hcd : c ≤ d)
    (h₁ : Anchor (fun y => F (xy a y)) c d ε) (h₂ : Anchor (fun y => F (xy b y)) c d ε)
    (h₃ : Anchor (fun x => F (xy x c)) a b ε) (h₄ : Anchor (fun x => F (xy x d)) a b ε) :
    ‖circuit F a b c d‖ ≤ 12 * ε * max (b-a) (d-c) ^ 2 := by
  let D := max (b-a) (d-c)
  have hX : b-a ≤ D := le_max_left _ _
  have hY : d-c ≤ D := le_max_right _ _
  have hD : 0 ≤ D := (sub_nonneg.mpr hab).trans hX
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hc := left_mem_Icc.mpr hcd
  have hd := right_mem_Icc.mpr hcd
  have hrow : ‖H F c a b - H F d a b‖ ≤ 6 * ε * D * (b-a) := by
    apply lineBound (row hf c) (row hf d) hab
    intro x hx
    refine (dist_triangle4 _ (F (xy a c)) (F (xy a d)) _).trans ?_
    linarith only [oscillation he h₃ hX hx ha, oscillation he h₁ hY hc hd,
      oscillation he h₄ hX ha hx]
  have hcol : ‖V F b c d - V F a c d‖ ≤ 6 * ε * D * (d-c) := by
    apply lineBound (col hf b) (col hf a) hcd
    intro y hy
    refine (dist_triangle4 _ (F (xy b c)) (F (xy a c)) _).trans ?_
    linarith only [oscillation he h₂ hY hy hc, oscillation he h₃ hX hb ha,
      oscillation he h₁ hY hc hy]
  unfold circuit
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul]
  refine (add_le_add hrow hcol).trans ?_
  have hC : 0 ≤ 6 * ε * D := by positivity
  change _ ≤ 12 * ε * D ^ 2
  linarith only [mul_le_mul_of_nonneg_left hX hC, mul_le_mul_of_nonneg_left hY hC]

theorem thin_of_excess (he : 0 ≤ ε) (hab : a < b) (hcd : c < d)
    (hp : 0 < excess F ε a b c d)
    (hb : ‖circuit F a b c d‖ ≤ 12 * ε * max (b-a) (d-c) ^ 2) :
    excess F ε a b c d ≤ 12 * ε * max (b-a) (d-c) ^ 2 ∧
      (2 * (d-c) ≤ b-a ∨ 2 * (b-a) ≤ d-c) := by
  unfold excess at *
  have hx := sub_pos.mpr hab
  have hy := sub_pos.mpr hcd
  refine ⟨(sub_le_self _ (by positivity)).trans hb, ?_⟩
  rcases le_total (d-c) (b-a) with h | h
  · left
    rw [max_eq_left h] at hb
    by_contra! hn
    linarith only [hp, hb, mul_le_mul_of_nonneg_left hn.le
      (show 0 ≤ 12 * ε * (b-a) by positivity)]
  · right
    rw [max_eq_right h] at hb
    by_contra! hn
    linarith only [hp, hb, mul_le_mul_of_nonneg_left hn.le
      (show 0 ≤ 12 * ε * (d-c) by positivity)]

end Bruckner.ElementaryRealAnalysis.Chapter12.Looman

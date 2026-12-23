import Kinsey.TopologyOfSurfaces.Chapter01.Globe
import Kinsey.TopologyOfSurfaces.Chapter03.Products
import Kinsey.TopologyOfSurfaces.Chapter05.Cells
import Kinsey.TopologyOfSurfaces.Chapter11.Sectors
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.IntervalCases

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter01 Chapter03 Complex
open scoped ComplexConjugate Real
noncomputable section

def north : Globe := ⟨(0,1),by simp [shell]⟩
def south : Globe := ⟨(0,-1),by simp [shell]⟩

lemma poles (x : Globe) : x.val.1 = 0 ↔ x = north ∨ x = south := by
  constructor
  · intro h
    have e : normSq x.val.1 + x.val.2^2 = 1 := x.property
    have he : x.val.2^2 = (1:ℝ)^2 := by simpa [h] using e
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).imp
      (fun ht => Subtype.ext (Prod.ext h ht)) (fun ht => Subtype.ext (Prod.ext h ht))
  · rintro (rfl|rfl) <;> rfl

def meridian (x : Globe) : ℂ × ℝ := (-(x.val.2 : ℂ)*x.val.1,normSq x.val.1)

theorem figure_11_19_zeros :
    Continuous meridian ∧ Tangent meridian ∧ ∀ x, meridian x = 0 ↔ x = north ∨ x = south := by
  refine ⟨by unfold meridian; fun_prop,fun x => ?_,fun x => ?_⟩
  · simp only [meridian,← mul_assoc,mul_comm (conj x.val.1) (-(x.val.2 : ℂ)),
      mul_assoc (-(x.val.2 : ℂ)),← normSq_eq_conj_mul_self]
    simp
  · rw [← poles]
    constructor
    · intro h; exact normSq_eq_zero.mp (congrArg Prod.snd h)
    · intro h; simp [meridian,h,Prod.ext_iff]
abbrev NorthwardFieldZeros := figure_11_19_zeros

theorem figure_11_19_turns (h : ℝ) (hh : h ≠ 0) (r : ℝ) (hr : 0 < r) :
    Turns (fun t => -(h : ℂ)*((r : ℂ)*loop t)) 1 := by
  simp_rw [← mul_assoc]
  exact exercise_11_13_1 _ (mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hh))
    (ofReal_ne_zero.mpr hr.ne'))
abbrev BothPolarProjectionTurns := figure_11_19_turns

def spin (x : Globe) : ℂ × ℝ := (I*x.val.1,0)

lemma spin_tangent : Tangent spin := by
  intro x; simp [spin,mul_re,mul_im]; ring

def puncture (x : Globe) : ℂ × ℝ :=
  ((1 - (x.val.2 : ℂ)) - (x.val.1.re : ℂ)*x.val.1,(1-x.val.2)*x.val.1.re)

theorem exercise_11_24_1 : Continuous puncture ∧ Tangent puncture ∧
    ∀ x, puncture x = 0 ↔ x = north := by
  refine ⟨by unfold puncture; fun_prop,fun x => ?_,fun x => ?_⟩
  · have h : normSq x.val.1 + x.val.2^2 = 1 := x.property
    rw [normSq_apply] at h
    simp [puncture,mul_re,mul_im]
    linear_combination -x.val.1.re * h
  · constructor
    · intro h
      have h₁ : 1 - (x.val.2 : ℂ) - (x.val.1.re : ℂ)*x.val.1 = 0 := congrArg Prod.fst h
      have h₂ : (1-x.val.2)*x.val.1.re = 0 := congrArg Prod.snd h
      have ht : x.val.2 = 1 := by
        rcases mul_eq_zero.mp h₂ with ht|hr
        · exact (sub_eq_zero.mp ht).symm
        · rw [hr,ofReal_zero,zero_mul,sub_zero] at h₁
          simpa using congrArg Complex.re (sub_eq_zero.mp h₁).symm
      have e : normSq x.val.1 + x.val.2^2 = 1 := x.property
      have hz : x.val.1 = 0 := by simpa [ht] using e
      exact Subtype.ext (Prod.ext hz ht)
    · rintro rfl; simp [puncture,north,Prod.ext_iff]
abbrev SinglePolarZero := exercise_11_24_1

theorem exercise_11_24_2 : Continuous spin ∧ Tangent spin ∧
    (∀ x, spin x = 0 ↔ x = north ∨ x = south) ∧
    ∀ z : ℂ, ∀ t : ℝ, ‖exp (t*I)*z‖ = ‖z‖ ∧
      exp (((t+2*π : ℝ) : ℂ)*I)*z = exp (t*I)*z ∧
      HasDerivAt (fun s : ℝ => exp (s*I)*z) (I*(exp (t*I)*z)) t := by
  refine ⟨by unfold spin; fun_prop,spin_tangent,
    fun x => by simp [spin,Prod.ext_iff,← poles,I_ne_zero],fun z t => ?_⟩
  refine ⟨by simp [norm_mul],?_,?_⟩
  · push_cast; rw [add_mul,exp_add,exp_two_pi_mul_I,mul_one]
  · exact ((((hasDerivAt_id' t).ofReal_comp.mul_const I).cexp).mul_const z).congr_deriv
      (by simp <;> ring)
abbrev TwoPolarCenters := exercise_11_24_2

def stalled (x : Globe) : ℂ × ℝ := ((x.val.1-1)*conj (x.val.1-1)*(I*x.val.1),0)

theorem exercise_11_24_3 : Continuous stalled ∧ Tangent stalled ∧
    ∀ x, stalled x = 0 ↔ x = north ∨ x = south ∨ x = equator 1 := by
  refine ⟨by unfold stalled; fun_prop,fun x => ?_,fun x => ?_⟩
  · simp [stalled,mul_re,mul_im]; ring
  · have he : x.val.1 = 1 ↔ x = equator 1 := by
      constructor
      · intro h
        have e : normSq x.val.1 + x.val.2^2 = 1 := x.property
        exact Subtype.ext (Prod.ext h (by simpa [h] using e : x.val.2 = 0))
      · rintro rfl; rfl
    have conjugateOne : conj x.val.1 = 1 ↔ x.val.1 = 1 := by
      constructor
      · intro h
        simpa using congrArg (starRingEnd ℂ) h
      · intro h
        simp [h]
    simp [stalled,Prod.ext_iff,I_ne_zero,sub_eq_zero,conjugateOne,he,poles,
      or_assoc,or_comm,or_left_comm]
abbrev ThreeStagnationPoints := exercise_11_24_3

def torusField (f : Torus → ℂ) (p : Torus) : ℂ × ℂ :=
  (I*(p.1 : ℂ)*(f p).re,I*(p.2 : ℂ)*(f p).im)

lemma frame_field (f : Torus → ℂ) (hf : Continuous f) :
    Continuous (torusField f) ∧ ∀ p,
    (conj (p.1 : ℂ)*(torusField f p).1).re = 0 ∧
    (conj (p.2 : ℂ)*(torusField f p).2).re = 0 ∧
    (torusField f p = 0 ↔ f p = 0) := by
  refine ⟨by unfold torusField; fun_prop,fun p => ?_⟩
  refine ⟨by simp [torusField,mul_re,mul_im]; ring,by simp [torusField,mul_re,mul_im]; ring,?_⟩
  simp only [torusField,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,mul_eq_zero,
    I_ne_zero,Circle.coe_ne_zero,false_or,ofReal_eq_zero]
  exact ⟨fun h => Complex.ext h.1 h.2,fun h => by simp [h]⟩

theorem figure_11_20 : ∃ f : Torus → ℂ, Continuous f ∧ ∀ p, torusField f p ≠ 0 := by
  refine ⟨fun _ => 1,continuous_const,fun p h => ?_⟩
  exact one_ne_zero (((frame_field (fun _ => 1) continuous_const).2 p).2.2.mp h)
abbrev NonvanishingTorusRotation := figure_11_20

def torusPair (p : Torus) : ℂ :=
  -((p.2 : ℂ).im : ℂ) + (((p.1 : ℂ).im + 2*max 0 (-(p.2 : ℂ).re) : ℝ) : ℂ)*I

lemma real_axis (u : Circle) (h : (u : ℂ).im = 0) : u = 1 ∨ u = -1 := by
  have hs : (u : ℂ).re^2 = (1:ℝ)^2 := by
    have e : normSq (u : ℂ) = 1 := by simp
    rw [normSq_apply,h] at e; nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he
  · left; apply Subtype.ext; apply Complex.ext <;> simp [h,he]
  · right; apply Subtype.ext; apply Complex.ext <;> simp [h,he]

theorem exercise_11_23_1_zeros : Continuous torusPair ∧ ∀ p, torusField torusPair p = 0 ↔
    p = (1,1) ∨ p = (-1,1) := by
  have hc : Continuous torusPair := by unfold torusPair; fun_prop
  refine ⟨hc,?_⟩
  rintro ⟨u,w⟩
  rw [((frame_field torusPair hc).2 _).2.2]
  constructor
  · intro h
    have hw : (w : ℂ).im = 0 := by simpa [torusPair] using congrArg Complex.re h
    have hu := congrArg Complex.im h
    rcases real_axis w hw with rfl|rfl
    · simp [torusPair] at hu
      rcases real_axis u hu with rfl|rfl <;> simp
    · norm_num [torusPair] at hu
      have hle := (abs_le.mp (abs_im_le_norm (u : ℂ))).1
      rw [u.norm_coe] at hle
      linarith
  · rintro (h|h) <;> rw [h] <;> norm_num [torusPair]
abbrev TorusPairCriticalSet := exercise_11_23_1_zeros

theorem exercise_11_23_1_local (x y : ℝ) (hy : 0 ≤ Real.cos y) :
    torusPair (Circle.exp x,Circle.exp y) =
      -(Real.sin y : ℂ) + (Real.sin x : ℂ)*I ∧
    ∀ a b : ℝ → ℝ, ∀ t, a t = x → b t = y →
      HasDerivAt a (-Real.sin y) t → HasDerivAt b (Real.sin x) t →
      HasDerivAt (fun s => Real.cos (a s) + Real.cos (b s)) 0 t := by
  refine ⟨?_,fun a b t ha hb da db => ?_⟩
  · simp [torusPair,Circle.coe_exp,Complex.exp_re,Complex.exp_im,max_eq_left (neg_nonpos.mpr hy)]
  · exact (da.cos.add db.cos).congr_deriv (by rw [ha,hb]; ring)
abbrev TorusFirstIntegral := exercise_11_23_1_local

def torusTriple (p : Torus) := torusPair p * conj (torusPair p.swap)

theorem exercise_11_23_2_zeros :
    ∃ f : Torus → ℂ, Continuous f ∧ ∀ p, torusField f p = 0 ↔
      p = (1,1) ∨ p = (-1,1) ∨ p = (1,-1) := by
  let f := torusTriple
  have hc := exercise_11_23_1_zeros.1
  have hf : Continuous f := hc.mul (continuous_conj.comp (hc.comp continuous_swap))
  have he (p : Torus) := (((frame_field torusPair hc).2 p).2.2.symm.trans
    (exercise_11_23_1_zeros.2 p))
  refine ⟨f,hf,fun p => ?_⟩
  rw [((frame_field f hf).2 p).2.2]
  simp [f,torusTriple,mul_eq_zero,he,Prod.ext_iff] <;> tauto
abbrev TorusTripleCriticalSet := exercise_11_23_2_zeros

theorem exercise_11_23_2_local (x y : ℝ) (hx : 0 ≤ Real.cos x) (hy : 0 ≤ Real.cos y) :
    torusTriple (Circle.exp x,Circle.exp y) =
      I * (-(Real.sin y : ℂ) + (Real.sin x : ℂ)*I)^2 := by
  unfold torusTriple
  change torusPair (Circle.exp x,Circle.exp y) * conj (torusPair (Circle.exp y,Circle.exp x)) = _
  rw [(exercise_11_23_1_local x y hy).1,(exercise_11_23_1_local y x hx).1]
  simp only [map_add,map_neg,map_mul,conj_ofReal,conj_I]
  linear_combination -(-(Real.sin y : ℂ) + (Real.sin x : ℂ)*I) * (Real.sin x : ℂ) * I_sq
abbrev TorusLocalDoubleZero := exercise_11_23_2_local

theorem p244_l02 {m : ℕ} (j : Fin m → ℤ) (h : ∑ i, (j i + j i) = 2) :
    ∑ i, j i = 1 := by rw [Finset.sum_add_distrib] at h; omega
abbrev PairedSheetIndexSum := @p244_l02

theorem p245_l04 {m k : ℕ} (j : Fin m → ℤ) (a : Fin k → ℤ)
    (h : (∑ i, j i) + ∑ i, a i = 2) (ha : ∑ i, a i = 2) : ∑ i, j i = 0 := by omega
abbrev SubtractTwoCaps := @p245_l04

theorem exercise_11_21_count (n : ℕ) (s : ℕ → ℤ) (h : s 0 = 2)
    (step : ∀ j < n, s (j+1) + 2 = s j) : s n = 2 - 2*n := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have h₁ := ih (fun j hj => step j (by omega))
    have h₂ := step n (by omega)
    omega
abbrev HandleRemovalCount := exercise_11_21_count

theorem exercise_11_22_count (n : ℕ) (s : ℕ → ℤ) (h₁ : s 1 = 1) (h₂ : s 2 = 0)
    (step : ∀ j, 0 < j → s (j+2) + 2 = s j) (hn : 0 < n) : s n = 2 - n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · interval_cases n <;> simp_all
    have he := ih (n-2) (by omega) (by omega)
    have hs := step (n-2) (by omega)
    rw [show n-2+2 = n by omega] at hs
    omega
abbrev CrosscapPairRemovalCount := exercise_11_22_count

theorem p246_l14 (v e f : ℕ) :
    (∑ _ : Fin v, (1:ℤ)) + (∑ _ : Fin e, (-1:ℤ)) + (∑ _ : Fin f, (1:ℤ)) =
      Chapter05.euler v e f := by simp [Chapter05.euler,sub_eq_add_neg]
abbrev TriangularFieldIndexCount := p246_l14

theorem corollary_11_18 (v : Globe → ℂ × ℝ) (hc : Continuous v) (ht : Tangent v) :
    ∃ p, v p = 0 := Chapter01.p012_l32 v hc ht
abbrev SphereFieldHasZero := corollary_11_18

theorem corollary_11_19 {Time : Type*} (v : Time → Globe → ℂ × ℝ)
    (hc : ∀ t, Continuous (v t)) (ht : ∀ t, Tangent (v t)) : ∀ t, ∃ p, v t p = 0 :=
  Chapter01.p012_l33 v hc ht
abbrev WindZerosAtEachTime := @corollary_11_19

end
end Kinsey.TopologyOfSurfaces.Chapter11

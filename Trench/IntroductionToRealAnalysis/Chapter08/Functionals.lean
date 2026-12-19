import Trench.IntroductionToRealAnalysis.Chapter08.Contractions

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Set Metric
open scoped ENNReal NNReal
variable {S : Type*}

lemma evalBound (f g : Seq S ∞) (x : S) : dist (f x) (g x) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm]
  exact lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (f-g) x

theorem p559_l49 (f g : Seq S ∞) :
    dist f g = ⨆ x, |f x - g x| := by
  rw [dist_eq_norm,lp.norm_eq_ciSup]
  simp [Real.norm_eq_abs]
abbrev BoundedFunctionDistance := @p559_l49

theorem exercise_8_3_6 {k : ℕ} (s : Fin k → S) {g : (Fin k → ℝ) → ℝ} (h : Continuous g) :
    Continuous (fun f : Seq S ∞ => g (fun i => f (s i))) := by
  apply h.comp
  apply continuous_pi
  intro i
  apply LipschitzWith.continuous (K := 1)
  exact lipschitzWith_iff_dist_le_mul.mpr fun u v => by simpa using evalBound u v (s i)
abbrev FiniteSampleObservable := @exercise_8_3_6

variable [Nonempty S]
lemma valueBounds (f : Seq S ∞) : BddBelow (range f) ∧ BddAbove (range f) := by
  have k (x : S) : -‖f‖ ≤ f x ∧ f x ≤ ‖f‖ := abs_le.mp (by
    rw [← Real.norm_eq_abs]; exact lp.norm_apply_le_norm (by simp) f x)
  exact ⟨⟨-‖f‖,by rintro _ ⟨x,rfl⟩; exact (k x).1⟩,
    ⟨‖f‖,by rintro _ ⟨x,rfl⟩; exact (k x).2⟩⟩

theorem exercise_8_3_7 :
    UniformContinuous (fun f : Seq S ∞ => sInf (range f)) ∧
    UniformContinuous (fun f : Seq S ∞ => sSup (range f)) := by
  have k (f g : Seq S ∞) : sInf (range f) - sInf (range g) ≤ dist f g ∧
      sSup (range f) - sSup (range g) ≤ dist f g := by
    have p (x : S) : f x - g x ≤ dist f g := by
      have j := evalBound f g x
      rw [Real.dist_eq] at j
      exact (le_abs_self _).trans j
    constructor
    · rw [sub_le_comm]
      apply le_csInf (range_nonempty _)
      rintro _ ⟨x,rfl⟩
      linarith [p x,csInf_le (valueBounds f).1 (mem_range_self x)]
    rw [sub_le_iff_le_add]
    apply csSup_le (range_nonempty _)
    rintro _ ⟨x,rfl⟩
    linarith [p x,le_csSup (valueBounds g).2 (mem_range_self x)]
  constructor <;> apply LipschitzWith.uniformContinuous (K := 1) <;>
    apply lipschitzWith_iff_dist_le_mul.mpr <;> intro f g <;>
    simp only [Real.dist_eq,NNReal.coe_one,one_mul,abs_le] <;>
    constructor <;> linarith [(k f g).1,(k f g).2,(k g f).1,(k g f).2,dist_comm g f]
abbrev UniformRangeExtrema := @exercise_8_3_7

open Lebl.BasicAnalysis1.Chapter05
variable {a b : ℝ}
def represents (f : Seq (Icc a b) ∞) (g : ℝ → ℝ) :=
  RI g a b ∧ ∀ x : Icc a b, g x = f x
def p559_l58 (a b : ℝ) := {f : Seq (Icc a b) ∞ | ∃ g, represents f g}
abbrev IntegrableProfiles := p559_l58

theorem p559_l59 {g : ℝ → ℝ} (h : RI g a b) :
    ∃ f : IntegrableProfiles a b, represents f.val g ∧
      ∀ w, represents f.val w → area w a b = area g a b := by
  obtain ⟨M,_,m⟩ := absoluteBound h.2.1
  let f : Seq (Icc a b) ∞ := ⟨fun x => g x,memℓp_infty ⟨M,by
    rintro _ ⟨x,rfl⟩; simpa using m _ x.property⟩⟩
  have r : represents f g := ⟨h,fun _ => rfl⟩
  exact ⟨⟨f,g,r⟩,r,fun w k => (p188_l43 h (g := w) fun x hx => (k.2 ⟨x,hx⟩).symm).2⟩
abbrev IntegrableRestrictionsDetermineArea := @p559_l59

def integralValue (f : IntegrableProfiles a b) := area (Classical.choose f.property) a b
theorem exercise_8_3_8 (h : a ≤ b) :
    UniformContinuous (integralValue (a := a) (b := b)) := by
  apply LipschitzWith.uniformContinuous (K := ⟨b-a,sub_nonneg.mpr h⟩)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro f g
  obtain ⟨p,i⟩ := Classical.choose_spec f.property
  obtain ⟨q,j⟩ := Classical.choose_spec g.property
  rw [Real.dist_eq]
  unfold integralValue
  rw [← (p.sub q).2,mul_comm]
  apply p185_l74 (p.sub q).1
  intro x hx
  have e := evalBound f.val g.val ⟨x,hx⟩
  rw [Real.dist_eq,← i,← j] at e
  exact e
abbrev UniformRiemannArea := @exercise_8_3_8
end Trench.IntroductionToRealAnalysis.Chapter08

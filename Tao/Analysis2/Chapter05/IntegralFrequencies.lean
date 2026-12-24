import Tao.Analysis2.Chapter05.PeriodicFunctions

/-! Example 5.1.4 (PDF 108). For the converse use the angle determined
by a point of the unit circle, with a phase shift for sine. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Chapter04 Complex

def angle (ν x : ℝ) := 2*firstSineZero*ν*x
def sineWave (ν x : ℝ) : ℂ := Real.sin (angle ν x)
def cosineWave (ν x : ℝ) : ℂ := Real.cos (angle ν x)
def harmonic (ν x : ℝ) := imaginaryExp (angle ν x)

theorem example_5_1_4 (n : ℤ) :
    Periodic 1 (sineWave n) ∧ Periodic 1 (cosineWave n) ∧ Periodic 1 (harmonic n) := by
  have h {f : ℝ → ℂ} (hf : Periodic (2*firstSineZero) f) :
      Periodic 1 (fun x => f (angle n x)) := by
    refine ⟨zero_lt_one,fun x => ?_⟩
    change f (angle n (x+1)) = f (angle n x)
    rw [show angle n (x+1) = angle n x + n*(2*firstSineZero) by unfold angle; ring]
    exact remark_5_1_3 hf n _
  exact ⟨h example_5_1_2.1,h example_5_1_2.2.1,h example_5_1_2.2.2⟩

abbrev IntegralFrequencyWaves := example_5_1_4

theorem frequencyOfCosine {ν : ℝ} (h : Periodic 1 (cosineWave ν)) :
    ∃ n : ℤ, ν = n := by
  have hc : Real.cos (angle ν (0+1)) = Real.cos (angle ν 0) := ofReal_injective (h.2 0)
  rw [angle,zero_add,mul_one,angle,mul_zero] at hc
  have he := (theorem_4_7_2_a (2*firstSineZero*ν)).1
  rw [hc,theorem_4_7_2_e.2] at he
  have hs : Real.sin (2*firstSineZero*ν) = Real.sin 0 := by
    rw [theorem_4_7_2_e.1]
    nlinarith
  obtain ⟨n,hn⟩ := unitAngleDeterminacy hc hs
  rw [zero_add] at hn
  exact ⟨n,mul_left_cancel₀ (mul_pos two_pos p104_l06.1).ne' hn⟩

theorem frequencyOfSine {ν : ℝ} (h : Periodic 1 (sineWave ν)) :
    ∃ n : ℤ, ν = n := by
  by_cases hz : ν = 0
  · exact ⟨0,by simp [hz]⟩
  apply frequencyOfCosine
  refine ⟨zero_lt_one,fun x => ?_⟩
  have he (x : ℝ) : cosineWave ν x = sineWave ν (x + 1/(4*ν)) := by
    unfold cosineWave sineWave
    rw [← exercise_4_7_3_hint.2.2,show angle ν (x+1/(4*ν)) =
      angle ν x + firstSineZero/2 by unfold angle; field_simp; ring]
  rw [he,he,add_right_comm,h.2]

theorem frequencyOfExponential {ν : ℝ} (h : Periodic 1 (harmonic ν)) :
    ∃ n : ℤ, ν = n := by
  apply frequencyOfCosine
  refine ⟨zero_lt_one,fun x => ?_⟩
  have he (t : ℝ) : cosineWave ν t = ((harmonic ν t).re:ℂ) := by
    unfold cosineWave harmonic imaginaryExp
    rw [(theorem_4_7_2_f_parts _).1]
  rw [he,he,h.2]

theorem example_5_1_4_nonintegral {ν : ℝ} (h : ¬∃ n : ℤ, ν = n) :
    ¬Periodic 1 (sineWave ν) ∧ ¬Periodic 1 (cosineWave ν) ∧ ¬Periodic 1 (harmonic ν) :=
  ⟨fun hs => h (frequencyOfSine hs),fun hc => h (frequencyOfCosine hc),
    fun he => h (frequencyOfExponential he)⟩

abbrev NonintegralFrequenciesFail := @example_5_1_4_nonintegral

end

end Tao.Analysis2.Chapter05

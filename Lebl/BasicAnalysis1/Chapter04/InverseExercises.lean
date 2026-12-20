import Lebl.BasicAnalysis1.Chapter04.Inverse
import Lebl.BasicAnalysis1.Chapter04.Oscillation
import Lebl.BasicAnalysis1.Chapter03.MonotoneExercises
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Real Set Filter Chapter03
open scoped Topology

def folded (x : ℝ) := x + 2*x^2*wave x

theorem foldedDeriv {x : ℝ} (h : x ≠ 0) :
    HasDerivAt folded (1+4*x*wave x-2*cos (1/x)) x := by
  apply ((hasDerivAt_id' x).add (((example_4_1_2 x).2.const_mul 2).fun_mul
    (waveDerivative h))).congr_deriv
  field_simp; ring

theorem exercise_4_4_6 :
    folded 0 = 0 ∧ Differentiable ℝ folded ∧ HasDerivAt folded 1 0 ∧
    ∀ I : Set ℝ, IsOpen I → I.OrdConnected → 0 ∈ I → ¬ InjOn folded I := by
  have flat := exercise_4_1_11 (f := wave) (g := fun x => 2*x^2) (I := univ) (c := 0)
    (M := 1) (fun x _ => abs_sin_le_one _)
    (by simpa using ((example_4_1_2 0).2.const_mul 2).hasDerivWithinAt (s := univ))
    (by norm_num)
  have z : HasDerivAt folded 1 0 := by
    unfold folded
    simpa [Pi.add_def,mul_comm] using! (hasDerivAt_id' (0:ℝ)).add (hasDerivWithinAt_univ.mp flat)
  have d : Differentiable ℝ folded := by
    intro x
    by_cases e : x = 0
    · subst x; exact z.differentiableAt
    exact (foldedDeriv e).differentiableAt
  refine ⟨by simp [folded],d,z,fun I o q m j => ?_⟩
  obtain ⟨n,hn⟩ := ((sampleZero (2*π)).eventually (o.eventually_mem m)).exists
  let y := sample (2*π) n
  have p : 0 < y := by unfold y sample; positivity
  have r : HasDerivAt folded (-1) y := by
    apply (foldedDeriv p.ne').congr_deriv
    simp [y,phase,sample,wave,one_div,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi] <;> ring
  have i : Chapter01.BookInterval I := intervalOrd.mpr ⟨⟨0,m,y,hn,p.ne⟩,q⟩
  have k : Chapter01.BookInterval (folded '' I) := intervalOrd.mpr
    ⟨⟨_,mem_image_of_mem folded m,_,mem_image_of_mem folded hn,fun e => p.ne (j m hn e)⟩,
     (q.isPreconnected.image folded d.continuous.continuousOn).ordConnected⟩
  rcases exercise_3_6_8 i k d.continuous.continuousOn j.bijOn_image with s|s
  · have h := (r.hasDerivWithinAt (s := I)).nonneg_of_monotoneOn (intervalCluster i hn) s.monotoneOn
    norm_num at h
  · have h := (z.hasDerivWithinAt (s := I)).nonpos_of_antitoneOn (intervalCluster i m) s.antitoneOn
    norm_num at h
abbrev NonzeroSlopeWithoutLocalInjectivity := exercise_4_4_6

theorem exercise_4_4_7_a {f F : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (df : ∀ x, HasDerivAt f (F x) x)
    (cf : Continuous F) (h : ∀ x, k ≤ F x) :
    Function.Bijective f ∧ ∃ g, RegularInverse f F g univ univ := by
  have d : DerivativesOn f F univ := fun x _ => (df x).hasDerivWithinAt
  have cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have p (x) := hk.trans_le (h x)
  obtain ⟨_,g,v,_⟩ := exercise_4_4_1 df cf p
  have onto : Function.Surjective f := by
    intro y
    let R := (|y-f 0|+1)/k
    have pos : 0 < R := by unfold R; positivity
    have e : k*R = |y-f 0|+1 := by unfold R; field_simp
    obtain ⟨a,_,_,l⟩ := segmentIncrement ordConnected_univ d
      (mem_univ (-R)) (mem_univ 0) (neg_neg_of_pos pos)
    obtain ⟨b,_,_,r⟩ := segmentIncrement ordConnected_univ d
      (mem_univ 0) (mem_univ R) pos
    have lo : f (-R) ≤ y := by
      linarith [mul_le_mul_of_nonneg_right (h a) pos.le,neg_le_abs (y-f 0)]
    have hi : y ≤ f R := by
      linarith [mul_le_mul_of_nonneg_right (h b) pos.le,le_abs_self (y-f 0)]
    obtain ⟨x,_,w⟩ := intermediate_value_Icc (neg_le_self pos.le) cont.continuousOn ⟨lo,hi⟩
    exact ⟨x,w⟩
  rw [image_univ,onto.range_eq] at v
  exact ⟨⟨fun x y e => v.1.injOn (mem_univ x) (mem_univ y) e,onto⟩,g,v⟩
abbrev UniformPositiveSlopeSurjective := @exercise_4_4_7_a

theorem exercise_4_4_7_b : ∃ f : ℝ → ℝ, Differentiable ℝ f ∧
    (∀ x, 0 < deriv f x) ∧ ¬ Function.Surjective f := by
  refine ⟨exp,differentiable_exp,fun x => by rw [(hasDerivAt_exp x).deriv]; exact exp_pos _,?_⟩
  intro h
  obtain ⟨x,e⟩ := h 0
  exact (exp_pos x).ne' e
abbrev PositiveSlopesCanMissZero := exercise_4_4_7_b

end Lebl.BasicAnalysis1.Chapter04

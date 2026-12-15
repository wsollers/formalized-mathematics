import Zorich.MathematicalAnalysis1.Chapter06.IntervalFunctions

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Real MeasureTheory intervalIntegral
variable {x y p q : ℝ} {f g : ℝ → ℝ}

lemma inverse_rectangle (hx : 0 ≤ x) (c : ContinuousOn f (Icc 0 x))
    (u : StrictMonoOn f (Icc 0 x)) (z : f 0 = 0)
    (d : ContinuousOn g (Icc 0 (f x))) (v : MonotoneOn g (Icc 0 (f x)))
    (e : ∀ s ∈ Icc 0 x, g (f s) = s) :
    (∫ t in (0:ℝ)..x, f t)+(∫ t in (0:ℝ)..f x, g t) = x*f x := by
  rcases hx.eq_or_lt with rfl|h
  · simp [z]
  have M (t : ℝ) (ht : t ∈ Icc 0 x) : f t ∈ Icc 0 (f x) :=
    ⟨z ▸ u.monotoneOn (left_mem_Icc.mpr hx) ht ht.1,u.monotoneOn ht (right_mem_Icc.mpr hx) ht.2⟩
  let A := fun s t => t*f t-s*f s-(∫ z in f s..f t, g z)
  have I (s t : ℝ) (l : s ∈ Icc 0 x) (r : t ∈ Icc 0 x) :=
    (d.mono (uIcc_subset_Icc (M s l) (M t r))).intervalIntegrable (μ := volume)
  have H : definition_6_2_1 A 0 x := by
    intro s l t r w q
    unfold A; rw [← integral_add_adjacent_intervals (I s t l r) (I t w r q)]; ring
  have B : Between A f 0 x := by
    intro s l t r k
    have K := u.monotoneOn l r k
    have D : MonotoneOn f (Icc s t) := u.monotoneOn.mono (Icc_subset_Icc l.1 r.2)
    rw [D.sInf_image_Icc k,D.sSup_image_Icc k]
    have L (w) (hw : w ∈ Icc (f s) (f t)) : s ≤ g w ∧ g w ≤ t := by
      have W := Icc_subset_Icc (M s l).1 (M t r).2 hw
      exact ⟨(e s l) ▸ v (M s l) W hw.1,(e t r) ▸ v W (M t r) hw.2⟩
    have U := integral_mono_on K (I s t l r) (intervalIntegrable_const (c := t)) (fun w hw => (L w hw).2)
    have V := integral_mono_on K (intervalIntegrable_const (c := s)) (I s t l r) (fun w hw => (L w hw).1)
    simp only [intervalIntegral.integral_const,smul_eq_mul] at U V
    unfold A; constructor <;> linarith
  have L := proposition_6_4_1 (corollary_6_1_1 h c) H B
  simp only [A,z,zero_mul,sub_zero] at L; linarith

-- 412:26-36 exercise InverseAreas | Figure 6.6: the two areas tile the rectangle exactly on the graph and strictly exceed it off the graph. Only the compact portions needed are used.
theorem exercise_6_4_5_a (hx : 0 ≤ x) (hy : 0 ≤ y)
    (c : ContinuousOn f (Icc 0 x)) (d : ContinuousOn g (Icc 0 (max y (f x))))
    (z : f 0 = 0) (w : g 0 = 0) (l : 0 ≤ f x) (r : 0 ≤ g (max y (f x)))
    (e : ∀ t ∈ Icc 0 x, g (f t) = t) (k : ∀ t ∈ Icc 0 (max y (f x)), f (g t) = t) :
    x*y ≤ (∫ t in (0:ℝ)..x, f t)+(∫ t in (0:ℝ)..y, g t) ∧
    (x*y = (∫ t in (0:ℝ)..x, f t)+(∫ t in (0:ℝ)..y, g t) ↔ y = f x) := by
  have u := c.strictMonoOn_of_injOn_Icc hx (by rwa [z]) (fun a ha b hb p =>
    (e a ha).symm.trans ((congrArg g p).trans (e b hb)))
  have v := d.strictMonoOn_of_injOn_Icc (hy.trans (le_max_left _ _)) (by rwa [w])
    (fun a ha b hb p => (k a ha).symm.trans ((congrArg f p).trans (k b hb)))
  have Q : Icc 0 (f x) ⊆ Icc 0 (max y (f x)) := Icc_subset_Icc_right (le_max_right y (f x))
  have U := inverse_rectangle hx c u z (d.mono Q) (v.monotoneOn.mono Q) e
  have V : y ∈ Icc 0 (max y (f x)) := ⟨hy,le_max_left _ _⟩
  have W : f x ∈ Icc 0 (max y (f x)) := ⟨l,le_max_right _ _⟩
  have D := e x (right_mem_Icc.mpr hx)
  rcases lt_trichotomy y (f x) with h|h|h
  · have S := Icc_subset_Icc V.1 W.2
    have H := integral_lt_integral_of_continuousOn_of_le_of_exists_lt h (d.mono S)
      (continuousOn_const (c := x)) (fun t ht => (v.monotoneOn (S (Ioc_subset_Icc_self ht)) W ht.2).trans_eq D)
      ⟨y,left_mem_Icc.mpr h.le,(v V W h).trans_eq D⟩
    rw [intervalIntegral.integral_const,smul_eq_mul] at H
    have E := integral_add_adjacent_intervals (μ := volume)
      ((d.mono (Icc_subset_Icc_right V.2)).intervalIntegrable_of_Icc hy)
      ((d.mono S).intervalIntegrable_of_Icc h.le)
    exact ⟨by linarith,iff_of_false (by linarith) h.ne⟩
  · subst y; exact ⟨U.ge,iff_of_true U.symm rfl⟩
  have S := Icc_subset_Icc W.1 V.2
  have H := integral_lt_integral_of_continuousOn_of_le_of_exists_lt h (continuousOn_const (c := x))
    (d.mono S) (fun t ht => D.symm.trans_le (v.monotoneOn W (S (Ioc_subset_Icc_self ht)) ht.1.le))
    ⟨y,right_mem_Icc.mpr h.le,D.symm.trans_lt (v W V h)⟩
  rw [intervalIntegral.integral_const,smul_eq_mul] at H
  have E := integral_add_adjacent_intervals (μ := volume) ((d.mono Q).intervalIntegrable_of_Icc l)
    ((d.mono S).intervalIntegrable_of_Icc h.le)
  exact ⟨by linarith,iff_of_false (by linarith) h.ne'⟩

-- 413:4-10 exercise YoungFromAreas | Apply (a) to powers p−1 and q−1, and evaluate the two areas.
theorem exercise_6_4_5_b (hx : 0 ≤ x) (hy : 0 ≤ y) (h : p.HolderConjugate q) :
    x*y ≤ x^p/p+y^q/q ∧ (x*y = x^p/p+y^q/q ↔ y = x^(p-1)) := by
  have E : (p-1)*(q-1) = 1 := by linarith [h.mul_eq_add]
  have C (r : ℝ) (hr : 0 < r) : Continuous (fun t : ℝ => t^r) :=
    continuous_id.rpow_const fun _ => Or.inr hr.le
  have H := exercise_6_4_5_a hx hy (C _ h.sub_one_pos).continuousOn
    (C _ h.symm.sub_one_pos).continuousOn (zero_rpow h.sub_one_ne_zero)
    (zero_rpow h.symm.sub_one_ne_zero) (rpow_nonneg hx _)
    (rpow_nonneg (hy.trans (le_max_left _ _)) _)
    (by intro t ht; rw [← rpow_mul ht.1,E,rpow_one])
    (by intro t ht; rw [← rpow_mul ht.1,mul_comm,E,rpow_one])
  rw [integral_rpow (Or.inl (show -1 < p-1 by linarith [h.lt])),
    integral_rpow (Or.inl (show -1 < q-1 by linarith [h.symm.lt]))] at H
  simpa [zero_rpow h.ne_zero,zero_rpow h.symm.ne_zero] using H

-- 413:11-11 exercise YoungEquality | Equivalent geometric condition xᵖ=yᑫ.
theorem exercise_6_4_5_c (hx : 0 ≤ x) (hy : 0 ≤ y) (h : p.HolderConjugate q) :
    y = x^(p-1) ↔ x^p = y^q :=
  (exercise_6_4_5_b hx hy h).2.symm.trans (young_inequality_eq_iff_of_nonneg hx hy h)
abbrev InverseAreas := @exercise_6_4_5_a
abbrev YoungFromAreas := @exercise_6_4_5_b
abbrev YoungEquality := @exercise_6_4_5_c
end
end Zorich.MathematicalAnalysis1.Chapter06

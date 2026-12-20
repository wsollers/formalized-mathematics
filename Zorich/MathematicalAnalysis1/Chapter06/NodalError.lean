import Zorich.MathematicalAnalysis1.Chapter06.Quadrature
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Lagrange

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set MeasureTheory Polynomial intervalIntegral
variable {a b : ℝ} {m : ℕ}

-- 252:58-253:5 Repeated Rolle, with no continuity assumption on the last derivative.
theorem exercise_5_3_11_a (A : ℕ → ℝ → ℝ) (n : ℕ)
    (C₀ : ∀ i < n, ContinuousOn (A i) (Icc a b))
    (D : ∀ i < n, ∀ x ∈ Ioo a b, HasDerivAt (A i) (A (i+1) x) x)
    (z : Fin (n+1) → ℝ) (s : StrictMono z) (l : ∀ i, z i ∈ Icc a b)
    (h : ∀ i, A 0 (z i) = 0) :
    ∃ x, z 0 ≤ x ∧ x ≤ z (Fin.last n) ∧ (0 < n → x ∈ Ioo a b) ∧ A n x = 0 := by
  induction n generalizing A with
  | zero => exact ⟨z 0,le_rfl,le_rfl,by simp,h 0⟩
  | succ n ih =>
    have pair (i : Fin (n+1)) : ∃ y ∈ Ioo (z i.castSucc) (z i.succ), A 1 y = 0 := by
      apply exists_hasDerivAt_eq_zero (s (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
        ((C₀ 0 (Nat.succ_pos n)).mono (Icc_subset_Icc (l _).1 (l _).2))
        ((h _).trans (h _).symm)
      exact fun x hx => D 0 (Nat.succ_pos n) x
        ⟨(l _).1.trans_lt hx.1,hx.2.trans_le (l _).2⟩
    choose y hy hy' using pair
    have sy : StrictMono y := by
      intro i j hij
      have q : i.succ ≤ j.castSucc := hij
      exact (hy i).2.trans_le ((s.monotone q).trans (hy j).1.le)
    have ly (i) : y i ∈ Ioo a b :=
      ⟨(l i.castSucc).1.trans_lt (hy i).1,(hy i).2.trans_le (l i.succ).2⟩
    obtain ⟨x,hx,hx',_,u⟩ := ih (fun j => A (j+1))
      (fun i hi => C₀ _ (Nat.succ_lt_succ hi))
      (fun i hi => D _ (Nat.succ_lt_succ hi)) y sy
      (fun i => Ioo_subset_Icc_self (ly i)) hy'
    refine ⟨x,(hy 0).1.le.trans hx,hx'.trans (hy (Fin.last n)).2.le,
      fun _ => ⟨(ly 0).1.trans_le hx,hx'.trans_lt (ly _).2⟩,u⟩

abbrev RepeatedRolle := @exercise_5_3_11_a

-- 253:13-15 Repeat each node once for every unit of multiplicity. A block
-- from i to j at a single point requires the derivative of order j-i to vanish.
theorem rolleWithMultiplicityInterior (A : ℕ → ℝ → ℝ) (n : ℕ)
    (c : ∀ i < n, ContinuousOn (A i) (Icc a b))
    (d : ∀ i < n, ∀ x ∈ Ioo a b, HasDerivAt (A i) (A (i+1) x) x)
    (z : Fin (n+1) → ℝ) (s : Monotone z) (l : ∀ i, z i ∈ Icc a b)
    (h : ∀ i j, i ≤ j → z i = z j → A (j.val-i.val) (z i) = 0) :
    ∃ x ∈ Icc (z 0) (z (Fin.last n)), A n x = 0 ∧
      (z 0 < z (Fin.last n) → x ∈ Ioo (z 0) (z (Fin.last n))) := by
  induction n generalizing A with
  | zero => exact ⟨z 0,⟨le_rfl,le_rfl⟩,h 0 0 le_rfl rfl,fun e => (lt_irrefl _ e).elim⟩
  | succ n ih =>
    have hz (i) : A 0 (z i) = 0 := by simpa using h i i le_rfl rfl
    have pair (i : Fin (n+1)) : ∃ y, A 1 y = 0 ∧
        ((z i.castSucc = y ∧ y = z i.succ) ∨ y ∈ Ioo (z i.castSucc) (z i.succ)) := by
      have lt : i.castSucc < i.succ := Fin.castSucc_lt_succ
      rcases (s lt.le).eq_or_lt with e|e
      · exact ⟨_,by simpa using h _ _ lt.le e,Or.inl ⟨rfl,e⟩⟩
      obtain ⟨y,hy,zero⟩ := exists_hasDerivAt_eq_zero e
        ((c 0 (Nat.succ_pos n)).mono (Icc_subset_Icc (l _).1 (l _).2))
        ((hz _).trans (hz _).symm)
        (fun x hx => d 0 (Nat.succ_pos n) x ⟨(l _).1.trans_lt hx.1,hx.2.trans_le (l _).2⟩)
      exact ⟨y,zero,Or.inr hy⟩
    choose y hy gap using pair
    have bounds (i) : z i.castSucc ≤ y i ∧ y i ≤ z i.succ := by
      rcases gap i with e|e
      · exact ⟨e.1.le,e.2.le⟩
      exact ⟨e.1.le,e.2.le⟩
    have between {i j : Fin (n+1)} (e : i < j) : z i.succ ≤ z j.castSucc := s e
    have sy : Monotone y := by
      intro i j e
      rcases e.eq_or_lt with rfl|lt
      · exact le_rfl
      exact (bounds i).2.trans ((between lt).trans (bounds j).1)
    have ly (i) : y i ∈ Icc a b :=
      ⟨(l _).1.trans (bounds i).1,(bounds i).2.trans (l _).2⟩
    have roots (i j : Fin (n+1)) (ij : i ≤ j) (e : y i = y j) :
        A (j.val-i.val+1) (y i) = 0 := by
      rcases ij.eq_or_lt with rfl|lt
      · simpa using hy i
      have u : z i.castSucc = y i := (gap i).resolve_right
        (fun g => (g.2.trans_le ((between lt).trans (bounds j).1)).ne e) |>.1
      have v : y j = z j.succ := (gap j).resolve_right
        (fun g => (((bounds i).2.trans (between lt)).trans_lt g.1).ne e) |>.2
      have m := h i.castSucc j.succ (by change i.val ≤ j.val + 1; omega) (u.trans (e.trans v))
      rwa [u,show j.succ.val - i.castSucc.val = j.val - i.val + 1 by
        change j.val + 1 - i.val = _
        omega] at m
    obtain ⟨x,hx,r,inside⟩ := ih (fun i => A (i+1)) (fun i hi => c _ (Nat.succ_lt_succ hi))
      (fun i hi => d _ (Nat.succ_lt_succ hi)) y sy ly roots
    refine ⟨x,⟨(bounds 0).1.trans hx.1,hx.2.trans (bounds _).2⟩,r,?_⟩
    intro lt
    rcases (sy (show (0 : Fin (n+1)) ≤ Fin.last n from Fin.zero_le _)).eq_or_lt with e|e
    · have xy : x = y 0 := le_antisymm (hx.2.trans e.ge) hx.1
      constructor
      · rw [xy,e]
        rcases gap (Fin.last n) with g|g
        · exact lt.trans_eq g.2.symm
        exact (s (Fin.zero_le _)).trans_lt g.1
      · rw [xy]
        rcases gap 0 with g|g
        · exact g.1.symm.trans_lt lt
        exact g.2.trans_le (s (Fin.le_last _))
    exact ⟨(bounds 0).1.trans_lt (inside e).1,(inside e).2.trans_le (bounds _).2⟩

theorem exercise_5_3_11_c (A : ℕ → ℝ → ℝ) (n : ℕ)
    (c : ∀ i < n, ContinuousOn (A i) (Icc a b))
    (d : ∀ i < n, ∀ x ∈ Ioo a b, HasDerivAt (A i) (A (i+1) x) x)
    (z : Fin (n+1) → ℝ) (s : Monotone z) (l : ∀ i, z i ∈ Icc a b)
    (h : ∀ i j, i ≤ j → z i = z j → A (j.val-i.val) (z i) = 0) :
    ∃ x ∈ Icc (z 0) (z (Fin.last n)), A n x = 0 := by
  obtain ⟨x,hx,r,_⟩ := rolleWithMultiplicityInterior A n c d z s l h
  exact ⟨x,hx,r⟩
abbrev RolleWithMultiplicity := @exercise_5_3_11_c

private lemma nodal_top (u : Fin m → ℝ) :
    derivative^[m] (Lagrange.nodal Finset.univ u) = C (m.factorial : ℝ) := by
  let W := Lagrange.nodal Finset.univ u
  have deg : W.natDegree = m := by simp [W,Lagrange.natDegree_nodal]
  have top : W.coeff m = 1 := by
    have h : W.coeff W.natDegree = 1 := by rw [coeff_natDegree]; exact Lagrange.nodal_monic
    rwa [deg] at h
  change derivative^[m] W = _
  ext i
  rw [coeff_iterate_derivative]
  cases i with
  | zero => simp [top,Nat.descFactorial_self,nsmul_eq_mul]
  | succ i =>
    rw [coeff_eq_zero_of_natDegree_lt (show W.natDegree < i+1+m by omega)]
    simp

private lemma interpolant_eval (u : Fin m → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    (Lagrange.interpolate Finset.univ u (f ∘ u)).eval x = interpolant u f x := by
  rw [Lagrange.interpolate_apply,eval_finsetSum,interpolant]
  apply Finset.sum_congr rfl
  intro i _
  simp only [eval_mul,eval_C,Function.comp_apply,Lagrange.basis,eval_prod,
    Lagrange.basisDivisor,eval_sub,eval_X,basis,inv_mul_eq_div]

-- 393:24-26 correction InterpolantDegreeBound | Evaluation agrees with the displayed sum, including for zero data.
theorem p393_l26_corrected (u : Fin m → ℝ) (inj : Function.Injective u) (f : ℝ → ℝ) :
    ∃ P : ℝ[X], P.degree < m ∧ ∀ t, P.eval t = interpolant u f t := by
  refine ⟨Lagrange.interpolate Finset.univ u (f ∘ u),?_,interpolant_eval u f⟩
  simpa using Lagrange.degree_interpolate_lt (f ∘ u) (s := Finset.univ) inj.injOn
abbrev InterpolantDegreeBound := @p393_l26_corrected

-- 253:6-12 The m-th derivative need only exist on the open interval.
theorem exercise_5_3_11_b (ab : a < b) (hm : 0 < m) {u : Fin m → ℝ}
    (inj : Function.Injective u) (mem : ∀ i, u i ∈ Icc a b)
    (F : ℕ → ℝ → ℝ) (c : ∀ i < m, ContinuousOn (F i) (Icc a b))
    (d : ∀ i < m, ∀ t ∈ Ioo a b, HasDerivAt (F i) (F (i+1) t) t)
    (x : ℝ) (hx : x ∈ Icc a b) :
    ∃ y ∈ Ioo a b, F 0 x - interpolant u (F 0) x =
      F m y / m.factorial * ∏ i, (x-u i) := by
  classical
  let f := F 0
  change ∃ y ∈ Ioo a b, f x - interpolant u f x = F m y / m.factorial * ∏ i, (x-u i)
  by_cases r : ∃ i, x = u i
  · obtain ⟨i,rfl⟩ := r
    obtain ⟨y,l,k⟩ := exists_between ab
    refine ⟨y,⟨l,k⟩,?_⟩
    rw [p393_l24 inj,sub_self,Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (u i)),mul_zero]
  let L := Lagrange.interpolate Finset.univ u (f ∘ u)
  let W := Lagrange.nodal Finset.univ u
  have Z : derivative^[m] L = 0 := by
    apply iterate_derivative_eq_zero_of_degree_lt
    simpa [L] using (Lagrange.degree_interpolate_lt (r := f ∘ u)
      (s := Finset.univ) inj.injOn)
  have nz : W.eval x ≠ 0 := Lagrange.eval_nodal_not_at_node fun i _ e => r ⟨i,e⟩
  let K := (f x-L.eval x)/W.eval x
  let A (j : ℕ) (t : ℝ) := F j t -
    (derivative^[j] L).eval t - K*(derivative^[j] W).eval t
  have C₀ (j : ℕ) (hj : j < m) : ContinuousOn (A j) (Icc a b) :=
    ((c j hj).sub
      (derivative^[j] L).continuous.continuousOn).sub
      (continuousOn_const.mul (derivative^[j] W).continuous.continuousOn)
  have D (j : ℕ) (hj : j < m) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (A j) (A (j+1) t) t := by
    simpa only [A,Pi.sub_def,Function.iterate_succ_apply'] using
      ((d j hj t ht).sub ((derivative^[j] L).hasDerivAt t)).sub
        (((derivative^[j] W).hasDerivAt t).const_mul K)
  let S := insert x (Finset.univ.image u)
  have card : S.card = m+1 := by
    have n : x ∉ Finset.univ.image u := by
      rintro e; obtain ⟨i,_,ei⟩ := Finset.mem_image.mp e; exact r ⟨i,ei.symm⟩
    rw [show S = insert x (Finset.univ.image u) from rfl,Finset.card_insert_of_notMem n,
      Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have roots (t) (ht : t ∈ S) : t ∈ Icc a b ∧ A 0 t = 0 := by
    simp only [S,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at ht
    rcases ht with rfl|⟨i,rfl⟩
    · exact ⟨hx,by simp [A,K,f,div_mul_cancel₀ _ nz]⟩
    · have v : (L.eval (u i)) = f (u i) := Lagrange.eval_interpolate_at_node (f ∘ u) inj.injOn (Finset.mem_univ i)
      exact ⟨mem i,by simp [A,v,W,Lagrange.eval_nodal_at_node,f]⟩
  obtain ⟨y,_,_,hy,Y⟩ := exercise_5_3_11_a A m C₀ D (S.orderEmbOfFin card)
    (S.orderEmbOfFin card).strictMono (fun i => (roots _ (S.orderEmbOfFin_mem card i)).1)
    (fun i => (roots _ (S.orderEmbOfFin_mem card i)).2)
  have e : F m y = K*m.factorial := by
    simpa [A,Z,W,nodal_top,sub_eq_zero] using Y
  refine ⟨y,hy hm,?_⟩
  rw [e,mul_div_cancel_right₀ _ (show (m.factorial:ℝ) ≠ 0 by positivity),
    ← interpolant_eval u f x,← Lagrange.eval_nodal]
  exact (div_mul_cancel₀ _ nz).symm
abbrev LagrangeErrorByRolle := @exercise_5_3_11_b

-- 393:38-44 claim NodalRemainder | Apply Rolle to successive pairs of zeros of the residual and its derivatives.
theorem p393_l38 (ab : a < b) (hm : 0 < m) {u : Fin m → ℝ}
    (inj : Function.Injective u) (mem : ∀ i, u i ∈ Icc a b)
    {f : ℝ → ℝ} (h : ContDiffOn ℝ m f (Icc a b)) (x : ℝ) (hx : x ∈ Icc a b) :
    ∃ y ∈ Ioo a b, f x - interpolant u f x =
      iteratedDerivWithin m f (Icc a b) y / m.factorial * ∏ i, (x-u i) := by
  have uD := uniqueDiffOn_Icc ab
  have d (j : ℕ) (hj : j < m) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (iteratedDerivWithin j f (Icc a b))
        (iteratedDerivWithin (j+1) f (Icc a b) t) t := by
    rw [iteratedDerivWithin_succ]
    exact ((h.differentiableOn_iteratedDerivWithin (m := j) (by exact_mod_cast hj)
      uD) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  simpa only [iteratedDerivWithin_zero] using
    exercise_5_3_11_b ab hm inj mem (fun i => iteratedDerivWithin i f (Icc a b))
      (fun i hi => h.continuousOn_iteratedDerivWithin (by exact_mod_cast hi.le) uD) d x hx
abbrev NodalRemainder := @p393_l38

-- 393:85-394:7 exercise NodalQuadratureBound | Bound the absolute residual before integration; the intermediate point need not vary measurably.
theorem exercise_6_3_9_b (ab : a < b) (hm : 0 < m) {u : Fin m → ℝ}
    (inj : Function.Injective u) (mem : ∀ i, u i ∈ Icc a b)
    {f : ℝ → ℝ} (h : ContDiffOn ℝ m f (Icc a b)) {M : ℝ}
    (bound : ∀ x ∈ Icc a b, |iteratedDerivWithin m f (Icc a b) x| ≤ M) :
    |(∫ x in a..b, f x) - (∫ x in a..b, interpolant u f x)| ≤
      M / m.factorial * ∫ x in a..b, |∏ i, (x-u i)| := by
  have H := h.continuousOn.intervalIntegrable_of_Icc (μ := volume) ab.le
  have I : IntervalIntegrable (interpolant u f) volume a b := by
    obtain ⟨P,_,e⟩ := p393_l26_corrected u inj f
    rw [← (show (fun x => P.eval x) = interpolant u f from funext e)]
    exact P.continuous.intervalIntegrable a b
  rw [← intervalIntegral.integral_sub H I,← intervalIntegral.integral_const_mul]
  apply (abs_integral_le_integral_abs ab.le).trans
  apply integral_mono_on ab.le (H.sub I).abs (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro x hx
  obtain ⟨y,hy,e⟩ := p393_l38 ab hm inj mem h x hx
  change |f x - interpolant u f x| ≤ _
  rw [e,abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial)]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (bound y (Ioo_subset_Icc_self hy)) (Nat.cast_nonneg _))
    (abs_nonneg _)
abbrev NodalQuadratureBound := @exercise_6_3_9_b
end
end Zorich.MathematicalAnalysis1.Chapter06

import Zorich.MathematicalAnalysis1.Chapter08.Partials
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Asymptotics Metric
variable {m n : ℕ} {f : Point m → ℝ} {x h : Point m} {G : Set (Point m)}

def jet (h : Point m) (f : Point m → ℝ) : ℕ → Point m → ℝ
  | 0 => f
  | n+1 => fun y => ∑ i, h i * jet h (partialAt f i) n y

private lemma lower (H : p479_l63 G (n+1) f) (i : Fin m) : p479_l63 G n (partialAt f i) := by
  have e (w) : p478_l04 (partialAt f i) w = p478_l04 f (w ++ [i]) := by simp [p478_l04]
  exact ⟨fun w hw => by rw [e]; exact H.1 _ (by simp; omega),
    fun w hw => by rw [e]; exact H.2 _ (by simp; omega)⟩

private lemma chordFirst (ho : IsOpen G) (H : p479_l63 G (n+1) f) {t : ℝ}
    (ht : chord x h t ∈ G) : HasDerivAt (f ∘ chord x h)
      (∑ i, h i * partialAt f i (chord x h t)) t := by
  have d := theorem_8_4_2 (f := f) (eventually_of_mem (ho.mem_nhds ht) (H.2 [] (by simp)))
    (fun i => (H.1 [i] (by simp) _ ht).continuousAt (ho.mem_nhds ht))
  simpa [ContinuousLinearMap.sum_apply,mul_comm] using d.comp_hasDerivAt t (chord_deriv x h t)

-- 480:9-46 The first two diagonal contractions in the plane, combining both mixed terms.
theorem example_8_4_1 {G : Set (Point 2)} (ho : IsOpen G) {f : Point 2 → ℝ} (hf : p479_l63 G 2 f)
    {x : Point 2} (hx : x ∈ G) (h : Point 2) :
    jet h f 1 x = h 0 * partialAt f 0 x + h 1 * partialAt f 1 x ∧
    jet h f 2 x = h 0^2*p477_l45 f 0 0 x + 2*h 0*h 1*p477_l45 f 0 1 x + h 1^2*p477_l45 f 1 1 x := by
  have e : p477_l45 f 1 0 x = p477_l45 f 0 1 x :=
    proposition_8_4_1 ho hf (List.Perm.swap 0 1 []) (by simp) hx
  simp only [jet,Fin.sum_univ_two,p477_l45] at *; rw [e]; exact ⟨trivial,by ring⟩

-- 480:47-59 On the open preimage of the domain the line restriction is Cᵏ and its kth derivative is the recursive sum over all index words.
theorem example_8_4_2 (ho : IsOpen G) (hf : p479_l63 G n f) (x h : Point m) :
    ContDiffOn ℝ n (f ∘ chord x h) (chord x h ⁻¹' G) ∧
    EqOn (iteratedDeriv n (f ∘ chord x h)) (jet h f n ∘ chord x h) (chord x h ⁻¹' G) := by
  let U := chord x h ⁻¹' G
  have hu : IsOpen U := ho.preimage (by unfold chord; fun_prop)
  induction n generalizing f with
  | zero =>
    refine ⟨contDiffOn_zero.mpr ?_,by intro t _; simp [jet]⟩
    exact (show ContinuousOn f G from hf.1 [] (by simp)).comp
      (by unfold chord; fun_prop) (fun _ h => h)
  | succ n ih =>
    have d : EqOn (deriv (f ∘ chord x h)) (fun t => ∑ i, h i * (partialAt f i ∘ chord x h) t) U :=
      fun t ht => (chordFirst ho hf ht).deriv
    have c (i) := (ih (lower hf i)).1
    constructor
    · rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hu]
      refine ⟨fun t ht => (chordFirst ho hf ht).differentiableAt.differentiableWithinAt,
        by simp, (ContDiffOn.sum fun i _ => contDiffOn_const.mul (c i)).congr d⟩
    · intro t ht
      rw [iteratedDeriv_succ', (d.eventuallyEq_of_mem (hu.mem_nhds ht)).iteratedDeriv_eq n]
      have ct (i) := (c i).contDiffAt (hu.mem_nhds ht)
      rw [iteratedDeriv_fun_sum (fun i _ => contDiffAt_const.mul (ct i))]
      simp only [Function.comp_apply,jet]
      apply Finset.sum_congr rfl; intro i _
      rw [iteratedDeriv_const_mul_field]; exact congrArg (h i * ·) ((ih (lower hf i)).2 ht)

-- 481:5-36 Degree n (book n−1) segment Taylor polynomial at zero evaluated at one, with integral remainder involving the (n+1)st directional contraction.
theorem theorem_8_4_4 (ho : IsOpen G) (hf : p479_l63 G (n+1) f) (hs : MapsTo (chord x h) (Icc 0 1) G) :
    f (x+h) - taylorWithinEval (f ∘ chord x h) n (Icc 0 1) 0 1 =
      ∫ t in (0:ℝ)..1, ((1-t)^n / (n.factorial:ℝ)) * jet h f (n+1) (chord x h t) := by
  obtain ⟨c,e⟩ := example_8_4_2 ho hf x h
  have a : Icc 0 1 ⊆ chord x h ⁻¹' G := hs
  have b := taylor_integral_remainder (n := n) (x₀ := 0) (x := 1)
    (c.mono (by simpa [uIcc_of_le zero_le_one] using a))
  rw [uIcc_of_le zero_le_one,Function.comp_apply,show chord x h 1 = x+h by simp [chord]] at b
  rw [b]
  apply intervalIntegral.integral_congr; intro t ht
  rw [uIcc_of_le zero_le_one] at ht; dsimp only
  have hu := ho.preimage (show Continuous (chord x h) by unfold chord; fun_prop)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (c.contDiffAt (hu.mem_nhds (a ht))) ht,e (a ht)]; rfl

-- 481:37-52 Constant evaluation of the quadratic derivative doubles the increment at one.
theorem p481_l37_obstruction : (∫ _t in (0:ℝ)..1, (2:ℝ)*1) ≠ (1:ℝ)^2-0^2 := by norm_num

-- 481:37-63 Use the subsegment ending at x+τh, whose running point is x+(tτ)h, to recover the general expansion.
theorem p481_l37_corrected (ho : IsOpen G) (hf : p479_l63 G (n+1) f) (hs : MapsTo (chord x h) (Icc 0 1) G)
    (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) :
    f (x+τ • h) - taylorWithinEval (f ∘ chord x (τ • h)) n (Icc 0 1) 0 1 =
      ∫ t in (0:ℝ)..1, ((1-t)^n/(n.factorial:ℝ))*jet (τ • h) f (n+1) (chord x h (t*τ)) := by
  have a : MapsTo (chord x (τ • h)) (Icc 0 1) G := by
    intro t ht; simpa [chord,smul_smul] using hs (show t*τ ∈ Icc (0:ℝ) 1 from
      ⟨mul_nonneg ht.1 hτ.1,(mul_le_of_le_one_right ht.1 hτ.2).trans ht.2⟩)
  simpa [chord,smul_smul] using theorem_8_4_4 ho hf a

-- 482:11-26 The remainder is the next directional contraction at a single strictly intermediate parameter divided by its factorial.
theorem p482_l11 (ho : IsOpen G) (hf : p479_l63 G (n+1) f) (hs : MapsTo (chord x h) (Icc 0 1) G) :
    ∃ t ∈ Ioo (0:ℝ) 1, f (x+h) - taylorWithinEval (f ∘ chord x h) n (Icc 0 1) 0 1 =
      jet h f (n+1) (chord x h t) / ((n+1).factorial:ℝ) := by
  obtain ⟨c,e⟩ := example_8_4_2 ho hf x h
  obtain ⟨t,ht,q⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) zero_ne_one
    (c.mono (by rw [uIcc_of_le zero_le_one]; exact hs))
  rw [uIoo_of_lt zero_lt_one] at ht
  rw [e (show t ∈ chord x h ⁻¹' G from hs (Ioo_subset_Icc_self ht))] at q
  exact ⟨t,ht,by simpa [uIcc_of_le zero_le_one,chord] using q⟩

private lemma jetControl (ho : IsOpen G) (hx : x∈G) (hf : p479_l63 G n f) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ y in 𝓝 x, ∀ h : Point m, |jet h f n y-jet h f n x| ≤ ε*‖h‖^n := by
  induction n generalizing f ε with
  | zero =>
    have h : ContinuousAt f x := (hf.1 [] (by simp) x hx).continuousAt (ho.mem_nhds hx)
    filter_upwards [h.eventually (ball_mem_nhds _ he)] with y hy
    intro u; simpa [jet,Real.dist_eq] using (mem_ball.mp hy).le
  | succ n ih =>
    let δ := ε/((m:ℝ)+1)
    have hd : 0<δ := by unfold δ;positivity
    have all : ∀ᶠ y in 𝓝 x, ∀ i : Fin m, ∀ h : Point m,
        |jet h (partialAt f i) n y-jet h (partialAt f i) n x| ≤ δ*‖h‖^n :=
      eventually_all.mpr (fun i => ih (lower hf i) δ hd)
    filter_upwards [all] with y hy
    intro h; simp only [jet]; rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin m, δ*‖h‖^(n+1) := by
        apply Finset.sum_le_sum;intro i _;rw [← mul_sub,abs_mul]
        exact (mul_le_mul ((p450_l25 h).1 i) (hy i h) (abs_nonneg _) (norm_nonneg _)).trans_eq (by rw [pow_succ];ring)
      _ = ((m:ℝ)*δ)*‖h‖^(n+1) := by simp [nsmul_eq_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have k : ((m:ℝ)+1)*δ=ε := by unfold δ;field_simp
        nlinarith) (by positivity)

lemma endpointJets (ho : IsOpen G) (hx : x∈G) (hf : p479_l63 G (n+1) f) (h : Point m) :
    taylorWithinEval (f ∘ chord x h) n (Icc 0 1) 0 1 = ∑ i ∈ Finset.range (n+1), jet h f i x/(i.factorial:ℝ) := by
  rw [taylor_within_apply];apply Finset.sum_congr rfl;intro i hi
  have l := (Finset.mem_range.mp hi).le
  have fi : p479_l63 G i f := ⟨fun w hw => hf.1 _ (hw.trans l),fun w hw => hf.2 _ (hw.trans_le l)⟩
  obtain ⟨c,e⟩ := example_8_4_2 ho fi x h
  have z : (0:ℝ) ∈ chord x h ⁻¹' G := by simpa [chord] using hx
  have op := ho.preimage (show Continuous (chord x h) by unfold chord;fun_prop)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (c.contDiffAt (op.mem_nhds z))
    (left_mem_Icc.mpr zero_le_one),e z]
  simp [chord,div_eq_inv_mul]

-- 482:27-57 The moving mean point stays in a common ball for every direction. Estimate the entire highest-order contraction there.
theorem p482_l27 (ho : IsOpen G) (hx : x∈G) (hf : p479_l63 G (n+1) f) :
    (fun h => f (x+h) - ∑ i ∈ Finset.range (n+2), jet h f i x/(i.factorial:ℝ)) =o[𝓝 0]
      (fun h => ‖h‖^(n+1)) := by
  rw [isLittleO_iff];intro ε he
  let a : ℝ := (n+1).factorial
  have ha : 0<a := by unfold a;positivity
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) (jetControl ho hx hf (ε*a) (mul_pos he ha)))
  filter_upwards [ball_mem_nhds (0:Point m) hr] with h hh
  have sub (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : chord x h t ∈ ball x r := by
    rw [mem_ball,dist_eq_norm];simp only [chord,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa using mem_ball.mp hh)
  obtain ⟨t,ht,e⟩ := p482_l11 (h:=h) ho hf (fun s hs => (b (sub _ hs)).1)
  have l := (b (sub t (Ioo_subset_Icc_self ht))).2 h
  rw [Finset.sum_range_succ,← endpointJets ho hx hf,← sub_sub,e,← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos ha,
    Real.norm_of_nonneg (by positivity),div_le_iff₀ ha]
  exact l.trans_eq (by ring)

abbrev UniformPeanoTaylor := @p482_l27
abbrev TwoVariableJet := @example_8_4_1
abbrev SegmentJets := @example_8_4_2
abbrev SegmentTaylorIntegral := @theorem_8_4_4
abbrev FrozenTaylorArgument := @p481_l37_obstruction
abbrev ScaledTaylorSegment := @p481_l37_corrected
abbrev SegmentLagrange := @p482_l11

end
end Zorich.MathematicalAnalysis1.Chapter08

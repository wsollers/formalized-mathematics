import Trench.IntroductionToRealAnalysis.Chapter02.Expansions

/-! §2.5. Truncation in the displaced variable is the jet projection.
Chain and product rules imply that substitution respects that projection. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Filter Topology Finset Real
variable {n : ℕ} {a : ℝ} {f g F G : ℝ → ℝ}

theorem polynomialPoint (f : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    p082_l40 n (p108_l19 f n a) a := by
  have t : ContDiff ℝ (n : ℕ) (p108_l19 f n a) := by
    rw [(p108_l27 ..).1]
    unfold p107_l35; fun_prop
  exact pointOfTower (contDiff_nat_iff_iteratedDeriv.mp t).2

theorem chainNear (u : p082_l40 (n+2) f (g a)) (v : p082_l40 (n+2) g a) :
    deriv (f ∘ g) =ᶠ[𝓝 a] (deriv f ∘ g) * deriv g := by
  filter_upwards [(pointFirst v).continuousAt.eventually u.1,v.1] with x hx hy
  exact ((pointFirst hx).hasDerivAt.comp x (pointFirst hy).hasDerivAt).deriv

theorem composedPoint (u : p082_l40 n f (g a)) (v : p082_l40 n g a) :
    p082_l40 n (f ∘ g) a := by
  induction n generalizing f g a with
  | zero => trivial
  | succ n ih =>
    refine ⟨(((pointFirst v).continuousAt.eventually u.1).and v.1).mono
      fun _ p => ih p.1 p.2,?_⟩
    cases n with
    | zero => simpa using (pointFirst u).comp a (pointFirst v)
    | succ k =>
      have t := (productJet (ih (pointShift u) v.1.self_of_nhds) (pointShift v)).1
      rw [iteratedDeriv_succ']
      refine t.2.congr_of_eventuallyEq ?_
      exact (chainNear u v).eventuallyEq_nhds.mono fun _ h => h.iteratedDeriv_eq k

def Agree (n : ℕ) (f F : ℝ → ℝ) (a : ℝ) :=
  ∀ i ≤ n, iteratedDeriv i f a = iteratedDeriv i F a

theorem agreeChain (u : p082_l40 n f (g a)) (v : p082_l40 n g a)
    (s : p082_l40 n F (G a)) (t : p082_l40 n G a)
    (p : Agree n f F (g a)) (q : Agree n g G a) :
    iteratedDeriv n (f ∘ g) a = iteratedDeriv n (F ∘ G) a := by
  induction n using Nat.strong_induction_on generalizing f g F G with
  | h n ih =>
    have eq : g a = G a := by simpa using q 0 (Nat.zero_le _)
    cases n with
    | zero => simpa [Function.comp_def,← eq] using p 0 le_rfl
    | succ n =>
      rw [iteratedDeriv_succ',iteratedDeriv_succ']
      cases n with
      | zero =>
        have ru := p 1 le_rfl
        have rv := q 1 le_rfl
        simp only [iteratedDeriv_one] at ru rv
        rw [eq] at ru
        simp only [iteratedDeriv_zero,
          ((pointFirst u).hasDerivAt.comp a (pointFirst v).hasDerivAt).deriv,
          ((pointFirst s).hasDerivAt.comp a (pointFirst t).hasDerivAt).deriv,ru,rv,eq]
      | succ k =>
        rw [(chainNear u v).iteratedDeriv_eq,(chainNear s t).iteratedDeriv_eq,
          (exercise_2_3_12 (composedPoint (pointShift u) v.1.self_of_nhds) (pointShift v)).2,
          (exercise_2_3_12 (composedPoint (pointShift s) t.1.self_of_nhds) (pointShift t)).2]
        refine sum_congr rfl fun i hi => ?_
        have m := mem_range.mp hi
        have r := ih i (by omega) (orderDown (pointShift u) (by omega))
          (orderDown v (by omega)) (orderDown (pointShift s) (by omega))
          (orderDown t (by omega)) (fun j hj => by
            simpa only [iteratedDeriv_succ'] using p (j+1) (by omega))
          (fun j hj => q j (by omega))
        rw [r,← iteratedDeriv_succ',← iteratedDeriv_succ',q _ (by omega)]

-- @118:69-119:6 TruncateSubstitutedTaylorPolynomials
theorem exercise_2_5_11_a (u : p082_l40 n f (g a)) (v : p082_l40 n g a) :
    p082_l40 n (f ∘ g) a ∧ p108_l19 (f ∘ g) n a =
      p108_l19 (p108_l19 f n (g a) ∘ p108_l19 g n a) n a := by
  have r : p108_l19 g n a a = g a := by simp [p108_l19]
  have w : p082_l40 n (p108_l19 f n (g a)) (p108_l19 g n a a) := by
    rw [r]; exact polynomialPoint ..
  refine ⟨composedPoint u v,?_⟩
  rw [(p108_l27 ..).1,(p108_l27 ..).1]
  funext x
  refine sum_congr rfl fun i hi => ?_
  have m := Nat.le_of_lt_succ (mem_range.mp hi)
  unfold jet
  rw [agreeChain (orderDown u m) (orderDown v m) (orderDown w m)
    (orderDown (polynomialPoint g n a) m)
    (fun j hj => ((p108_l27 ..).2.1 j (hj.trans m)).symm)
    (fun j hj => ((p108_l27 ..).2.1 j (hj.trans m)).symm)]

theorem constantDerivatives (a b : ℝ) (n : ℕ) :
    iteratedDeriv (n+1) (fun _ : ℝ => b) a = 0 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,show iteratedDeriv (n+1) (fun _ : ℝ => b) = fun _ => 0
      from funext ih]
    simp

theorem reciprocalOne (n : ℕ) : p108_l19 (fun x : ℝ => x⁻¹) n 1 =
    fun x => ∑ k ∈ range (n+1), (1-x)^k := by
  have d : ∀ k, jet (fun x : ℝ => x⁻¹) 1 k = (-1:ℝ)^k := by
    intro k
    have e := (logTower k zero_lt_one).1
    rw [iteratedDeriv_succ',deriv_log'] at e
    unfold jet
    change iteratedDeriv k Inv.inv (1:ℝ) / (k.factorial:ℝ) = _
    rw [e,one_pow,div_one,mul_div_cancel_right₀ _ (by positivity)]
  rw [(p108_l27 ..).1,show jet (fun x : ℝ => x⁻¹) 1 = fun k => (-1:ℝ)^k from funext d]
  funext x
  exact sum_congr rfl fun k _ => by rw [← mul_pow]; ring_nf

-- @119:14-19 ReciprocalSubstitutionWithConstant
theorem exercise_2_5_12_a_corrected (v : p082_l40 n g a) (p : g a = 1) :
    p108_l19 (fun x => (g x)⁻¹) n a =
    p108_l19 (fun x => ∑ k ∈ range (n+1), (1-p108_l19 g n a x)^k) n a := by
  have t : p082_l40 n (fun x : ℝ => x) (g a) :=
    pointOfTower (contDiff_nat_iff_iteratedDeriv.mp (show ContDiff ℝ (n : ℕ)
      (fun x : ℝ => x) from contDiff_id)).2
  have w := (exercise_2_5_11_a (f := fun x : ℝ => x⁻¹)
    (reciprocalPoint t (by simp [p])) v).2
  rw [p,reciprocalOne] at w
  exact w

abbrev TruncateSubstitutedTaylorPolynomials := @exercise_2_5_11_a
abbrev ReciprocalSubstitutionWithConstant := @exercise_2_5_12_a_corrected

end
end Trench.IntroductionToRealAnalysis.Chapter02

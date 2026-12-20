import Trench.IntroductionToRealAnalysis.Chapter02.ZeroCounts
import Trench.IntroductionToRealAnalysis.Chapter02.Stationary

/-! §2.5. Stripping a zero from the derivative produces a triangular
recursion for the weighted derivatives of the original factor. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Filter Topology
variable {n j : ℕ} {a x : ℝ} {f g h : ℝ → ℝ}

def weighted (a : ℝ) (g : ℝ → ℝ) (j : ℕ) (x : ℝ) :=
  (x-a)^j*iteratedDeriv j g x

def RegularFactor (n : ℕ) (a : ℝ) (f g : ℝ → ℝ) :=
  ContinuousAt g a ∧ g a ≠ 0 ∧ (∀ᶠ x in 𝓝[≠] a, p082_l40 n g x) ∧
    (∀ x, f x = g x*(x-a)^n) ∧
    ∀ j, 0 < j → j < n → Tendsto (weighted a g j) (𝓝[≠] a) (𝓝 0)

theorem displacementPoint (n k : ℕ) (a x : ℝ) : p082_l40 n (fun y => (y-a)^k) x :=
  pointOfTower (contDiff_nat_iff_iteratedDeriv.mp
    (show ContDiff ℝ (n : ℕ) (fun y : ℝ => (y-a)^k) by fun_prop)).2

theorem quotientOrder (e : ∀ y, f y = g y*(y-a)^n)
    (d : ∀ᶠ y in 𝓝[≠] a, p082_l40 n f y) : ∀ᶠ y in 𝓝[≠] a, p082_l40 n g y := by
  filter_upwards [d,self_mem_nhdsWithin] with y u (v : y ≠ a)
  have r := reciprocalPoint (displacementPoint n n a y) (pow_ne_zero _ (sub_ne_zero.mpr v))
  refine orderCongr ?_ (productJet u r).1
  filter_upwards [isOpen_ne.mem_nhds v] with z (hz : z ≠ a)
  simp only [Pi.mul_apply,e z]; field_simp [sub_ne_zero.mpr hz]

theorem rotateFactor (d : ∀ᶠ x in 𝓝[≠] a, p082_l40 (n+1) g x)
    (e : ∀ x, f x = g x*(x-a)^(n+1)) (u : ∀ x, deriv f x = h x*(x-a)^n)
    (j : ℕ) (hj : j ≤ n) :
    weighted a h j =ᶠ[𝓝[≠] a] fun x =>
      ((n:ℝ)+1+j)*weighted a g j x + weighted a g (j+1) x := by
  have r (k : ℕ) (hk : k ≤ n) :
      iteratedDeriv k h =ᶠ[𝓝[≠] a] fun x =>
        ((n:ℝ)+1+k)*iteratedDeriv k g x+(x-a)*iteratedDeriv (k+1) g x := by
    induction k with
    | zero =>
      filter_upwards [d,self_mem_nhdsWithin] with y w (p : y ≠ a)
      have v := ((pointFirst w).hasDerivAt.fun_mul
        (((hasDerivAt_id' y).sub_const a).pow (n+1))).deriv
      simp only [Pi.pow_apply] at v
      rw [← show f = fun x => g x*(x-a)^(n+1) from funext e,u] at v
      simp only [iteratedDeriv_zero,iteratedDeriv_one,Nat.cast_zero]
      apply mul_right_cancel₀ (pow_ne_zero n (sub_ne_zero.mpr p))
      rw [v,pow_succ,Nat.add_sub_cancel]; push_cast; simp only [iteratedDeriv_one]; ring
    | succ k ih =>
      filter_upwards [d,eventually_nhdsNE_eventually_nhds_iff.mpr (ih (by omega))] with y w m
      have r := (orderDown w (show k+1 ≤ n+1 by omega)).2.hasDerivAt
      have t := (orderDown w (show k+1+1 ≤ n+1 by omega)).2.hasDerivAt
      have v := ((r.const_mul ((n:ℝ)+1+k)).fun_add
        (((hasDerivAt_id' y).sub_const a).fun_mul t)).congr_of_eventuallyEq m
      rw [iteratedDeriv_succ,v.deriv,iteratedDeriv_succ (n := k+1),iteratedDeriv_succ]
      push_cast; ring
  filter_upwards [r j hj] with x hx
  unfold weighted; rw [hx,pow_succ]; ring

theorem liftOrder (d : ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ f x)
    (t : ∀ᶠ x in 𝓝 a, p082_l40 n (deriv f) x) : ∀ᶠ x in 𝓝 a, p082_l40 (n+1) f x := by
  induction n with
  | zero => exact d.mono fun _ e => ⟨Eventually.of_forall fun _ => trivial,by simpa using e⟩
  | succ k ih =>
    have w := ih (t.mono fun _ e => e.1.self_of_nhds)
    exact ((eventually_eventually_nhds.mpr w).and t).mono fun _ p =>
      ⟨p.1,by simpa only [iteratedDeriv_succ'] using p.2.2⟩

theorem factorOfZero (v : p117_l29 (n+1) f a) :
    ∃ g, RegularFactor (n+1) a f g ∧ g a = jet f a (n+1) := by
  induction n generalizing f with
  | zero =>
    have z : p117_l07 f a := ⟨v.2.1.mono fun _ d => pointFirst d,
      by simpa using v.2.2.1 0 (by decide),by simpa using v.2.2.2⟩
    obtain ⟨g,c,p,d,e⟩ := exercise_2_5_5_a.mp z
    have w : HasDerivAt f (g a) a := by
      rw [hasDerivAt_iff_tendsto_slope]
      refine (continuousAt_iff_punctured_nhds.mp c).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ a)
      rw [slope_def_field,z.2.1,e,sub_zero,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx)]
    exact ⟨g,⟨c,p,d.mono fun _ r => ⟨Eventually.of_forall fun _ => trivial,by simpa using r⟩,
      by simpa using e,fun j hj k => by omega⟩,by simp [jet,w.deriv]⟩
  | succ n ih =>
    have w : p117_l29 (n+1) (deriv f) a := ⟨by omega,v.2.1.mono fun _ t => pointShift t,
      fun j hj => by simpa only [iteratedDeriv_succ'] using v.2.2.1 (j+1) (by omega),
      by simpa only [iteratedDeriv_succ'] using v.2.2.2⟩
    obtain ⟨h,hu,he⟩ := ih w
    obtain ⟨g,c,p,e⟩ := leadingFactor v.2.1.self_of_nhds (fun k _ hk => v.2.2.1 k hk)
    have z : f a = 0 := by simpa using v.2.2.1 0 (by omega)
    simp only [z,sub_zero] at e
    have d := quotientOrder e (v.2.1.filter_mono nhdsWithin_le_nhds)
    have t := rotateFactor d e hu.2.2.2.1
    refine ⟨g,⟨c,by rw [p]; exact div_ne_zero v.2.2.2 (by positivity),d,e,?_⟩,p⟩
    intro j hj k
    induction j with
    | zero => omega
    | succ j ih' =>
      have r := (t j (by omega)).mono fun x hx =>
        show weighted a h j x - (((n+1:ℕ):ℝ)+1+j)*weighted a g j x =
          weighted a g (j+1) x by linarith
      cases j with
      | zero =>
        have eq : h a = (((n+1:ℕ):ℝ)+1+0)*g a := by
          rw [he,p,jet,jet,iteratedDeriv_succ' (n := n+1),Nat.factorial_succ (n+1)]
          push_cast; field_simp; ring
        have l := (continuousAt_iff_punctured_nhds.mp hu.1).sub
          ((continuousAt_iff_punctured_nhds.mp c).const_mul (((n+1:ℕ):ℝ)+1+0))
        rw [eq,sub_self] at l
        exact l.congr' (by filter_upwards [r] with x hx; simpa [weighted] using hx)
      | succ j =>
        have l := (hu.2.2.2.2 (j+1) (by omega) (by omega)).sub
          ((ih' (by omega) (by omega)).const_mul (((n+1:ℕ):ℝ)+1+↑(j+1)))
        rw [mul_zero,sub_zero] at l
        exact l.congr' r

theorem zeroOfFactor (v : RegularFactor (n+1) a f g) : p117_l29 (n+1) f a := by
  induction n generalizing f g with
  | zero =>
    have u : p117_l07 f a := exercise_2_5_5_a.mpr
      ⟨g,v.1,v.2.1,v.2.2.1.mono fun _ e => pointFirst e,by simpa using v.2.2.2.1⟩
    exact ⟨one_pos,u.1.mono fun _ d => ⟨Eventually.of_forall fun _ => trivial,by simpa using d⟩,
      (fun j hj => by
        obtain rfl : j = 0 := by omega
        simpa using u.2.1),by simpa using u.2.2⟩
  | succ n ih =>
    obtain ⟨c,p,d,e,w⟩ := v
    have z : f a = 0 := by simp [e]
    have r : HasDerivAt f 0 a := by
      have u := (continuousAt_iff_punctured_nhds.mp c).mul (((approach a).sub_const a).pow (n+1))
      simp only [sub_self,zero_pow (Nat.succ_ne_zero _),mul_zero] at u
      refine hasDerivAt_iff_tendsto_slope.mpr (u.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ a)
      rw [slope_def_field,z,e,sub_zero,pow_succ _ (n+1),← mul_assoc,
        mul_div_cancel_right₀ _ (sub_ne_zero.mpr hy)]
    have fd : ∀ᶠ y in 𝓝[≠] a, p082_l40 (n+2) f y := by
      rw [show f = g * (fun y => (y-a)^(n+2)) from funext e]
      exact d.mono fun _ u => (productJet u (displacementPoint ..)).1
    let b : ℝ := ((n+1:ℕ):ℝ)+1
    let h := fun y => if y = a then b*g a else deriv f y/(y-a)^(n+1)
    have he (y) : deriv f y = h y*(y-a)^(n+1) := by
      by_cases hy : y = a
      · simp [hy,r.deriv]
      · simp [h,hy,div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hy))]
    have s := rotateFactor d e he
    have hc : ContinuousAt h a := by
      have l := ((continuousAt_iff_punctured_nhds.mp c).const_mul b).add (w 1 (by omega) (by omega))
      rw [add_zero] at l
      refine continuousAt_iff_punctured_nhds.mpr ?_
      rw [show h a = b*g a by simp [h]]
      exact l.congr' (by filter_upwards [(s 0 (by omega)).symm] with x hx; simpa [weighted,b] using hx)
    have hu : RegularFactor (n+1) a (deriv f) h := by
      refine ⟨hc,by simp [h,mul_ne_zero (show b ≠ 0 by unfold b; positivity) p],
        quotientOrder he (fd.mono fun _ t => pointShift t),he,fun j hj k => ?_⟩
      have l := ((w j hj (by omega)).const_mul (b+j)).add (w (j+1) (by omega) (by omega))
      rw [mul_zero,zero_add] at l
      exact l.congr' (s j k.le).symm
    have hz := ih hu
    have df : ∀ᶠ y in 𝓝 a, DifferentiableAt ℝ f y := by
      rw [eventually_nhdsWithin_iff] at fd
      filter_upwards [fd] with y hy
      by_cases v : y = a
      · subst y; exact r.differentiableAt
      exact pointFirst (hy v)
    refine ⟨by omega,liftOrder df hz.2.1,?_,?_⟩
    · rintro (_|j) hj
      · simpa using z
      · rw [iteratedDeriv_succ']; exact hz.2.2.1 j (by omega)
    · rw [iteratedDeriv_succ']; exact hz.2.2.2

-- @117:29-39 MultiplicityByWeightedFactor
theorem exercise_2_5_7 : p117_l29 (n+1) f a ↔ ∃ g, RegularFactor (n+1) a f g := by
  constructor
  · intro v; obtain ⟨g,h,_⟩ := factorOfZero v; exact ⟨g,h⟩
  · rintro ⟨g,h⟩; exact zeroOfFactor h

-- @117:19-25 DoubleRootByWeightedSlope
theorem exercise_2_5_6_a : p117_l17 f a ↔ ∃ g : ℝ → ℝ,
    ContinuousAt g a ∧ g a ≠ 0 ∧ (∀ᶠ x in 𝓝[≠] a, p082_l40 2 g x) ∧
    (∀ x, f x = g x*(x-a)^2) ∧ Tendsto (fun x => (x-a)*deriv g x) (𝓝[≠] a) (𝓝 0) := by
  have e : p117_l17 f a ↔ p117_l29 2 f a := by
    simp [p117_l17,p117_l29,show (2:ℕ) = Nat.succ (Nat.succ 0) from rfl, Nat.forall_lt_succ_right, Nat.le_one_iff_eq_zero_or_eq_one, or_imp, forall_and,and_assoc]
  rw [e,exercise_2_5_7]
  refine exists_congr fun g => ?_
  simp only [RegularFactor,and_congr_right_iff]
  intro _ _ _ _
  constructor
  · intro h; have w := h 1 (by decide) (by decide); unfold weighted at w; simpa using w
  intro h j p q
  obtain rfl : j = 1 := by omega
  unfold weighted; simpa using h

abbrev MultiplicityByWeightedFactor := @exercise_2_5_7
abbrev DoubleRootByWeightedSlope := @exercise_2_5_6_a

end
end Trench.IntroductionToRealAnalysis.Chapter02

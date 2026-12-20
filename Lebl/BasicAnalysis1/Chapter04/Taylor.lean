import Lebl.BasicAnalysis1.Chapter04.SecantTransfer
import Mathlib.Analysis.Calculus.Taylor

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Real Chapter03
open scoped Topology
variable {I : Set ℝ} {f : ℝ → ℝ} {a b c x : ℝ} {n k : ℕ}

abbrev p171_l08 (k : ℕ) (f : ℝ → ℝ) (I : Set ℝ) := iteratedDerivWithin k f I
abbrev HigherDerivative := p171_l08

def p171_l12 (n : ℕ) (f : ℝ → ℝ) (I : Set ℝ) :=
  ∀ k < n, DifferentiableOn ℝ (iteratedDerivWithin k f I) I
abbrev TimesDifferentiable := p171_l12

theorem p171_l09 (n : ℕ) (f : ℝ → ℝ) (I : Set ℝ) :
    iteratedDerivWithin 0 f I = f ∧
    iteratedDerivWithin (n+1) f I = derivWithin (iteratedDerivWithin n f I) I :=
  ⟨iteratedDerivWithin_zero,iteratedDerivWithin_succ⟩
abbrev HigherOrderRecursion := p171_l09

theorem definition_4_3_1 (f : ℝ → ℝ) (n : ℕ) (I : Set ℝ) (c x : ℝ) :
    taylorWithinEval f n I c x =
      ∑ k ∈ Finset.range (n+1), iteratedDerivWithin k f I c / k.factorial * (x-c)^k := by
  rw [taylor_within_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_eq_mul,div_eq_mul_inv]
  ring
abbrev TaylorCoefficientFormula := definition_4_3_1

def p172_l19 (f : ℝ → ℝ) (n : ℕ) (I : Set ℝ) (c x : ℝ) :=
  f x - taylorWithinEval f n I c x
abbrev Remainder := p172_l19

theorem taylorStep (f : ℝ → ℝ) (n : ℕ) (I : Set ℝ) (c x : ℝ) :
    taylorWithinEval f (n+1) I c x = taylorWithinEval f n I c x +
      iteratedDerivWithin (n+1) f I c / (n+1).factorial * (x-c)^(n+1) := by
  rw [definition_4_3_1, Finset.sum_range_succ,definition_4_3_1]

theorem p172_l31 (f : ℝ → ℝ) (I : Set ℝ) (c : ℝ) (h : k ≤ n) :
    iteratedDeriv k (taylorWithinEval f n I c) c = iteratedDerivWithin k f I c := by
  induction k generalizing n f with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have d : deriv (taylorWithinEval f (n+1) I c) = taylorWithinEval (derivWithin f I) n I c :=
        funext fun x => (hasDerivAt_taylorWithinEval_succ (s := I) (x₀ := c) (x := x) f n).deriv
      rw [iteratedDeriv_succ',d,iteratedDerivWithin_succ']
      exact ih _ (by omega)
abbrev JetMatchesAllDerivatives := @p172_l31

theorem p172_l25 (hx : x ≠ c) (f : ℝ → ℝ) (n : ℕ) (I : Set ℝ) :
    ∃! M : ℝ, f x = taylorWithinEval f n I c x + M*(x-c)^(n+1) := by
  have ne := pow_ne_zero (n+1) (sub_ne_zero.mpr hx)
  refine ⟨Remainder f n I c x/(x-c)^(n+1),?_,fun M h => ?_⟩
  · dsimp only; rw [div_mul_cancel₀ _ ne]; unfold Remainder p172_l19; ring
  · rw [eq_div_iff ne]; unfold Remainder p172_l19; linarith
abbrev UniqueFittedCoefficient := @p172_l25

theorem p171_l50 (ord : I.OrdConnected) (cf : ContinuousOn f I)
    (df : DifferentiableOn ℝ f (interior I)) (hc : c ∈ I) (hx : x ∈ I \ {c}) :
    ∃ z, Between c x z ∧ f x = f c + derivWithin f I z * (x-c) := by
  have step {u v} (hu : u ∈ I) (hv : v ∈ I) (e : u < v) :
      ∃ z ∈ Ioo u v, f v-f u = derivWithin f I z*(v-u) := by
    apply theorem_4_2_4 e (cf.mono (ord.out hu hv))
    intro z hz
    have nh : I ∈ 𝓝 z := mem_of_superset (Icc_mem_nhds hz.1 hz.2) (ord.out hu hv)
    have zi := mem_interior_iff_mem_nhds.mpr nh
    have h := (df z zi).differentiableAt (isOpen_interior.mem_nhds zi)
    exact h.differentiableWithinAt.hasDerivWithinAt.hasDerivAt nh
  rcases (show x ≠ c from hx.2).lt_or_gt with h|h
  · obtain ⟨z,m,e⟩ := step hx.1 hc h
    exact ⟨z,.inr m,by linarith⟩
  · obtain ⟨z,m,e⟩ := step hc hx.1 h
    exact ⟨z,.inl m,by linarith⟩
abbrev OrderZeroTaylorMeanValue := @p171_l50

-- Cauchy's theorem lowers both the Taylor order and the power in the
-- denominator. No endpoint derivative of the highest order is needed.
theorem lowerRatio (n : ℕ) (ord : I.OrdConnected) (df : DifferentiableOn ℝ f I)
    (hc : c ∈ I) (hx : x ∈ I \ {c}) :
    ∃ z ∈ I \ {c}, Between c x z ∧
      Remainder (derivWithin f I) n I c z / (z-c)^(n+1) / ((n:ℝ)+2) =
        Remainder f (n+1) I c x / (x-c)^(n+2) := by
  let g := Remainder f (n+1) I c
  let G := Remainder (derivWithin f I) n I c
  let p := fun y => (y-c)^(n+2)
  let P := fun y => ((n:ℝ)+2)*(y-c)^(n+1)
  have dp (y : ℝ) : HasDerivAt p (P y) y := by
    simpa [p,P] using ((hasDerivAt_id' y).sub_const c).fun_pow (n+2)
  have dt (y : ℝ) := hasDerivAt_taylorWithinEval_succ (x := y) (x₀ := c) (s := I) f n
  have cg : ContinuousOn g I := df.continuousOn.sub
    (fun y _ => (dt y).continuousAt.continuousWithinAt)
  have step {u v} (hu : u ∈ I) (hv : v ∈ I) (lt : u < v) :
      ∃ z ∈ Ioo u v, (g v-g u)*P z = G z*(p v-p u) := by
    refine theorem_4_2_5 lt (cg.mono (ord.out hu hv)) ?_
      (fun y _ => (dp y).continuousAt.continuousWithinAt) (fun y _ => dp y)
    intro y m
    have nh : I ∈ 𝓝 y := mem_of_superset (Icc_mem_nhds m.1 m.2) (ord.out hu hv)
    exact ((df y (mem_of_mem_nhds nh)).hasDerivWithinAt.hasDerivAt nh).sub (dt y)
  have gc : g c = 0 := by simp [g,Remainder,p172_l19]
  have pc : p c = 0 := by simp [p]
  have aux : ∃ z, Between c x z ∧ g x*P z = G z*p x := by
    rcases (show x ≠ c from hx.2).lt_or_gt with h|h
    · obtain ⟨z,m,e⟩ := step hx.1 hc h
      exact ⟨z,.inr m,by simpa [gc,pc] using e⟩
    · obtain ⟨z,m,e⟩ := step hc hx.1 h
      exact ⟨z,.inl m,by simpa [gc,pc] using e⟩
  obtain ⟨z,m,e⟩ := aux
  refine ⟨z,⟨m.inside ord hc hx.1,m.ne⟩,m,?_⟩
  change G z / (z-c)^(n+1) / ((n:ℝ)+2) = g x / p x
  have nz := sub_ne_zero.mpr m.ne
  have nx := sub_ne_zero.mpr (show x ≠ c from hx.2)
  rw [div_div, mul_comm ((z-c)^(n+1))]
  exact (div_eq_div_iff (show P z ≠ 0 by unfold P; positivity)
    (show p x ≠ 0 by unfold p; positivity)).mpr e.symm

theorem shiftD (h : TimesDifferentiable (n+1) f I) :
    TimesDifferentiable n (derivWithin f I) I := by
  intro k hk
  rw [← iteratedDerivWithin_succ']
  exact h _ (Nat.succ_lt_succ hk)

theorem firstD (h : TimesDifferentiable (n+1) f I) : DifferentiableOn ℝ f I := by
  simpa using h 0 (Nat.succ_pos _)

theorem lagrange (ord : I.OrdConnected) (d : TimesDifferentiable n f I)
    (cn : ContinuousOn (iteratedDerivWithin n f I) I)
    (dn : DifferentiableOn ℝ (iteratedDerivWithin n f I) (interior I))
    (hc : c ∈ I) (hx : x ∈ I \ {c}) :
    ∃ z, Between c x z ∧ Remainder f n I c x / (x-c)^(n+1) =
      iteratedDerivWithin (n+1) f I z / (n+1).factorial := by
  induction n generalizing f x with
  | zero =>
    simp only [iteratedDerivWithin_zero] at cn dn
    obtain ⟨z,m,e⟩ := p171_l50 ord cn dn hc hx
    refine ⟨z,m,?_⟩
    simp [Remainder,p172_l19,e,sub_ne_zero.mpr (show x ≠ c from hx.2)]
  | succ n ih =>
    obtain ⟨y,hy,m,e⟩ := lowerRatio n ord (firstD d) hc hx
    rw [iteratedDerivWithin_succ'] at cn dn
    obtain ⟨z,hz,t⟩ := ih (shiftD d) cn dn hy
    refine ⟨z,?_,?_⟩
    · unfold Between at m hz ⊢
      simp only [mem_Ioo] at m hz ⊢
      grind
    · rw [← e,t, iteratedDerivWithin_succ' (n := n+1), Nat.factorial_succ (n+1)]
      push_cast
      field_simp
      ring

theorem theorem_4_3_2 (ab : a < b) (hf : ContDiffOn ℝ n f (Icc a b))
    (hn : DifferentiableOn ℝ (iteratedDerivWithin n f (Icc a b)) (Ioo a b))
    (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) (ne : x ≠ c) :
    ∃ z, Between c x z ∧ f x = taylorWithinEval f n (Icc a b) c x +
      iteratedDerivWithin (n+1) f (Icc a b) z / (n+1).factorial * (x-c)^(n+1) := by
  obtain ⟨cn,d⟩ := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
    (uniqueDiffOn_Icc ab)).mp hf
  obtain ⟨z,m,e⟩ := lagrange ordConnected_Icc d (cn n le_rfl)
    (by rwa [interior_Icc]) hc (show x ∈ Icc a b \ {c} from ⟨hx,ne⟩)
  have h := (div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr ne))).mp e
  unfold Remainder p172_l19 at h
  exact ⟨z,m,by linarith⟩
abbrev TaylorLagrangeInBothDirections := @theorem_4_3_2

end Lebl.BasicAnalysis1.Chapter04

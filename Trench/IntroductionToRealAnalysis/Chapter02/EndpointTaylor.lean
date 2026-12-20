import Trench.IntroductionToRealAnalysis.Chapter02.Taylor

/-! §2.5. A tower on the open segment with continuous traces only at the base.
The value of the function, but not of its derivatives, is needed at the far end. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Filter Topology
variable {n : ℕ} {a b x : ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

def partialJet (F : ℕ → ℝ → ℝ) (n : ℕ) (a x : ℝ) :=
  p107_l35 (fun j => F j a / (j.factorial:ℝ)) n a x

theorem partialJetZero : partialJet F n a a = F 0 a := by
  simp [partialJet,p107_l35,Finset.sum_range_succ']

theorem partialJetShift (F : ℕ → ℝ → ℝ) (n : ℕ) (a x : ℝ) :
    HasDerivAt (partialJet F (n+1) a) (partialJet (fun k => F (k+1)) n a x) x := by
  have eq : partialJet F (n+1) a = fun y =>
      (∑ j ∈ Finset.range (n+1), F (j+1) a / ((j+1).factorial:ℝ)*(y-a)^(j+1)) + F 0 a := by
    funext y
    unfold partialJet p107_l35
    rw [Finset.sum_range_succ']; simp
  rw [eq]
  have t (j : ℕ) (_ : j ∈ Finset.range (n+1)) :
      HasDerivAt (fun y => F (j+1) a / ((j+1).factorial:ℝ)*(y-a)^(j+1))
        (F (j+1) a / (j.factorial:ℝ)*(x-a)^j) x := by
    apply ((((hasDerivAt_id' x).sub_const a).pow (j+1)).const_mul _).congr_deriv
    rw [Nat.factorial_succ]
    push_cast
    field_simp <;> ring
  exact (HasDerivAt.fun_sum t).add_const _

theorem partialJetDerivative (k : ℕ) (h : k ≤ n) :
    iteratedDeriv k (partialJet F n a) a = F k a := by
  induction k generalizing n F with
  | zero => rw [iteratedDeriv_zero,partialJetZero]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have e : deriv (partialJet F (n+1) a) = partialJet (fun j => F (j+1)) n a :=
        funext fun x => (partialJetShift F n a x).deriv
      rw [iteratedDeriv_succ',e]
      exact ih (Nat.le_of_succ_le_succ h)

-- @108:28-37 RecoverCenteredPolynomialCoefficients
theorem p108_l28 (u : ℕ → ℝ) (k : ℕ) (h : k ≤ n) :
    iteratedDeriv k (p107_l35 u n a) a = (k.factorial:ℝ)*u k := by
  let G := fun (j : ℕ) (_ : ℝ) => (j.factorial:ℝ)*u j
  have e : p107_l35 u n a = partialJet G n a := by
    unfold partialJet G
    have r : (fun j : ℕ => (j.factorial:ℝ)*u j/(j.factorial:ℝ)) = u := by
      funext j
      field_simp
    rw [r]
  rw [e]
  exact partialJetDerivative (F := G) k h

theorem bothRolle {u v : ℝ → ℝ} (ne : a ≠ b) (c : ContinuousOn u (uIcc a b))
    (d : ∀ x ∈ uIoo a b, HasDerivAt u (v x) x) (e : u a = u b) :
    ∃ y ∈ uIoo a b, v y = 0 := by
  rcases ne.lt_or_gt with h|h
  · rw [uIcc_of_le h.le] at c
    rw [uIoo_of_lt h] at d ⊢
    exact theorem_2_3_8 h c d e
  · rw [uIcc_of_ge h.le] at c
    rw [uIoo_of_gt h] at d ⊢
    exact theorem_2_3_8 h c d e.symm

theorem fittedJet (ne : a ≠ b) (c : ContinuousOn (F 0) (uIcc a b))
    (t : ∀ k ≤ n, ContinuousWithinAt (F k) (uIcc a b) a)
    (d : ∀ k ≤ n, ∀ x ∈ uIoo a b, HasDerivAt (F k) (F (k+1) x) x)
    (K : ℝ) (e : F 0 b - partialJet F n a b = K / ((n+1).factorial:ℝ) * (b-a)^(n+1)) :
    ∃ z ∈ uIoo a b, F (n+1) z = K := by
  induction n generalizing F b with
  | zero =>
    let u := fun y => F 0 y-K*(y-a)
    have q : u a = u b := by
      simp [partialJet,p107_l35] at e
      unfold u; linarith
    obtain ⟨y,m,w⟩ := bothRolle (v := fun y => F 1 y-K) ne
      (show ContinuousOn u (uIcc a b) from c.sub (continuousOn_const.mul
        (continuousOn_id.sub continuousOn_const)))
      (fun y hy => by simpa using! (d 0 le_rfl y hy).fun_sub (((hasDerivAt_id' y).sub_const a).const_mul K)) q
    exact ⟨y,m,sub_eq_zero.mp w⟩
  | succ n ih =>
    let G := fun j => F (j+1)
    let u := fun y => F 0 y - partialJet F (n+1) a y -
      K/((n+1+1).factorial:ℝ)*(y-a)^(n+1+1)
    let v := fun y => G 0 y - partialJet G n a y -
      K/((n+1).factorial:ℝ)*(y-a)^(n+1)
    have uc : ContinuousOn u (uIcc a b) :=
      (c.sub (fun y _ => (partialJetShift F n a y).continuousAt.continuousWithinAt)).sub
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow _))
    have ud (y : ℝ) (hy : y ∈ uIoo a b) : HasDerivAt u (v y) y := by
      refine ((d 0 (by omega) y hy).fun_sub (partialJetShift F n a y)).fun_sub ?_
      apply ((((hasDerivAt_id' y).sub_const a).pow (n+1+1)).const_mul _).congr_deriv
      rw [Nat.factorial_succ (n+1)]
      push_cast
      field_simp <;> ring
    have ue : u a = u b := by simp [u,partialJetZero,e]
    obtain ⟨y,hy,q⟩ := bothRolle ne uc ud ue
    have ay : a ≠ y := fun w => left_notMem_uIoo (w.symm ▸ hy)
    have sub : uIcc a y ⊆ uIcc a b := uIcc_subset_uIcc_left (uIoo_subset_uIcc_self hy)
    have inner : uIoo a y ⊆ uIoo a b :=
      uIoo_subset_Ioo left_mem_uIcc (uIoo_subset_uIcc_self hy)
    have gc : ContinuousOn (G 0) (uIcc a y) := by
      intro x hx
      by_cases p : x = a
      · subst x; exact (t 1 (by omega)).mono sub
      have w : x ∈ uIoo a b := by
        rw [uIoo_eq_union] at hy ⊢
        rcases hy with h|h
        · rw [uIcc_of_le h.1.le] at hx
          exact Or.inl ⟨lt_of_le_of_ne hx.1 (Ne.symm p),hx.2.trans_lt h.2⟩
        · rw [uIcc_of_ge h.2.le] at hx
          exact Or.inr ⟨h.1.trans_le hx.1,lt_of_le_of_ne hx.2 p⟩
      exact (d 1 (by omega) x w).continuousAt.continuousWithinAt
    obtain ⟨z,m,k⟩ := ih (F := G) ay gc (fun i hi => (t (i+1) (by omega)).mono sub)
      (fun i hi x hx => d (i+1) (by omega) x (inner hx)) (sub_eq_zero.mp q)
    exact ⟨z,inner m,k⟩

-- @115:7-116:17 ExtendedMeanValueAtEitherEndpoint
theorem theorem_2_5_5 (ne : a ≠ b) (c : ContinuousOn (F 0) (uIcc a b))
    (t : ∀ k ≤ n, ContinuousWithinAt (F k) (uIcc a b) a)
    (d : ∀ k ≤ n, ∀ x ∈ uIoo a b, HasDerivAt (F k) (F (k+1) x) x) :
    ∃ z ∈ uIoo a b, F 0 b - partialJet F n a b =
      F (n+1) z / ((n+1).factorial:ℝ) * (b-a)^(n+1) := by
  let K := (F 0 b - partialJet F n a b)*((n+1).factorial:ℝ)/(b-a)^(n+1)
  have h : F 0 b - partialJet F n a b = K/((n+1).factorial:ℝ)*(b-a)^(n+1) := by
    unfold K; field_simp [sub_ne_zero.mpr ne.symm]
  obtain ⟨z,m,e⟩ := fittedJet ne c t d K h
  exact ⟨z,m,by rwa [e]⟩

-- @121:61-62 EndpointSpecialization
theorem exercise_2_5_24 (ne : a ≠ b)
    (d : ∀ k ≤ n, ∀ x ∈ uIcc a b, DifferentiableAt ℝ (iteratedDeriv k f) x) :
    ∃ z ∈ uIoo a b, f b-p108_l19 f n a b =
      iteratedDeriv (n+1) f z / ((n+1).factorial:ℝ) * (b-a)^(n+1) := by
  have t := theorem_2_5_5 (n := n) (F := fun k => iteratedDeriv k f) ne
    (fun x hx => (d 0 (by omega) x hx).continuousAt.continuousWithinAt)
    (fun k hk => (d k hk a left_mem_uIcc).continuousAt.continuousWithinAt)
    (fun k hk x hx => by
      rw [iteratedDeriv_succ]
      exact (d k hk x (uIoo_subset_uIcc_self hx)).hasDerivAt)
  simpa only [iteratedDeriv_zero,partialJet,(p108_l27 f n a).1,jet] using! t

-- @113:3-11 TaylorWithIntermediatePoint
theorem theorem_2_5_4 (ne : a ≠ b) (d : ∀ x ∈ uIcc a b, p082_l40 (n+1) f x) :
    ∃ z ∈ uIoo a b, f b-p108_l19 f n a b =
      iteratedDeriv (n+1) f z / ((n+1).factorial:ℝ) * (b-a)^(n+1) := by
  apply exercise_2_5_24 ne
  intro k hk x hx
  have u := d x hx
  clear d
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk; exact u.2
  | succ n ih =>
    rcases hk.eq_or_lt with e|e
    · subst k; exact u.2
    · exact ih (Nat.le_of_lt_succ e) u.1.self_of_nhds

abbrev RecoverCenteredPolynomialCoefficients := @p108_l28
abbrev ExtendedMeanValueAtEitherEndpoint := @theorem_2_5_5
abbrev EndpointSpecialization := @exercise_2_5_24
abbrev TaylorWithIntermediatePoint := @theorem_2_5_4

end
end Trench.IntroductionToRealAnalysis.Chapter02

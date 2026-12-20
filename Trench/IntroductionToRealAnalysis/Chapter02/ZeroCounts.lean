import Trench.IntroductionToRealAnalysis.Chapter02.Corners
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! §§2.3, 2.5. Keep track of the least old root when adding a Rolle point.
The new point lies strictly before every root already counted. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Filter Topology Polynomial
variable {S : Set ℝ} {f : ℝ → ℝ} {n k : ℕ} {a b x : ℝ}

theorem restrictZeros {T : Set ℝ} (h : p096_l19 f S n) (s : S ⊆ T) :
    p096_l19 f T n := by
  obtain ⟨t,m,r,p⟩ := h
  exact ⟨t,m,r,fun y hy => ⟨s (p y hy).1,(p y hy).2⟩⟩

theorem prependZeros (h : p096_l19 f (S ∩ Ioi x) n) (s : x ∈ S)
    (d : ∀ j < k, p082_l40 j f x ∧ iteratedDeriv j f x = 0) :
    p096_l19 f S (k+n) := by
  classical
  by_cases p : k = 0
  · rw [p,zero_add]; exact restrictZeros h inter_subset_left
  obtain ⟨t,m,r,q⟩ := h
  have e (y) (hy : y ∈ t) : y ≠ x := (show x < y from (q y hy).1.2).ne'
  have u : x ∉ t := fun v => e x v rfl
  refine ⟨insert x t,Function.update m x k,?_,?_⟩
  · rw [Finset.sum_insert u,Function.update_self,← r]
    exact congrArg (k+·) (Finset.sum_congr rfl fun y hy => Function.update_of_ne (e y hy) ..)
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl|ht
    · rw [Function.update_self]; exact ⟨s,Nat.pos_of_ne_zero p,d⟩
    · rw [Function.update_of_ne (e y ht)]; exact ⟨(q y ht).1.1,(q y ht).2⟩

theorem noZerosRequired (f : ℝ → ℝ) (S : Set ℝ) : p096_l19 f S 0 :=
  ⟨∅,fun _ => 0,by simp,by simp⟩

theorem rollePack (i : S.OrdConnected) (u : DifferentiableOn ℝ f S)
    (s : Finset ℝ) (m : ℝ → ℕ)
    (p : ∀ x ∈ s, x ∈ S ∧ 0 < m x ∧ ∀ j < m x, p082_l40 j f x ∧ iteratedDeriv j f x = 0) :
    p096_l19 (deriv f) (S ∩ {z | ∀ x ∈ s, (∀ y ∈ s, x ≤ y) → x ≤ z})
      ((∑ x ∈ s, m x)-1) := by
  classical
  induction s using Finset.induction_on_min with
  | empty => simpa using noZerosRequired (deriv f) S
  | insert x t l ih =>
    have h := p x (Finset.mem_insert_self ..)
    have q (y) (hy : y ∈ t) := p y (Finset.mem_insert_of_mem hy)
    have z : x ∉ t := fun hx => (l x hx).false
    have posx := h.2.1
    rw [Finset.sum_insert z,show m x + ∑ a ∈ t, m a - 1 = m x - 1 + ∑ a ∈ t, m a by omega]
    refine prependZeros (x := x) ?_ ⟨h.1,fun _ _ e => e x (Finset.mem_insert_self ..)⟩ ?_
    · rcases t.eq_empty_or_nonempty with rfl|ht
      · rw [Finset.sum_empty]; exact noZerosRequired ..
      let y := t.min' ht
      have hy : y ∈ t := t.min'_mem ht
      have xy := l y hy
      have sub := i.out h.1 (q y hy).1
      have e : f x = f y := by
        simpa using (h.2.2 0 h.2.1).2.trans ((q y hy).2.2 0 (q y hy).2.1).2.symm
      obtain ⟨c,hc,w⟩ := theorem_2_3_8 xy
        (u.continuousOn.mono sub)
        (fun a ha => ((u a (sub (Ioo_subset_Icc_self ha))).differentiableAt
          (mem_of_superset (Icc_mem_nhds ha.1 ha.2) sub)).hasDerivAt) e
      have pos : 0 < ∑ a ∈ t, m a := Finset.sum_pos (fun a ha => (q a ha).2.1) ht
      rw [← Nat.sub_add_cancel pos,add_comm _ 1]
      refine prependZeros (x := c) (restrictZeros (ih q) ?_)
        ⟨⟨sub (Ioo_subset_Icc_self hc),fun _ _ e =>
          (e x (Finset.mem_insert_self ..)).trans hc.1.le⟩,hc.1⟩ ?_
      · rintro a ⟨ha,r⟩
        have ca := hc.2.trans_le (r y hy (fun _ v => t.min'_le _ v))
        exact ⟨⟨⟨ha,fun _ _ e => (e x (Finset.mem_insert_self ..)).trans
          (hc.1.trans ca).le⟩,hc.1.trans ca⟩,ca⟩
      · intro j hj; obtain rfl : j = 0 := by omega
        exact ⟨trivial,by simpa using w⟩
    · intro j hj
      obtain ⟨w,r⟩ := h.2.2 (j+1) (by omega)
      exact ⟨pointShift w,by simpa only [iteratedDeriv_succ'] using r⟩

-- @96:24-26 RolleWithMultiplicity
theorem exercise_2_3_21 (i : S.OrdConnected) (d : DifferentiableOn ℝ f S)
    (h : p096_l19 f S n) : p096_l19 (deriv f) S (n-1) := by
  obtain ⟨s,m,rfl,p⟩ := h
  exact restrictZeros (rollePack i d s m p) inter_subset_left

theorem orderCongr {g : ℝ → ℝ} (e : g =ᶠ[𝓝 x] f) (o : p082_l40 n f x) :
    p082_l40 n g x := by
  induction n generalizing x with
  | zero => trivial
  | succ j ih =>
    exact ⟨(e.eventuallyEq_nhds.and o.1).mono fun _ l => ih l.1 l.2,
      o.2.congr_of_eventuallyEq (e.eventuallyEq_nhds.mono fun _ l => l.iteratedDeriv_eq j)⟩

theorem repeatedRolle {F : ℕ → ℝ → ℝ}
    (d : ∀ k < n, ∀ y ∈ Ioo a b, HasDerivAt (F k) (F (k+1) y) y)
    (s : Finset ℝ) (q : s.card = n+1) (h : ∀ y ∈ s, y ∈ Ioo a b ∧ F 0 y = 0) :
    ∃ y ∈ Ioo a b, F n y = 0 := by
  classical
  have step (k : ℕ) (r : k ≤ n) : p096_l19 (F k) (Ioo a b) (n+1-k) := by
    induction k with
    | zero =>
      refine ⟨s,fun _ => 1,by simp [q],fun y hy => ⟨(h y hy).1,one_pos,?_⟩⟩
      intro j hj; change j < 1 at hj; obtain rfl : j = 0 := by omega
      exact ⟨trivial,by simpa using (h y hy).2⟩
    | succ k ih =>
      have t := exercise_2_3_21 ordConnected_Ioo
        (fun y hy => (d k r y hy).differentiableAt.differentiableWithinAt) (ih (by omega))
      rw [← Nat.sub_sub]
      obtain ⟨u,m,p,v⟩ := t
      refine ⟨u,m,p,fun y hy => ⟨(v y hy).1,(v y hy).2.1,?_⟩⟩
      intro j hj
      have e : F (k+1) =ᶠ[𝓝 y] deriv (F k) :=
        eventuallyEq_of_mem (isOpen_Ioo.mem_nhds (v y hy).1) fun z hz => (d k r z hz).deriv.symm
      obtain ⟨o,w⟩ := (v y hy).2.2 j hj
      exact ⟨orderCongr e o,(e.iteratedDeriv_eq j).trans w⟩
  obtain ⟨u,m,p,v⟩ := step n le_rfl
  obtain ⟨y,hy⟩ := Finset.nonempty_iff_ne_empty.mpr (show u ≠ ∅ by
    intro e; simp [e] at p)
  exact ⟨y,(v y hy).1,by simpa using ((v y hy).2.2 0 (v y hy).2.1).2⟩

-- @121:49-60 InterpolationRemainderAtDistinctNodes
theorem exercise_2_5_23_corrected (d : ∀ y ∈ Ioo a b, p082_l40 (n+1) f y)
    (s : Finset ℝ) (q : s.card = n+1) (h : ∀ y ∈ s, y ∈ Ioo a b)
    (p : Polynomial ℝ) (u : p.natDegree ≤ n) (v : ∀ y ∈ s, p.eval y = f y)
    (r : x ∈ Ioo a b) :
    ∃ z ∈ Ioo a b, f x = p.eval x +
      iteratedDeriv (n+1) f z / ((n+1).factorial:ℝ) * ∏ y ∈ s, (x-y) := by
  classical
  by_cases e : x ∈ s
  · exact ⟨x,r,by rw [v x e,Finset.prod_eq_zero e (sub_self x),mul_zero,add_zero]⟩
  let P : Polynomial ℝ := ∏ y ∈ s, (X-C y)
  let K := (f x-p.eval x)/(P.eval x)
  have eval (z : ℝ) : P.eval z = ∏ y ∈ s, (z-y) := by simp [P,eval_prod]
  have pn : P.eval x ≠ 0 := by
    rw [eval]; exact Finset.prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr
      (by rintro rfl; exact e hy)
  have k : K*P.eval x = f x-p.eval x := div_mul_cancel₀ _ pn
  let F := fun j z => iteratedDeriv j f z - (derivative^[j] p).eval z -
    K*(derivative^[j] P).eval z
  have t (j : ℕ) (hj : j < n+1) (z : ℝ) (hz : z ∈ Ioo a b) :
      HasDerivAt (F j) (F (j+1) z) z := by
    unfold F; rw [iteratedDeriv_succ,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (((orderDown (d z hz) (Nat.succ_le_succ (Nat.le_of_lt_succ hj))).2.hasDerivAt).fun_sub
      ((derivative^[j] p).hasDerivAt z)).fun_sub (((derivative^[j] P).hasDerivAt z).const_mul K)
  obtain ⟨z,hz,w⟩ := repeatedRolle t (insert x s) (by rw [Finset.card_insert_of_notMem e,q])
    (fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl|m
      · exact ⟨r,by simpa [F] using sub_eq_zero.mpr k.symm⟩
      · exact ⟨h y m,by simp [F,v y m,eval,Finset.prod_eq_zero m (sub_self y)]⟩)
  have pz : derivative^[n+1] p = 0 := by
    by_cases a : p = 0
    · simp [a]
    exact iterate_derivative_eq_zero_of_degree_lt
      ((natDegree_lt_iff_degree_lt a).mp (Nat.lt_succ_of_le u))
  have top : derivative^[n+1] P = ((n+1).factorial : Polynomial ℝ) := by
    unfold P; rw [iterate_derivative_prod_X_sub_C q.ge,q]; simp
  simp only [F,pz,eval_zero,sub_zero,top,eval_natCast,sub_eq_zero] at w
  exact ⟨z,hz,by rw [w,mul_div_cancel_right₀ _ (by positivity),← eval,k]; ring⟩

abbrev RolleWithMultiplicity := @exercise_2_3_21
abbrev InterpolationRemainderAtDistinctNodes := @exercise_2_5_23_corrected

end
end Trench.IntroductionToRealAnalysis.Chapter02

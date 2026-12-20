import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Zorich.MathematicalAnalysis1.Chapter05.TaylorProblems
import Mathlib.Algebra.QuadraticDiscriminant

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Set Real Filter Topology
variable {a b x y M N : ℝ} {i k n : ℕ} {f g w : ℝ → ℝ} {S : Set ℝ}

private theorem lowerRate (f : ℝ → ℝ) (S : Set ℝ) (i : ℕ) {x} (hx : x ∈ S) :
    p251_l39 f S i ≤ |iteratedDeriv i f x| :=
  csInf_le ⟨0,by rintro _ ⟨_,_,rfl⟩; exact abs_nonneg _⟩ ⟨x,hx,rfl⟩

-- No assumption that either infimum is attained is needed.
theorem exercise_5_3_6_a {L R : Set ℝ} {μ : ℝ} (l : L.Nonempty) (r : R.Nonempty)
    (gap : ∀ x ∈ L, ∀ y ∈ R, x < y ∧ μ ≤ y-x ∧ Icc x y ⊆ S)
    (d : ∀ x ∈ S, DifferentiableAt ℝ (iteratedDeriv i f) x) :
    μ * p251_l39 f S (i+1) ≤ p251_l39 f L i + p251_l39 f R i := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (l.image _)
  rintro _ ⟨x,hx,rfl⟩
  rw [sub_le_iff_le_add,← sub_le_iff_le_add']
  apply le_csInf (r.image _)
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨lt,h,s⟩ := gap x hx y hy
  obtain ⟨t,p,e⟩ := theorem_5_3_1 (f := iteratedDeriv i f) lt
    (fun u hu => (d u (s hu)).continuousAt.continuousWithinAt)
    (fun u hu => (d u (s (Ioo_subset_Icc_self hu))).differentiableWithinAt)
  have nonneg : 0 ≤ p251_l39 f S (i+1) := by
    unfold p251_l39
    apply le_csInf (Nonempty.image _ ⟨t,s (Ioo_subset_Icc_self p)⟩)
    rintro _ ⟨_,_,rfl⟩
    exact abs_nonneg _
  have m := mul_le_mul h (lowerRate f S (i+1) (s (Ioo_subset_Icc_self p)))
    nonneg (sub_nonneg.mpr lt.le)
  rw [iteratedDeriv_succ,mul_comm (y-x)] at m
  have u := abs_sub (iteratedDeriv i f y) (iteratedDeriv i f x)
  rw [e,abs_mul,abs_of_pos (sub_pos.mpr lt)] at u
  linarith

-- 251:49-56 For order i+1 retain length i/(2(i+1)) on each side.
-- The order-one case uses the mean-value theorem on inner endpoints
-- and passes to the full length by taking arbitrarily small margins.
theorem exercise_5_3_6_b (k : ℕ) (h : a < b)
    (d : ∀ i < k, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (iteratedDeriv i f) x)
    (bound : ∀ x ∈ Ioo a b, |f x| ≤ M) :
    p251_l39 f (Ioo a b) k * (b-a)^k ≤ 2^(k*(k+1)/2) * (k:ℝ)^k * M := by
  induction k generalizing a b with
  | zero =>
    obtain ⟨x,hx⟩ := exists_between h
    simpa using (lowerRate f (Ioo a b) 0 (x := x) hx).trans (by simpa using bound x hx)
  | succ i ih =>
    have step (u v : ℝ) (au : a < u) (uv : u ≤ v) (vb : v < b) :
        (v-u) * p251_l39 f (Ioo a b) (i+1) ≤
        p251_l39 f (Ioo a u) i + p251_l39 f (Ioo v b) i := by
      apply exercise_5_3_6_a (nonempty_Ioo.mpr au) (nonempty_Ioo.mpr vb) _
        (d i (Nat.lt_succ_self i))
      intro x hx y hy
      exact ⟨hx.2.trans (uv.trans_lt hy.1),by linarith [hx.2,hy.1],
        fun z hz => ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩⟩
    have m : 0 ≤ M := by
      obtain ⟨x,hx⟩ := exists_between h
      exact (abs_nonneg _).trans (bound x hx)
    by_cases z : i = 0
    · subst i
      norm_num
      by_contra! bad
      let P := p251_l39 f (Ioo a b) 1
      have lim : ContinuousAt (fun t : ℝ => (b-t-(a+t))*P) 0 := by fun_prop
      have evt := lim.eventually (lt_mem_nhds (show 2*M < (b-0-(a+0))*P by
        simpa [P,mul_comm] using bad))
      obtain ⟨t,⟨ht,lt⟩,gt⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 ((b-a)/2) from
        Ioo_mem_nhdsGT (by linarith))
        (evt.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
      have k := step (a+t) (b-t) (by linarith) (by linarith) (by linarith)
      have L := ih (a := a) (b := a+t) (by linarith) (by simp)
        (fun y hy => bound y ⟨hy.1,by linarith [hy.2]⟩)
      have R := ih (a := b-t) (b := b) (by linarith) (by simp)
        (fun y hy => bound y ⟨by linarith [hy.1],hy.2⟩)
      norm_num at L R
      unfold P at gt
      linarith
    have ip : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero z
    let t := (b-a)/(i+1:ℝ)
    let r := t*i/2
    have tp : 0 < t := div_pos (sub_pos.mpr h) (by positivity)
    have rp : 0 < r := by unfold r; positivity
    have D : b-a = t*(i+1:ℝ) := (div_mul_cancel₀ _ (by positivity : (i:ℝ)+1 ≠ 0)).symm
    have E : b-r-(a+r) = t := by unfold r; linarith
    have k := step (a+r) (b-r) (by linarith) (by linarith) (by linarith)
    rw [E] at k
    have H {l u : ℝ} (p : a ≤ l) (q : u ≤ b) (e : u-l = r) :
        p251_l39 f (Ioo l u) i * r^i ≤ 2^(i*(i+1)/2) * (i:ℝ)^i * M := by
      rw [← e]
      have sub : Ioo l u ⊆ Ioo a b := Ioo_subset_Ioo p q
      exact ih (by linarith) (fun j hj x hx => d j (Nat.lt_succ_of_lt hj) x (sub hx))
        (fun x hx => bound x (sub hx))
    have A := mul_le_mul_of_nonneg_right k (pow_nonneg rp.le i)
    rw [add_mul] at A
    have C := A.trans (add_le_add (H le_rfl (by linarith) (by ring))
      (H (by linarith) le_rfl (by ring)))
    have T : (i+1)*(i+1+1)/2 = i*(i+1)/2+(i+1) := by
      rw [show (i+1)*(i+1+1) = i*(i+1)+2*(i+1) by ring]; omega
    rw [T,pow_add,Nat.cast_succ,D]
    unfold r at C
    rw [div_pow,mul_pow t] at C
    field_simp at C
    rw [mul_pow t]
    have B := mul_le_mul_of_nonneg_right C
      (show 0 ≤ (i+1:ℝ)^(i+1) by positivity)
    ring_nf at B ⊢
    exact B

section Alternation

-- A large value between two smaller values, or values of the other
-- sign, forces opposite signs of the two adjacent secant slopes.
private theorem adjacentSlopes {u v z l r a b M : ℝ}
    (ma : 0 ≤ M) (h : M + 2*a < |v|) (p : 0 ≤ a)
    (L : |u| ≤ M ∨ u*v < 0) (R : |z| ≤ M ∨ v*z < 0)
    (dl : 0 < l) (dr : 0 < r) (hl : l ≤ 2) (hr : r ≤ 2)
    (e : v-u = b*l) {c : ℝ} (g : z-v = c*r) :
    a < |b| ∧ a < |c| ∧ b*c < 0 := by
  rcases lt_or_ge v 0 with w|w
  · rw [abs_of_neg w] at h
    have X : -M ≤ u := L.elim (fun t => (abs_le.mp t).1) (fun t =>
      by linarith [pos_of_mul_neg_left t w.le])
    have Y : -M ≤ z := R.elim (fun t => (abs_le.mp t).1) (fun t =>
      by linarith [pos_of_mul_neg_right t w.le])
    have A : b < -a := lt_of_mul_lt_mul_right (by nlinarith) dl.le
    have B : a < c := lt_of_mul_lt_mul_right (by nlinarith) dr.le
    exact ⟨by linarith [neg_le_abs b],B.trans_le (le_abs_self _),
      mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩
  rw [abs_of_nonneg w] at h
  have X : u ≤ M := L.elim (fun t => (abs_le.mp t).2) (fun t =>
    by linarith [neg_of_mul_neg_left t w])
  have Y : z ≤ M := R.elim (fun t => (abs_le.mp t).2) (fun t =>
    by linarith [neg_of_mul_neg_right t w])
  have A : a < b := lt_of_mul_lt_mul_right (by nlinarith) dl.le
  have B : c < -a := lt_of_mul_lt_mul_right (by nlinarith) dr.le
  exact ⟨A.trans_le (le_abs_self _),by linarith [neg_le_abs c],
    mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩

-- At each stage prescribe the desired size before selecting the
-- threshold for the preceding stage on the middle half-interval.
private theorem alternatingRates (n : ℕ) (hn : 0 < n) (a : ℝ) (pa : 0 < a)
    (qa : a ≤ 1) (R : ℝ) (pr : 0 ≤ R) :
    ∃ T : ℝ, ∀ f : ℝ → ℝ,
      (∀ i < n, ∀ x ∈ Ioo (-a) a, DifferentiableAt ℝ (iteratedDeriv i f) x) →
      (∀ x ∈ Ioo (-a) a, |f x| ≤ 1) → T < |deriv f 0| →
      ∃ z : ℕ → ℝ, (∀ i < n, z i ∈ Ioo (-a) a ∧ R < |iteratedDeriv n f (z i)|) ∧
        ∀ i, i+1 < n → z i < z (i+1) ∧
          iteratedDeriv n f (z i) * iteratedDeriv n f (z (i+1)) < 0 := by
  induction n generalizing a R with
  | zero => omega
  | succ n ih =>
    by_cases nz : n = 0
    · subst n
      refine ⟨R,fun f _ _ h => ⟨fun _ => 0,fun _ _ =>
        ⟨⟨neg_lt_zero.mpr pa,pa⟩,by simpa only [Nat.zero_add,iteratedDeriv_one] using h⟩,
        fun i hi => by omega⟩⟩
    let M := (2:ℝ)^(n*(n+1)/2)*(n:ℝ)^n/(a/2)^n+1
    have mp : 0 ≤ M := by unfold M; positivity
    obtain ⟨T,P⟩ := ih (by omega) (a/2) (by linarith) (by linarith)
      (M+2*R) (by positivity)
    refine ⟨T,fun f d B big => ?_⟩
    let F := iteratedDeriv n f
    let G := iteratedDeriv (n+1) f
    let I := Ioo (-a) a
    have side {l r : ℝ} (h : r-l = a/2) (s : Ioo l r ⊆ I) :
        ∃ x ∈ Ioo l r, |F x| ≤ M := by
      have t : l < r := by linarith
      have H := exercise_5_3_6_b n t (f := f) (M := 1)
        (fun i hi x hx => d i (by omega) x (s hx)) (fun x hx => B x (s hx))
      rw [h,mul_one] at H
      have D := (le_div_iff₀ (by positivity : 0 < (a/2)^n)).mpr H
      by_contra! bad
      have L : M ≤ p251_l39 f (Ioo l r) n := by
        unfold p251_l39
        apply le_csInf ((nonempty_Ioo.mpr t).image _)
        rintro _ ⟨x,hx,rfl⟩
        exact (bad x hx).le
      unfold M at L
      linarith
    obtain ⟨l,hl,sl⟩ := side (l := -a) (r := -(a/2)) (by ring)
      (Ioo_subset_Ioo le_rfl (by linarith))
    obtain ⟨r,hr,sr⟩ := side (l := a/2) (r := a) (by ring)
      (Ioo_subset_Ioo (by linarith) le_rfl)
    have mid : Ioo (-(a/2)) (a/2) ⊆ I := Ioo_subset_Ioo (by linarith) (by linarith)
    obtain ⟨z,H,K⟩ := P f (fun i hi x hx => d i (by omega) x (mid hx))
      (fun x hx => B x (mid hx)) big
    let y (i : ℕ) := if i = 0 then l else if i ≤ n then z (i-1) else r
    have y0 : y 0 = l := by simp [y]
    have yn : y (n+1) = r := by simp [y]
    have yz (i) (k : i < n) : y (i+1) = z i := by simp [y,k]
    have loc (i) (hi : i ≤ n+1) : y i ∈ I := by
      by_cases h : i = n+1
      · rw [h,yn]; exact ⟨by linarith [hr.1],hr.2⟩
      cases i with
      | zero => rw [y0]; exact ⟨hl.1,by linarith [hl.2]⟩
      | succ i => rw [yz i (by omega)]; exact mid (H i (by omega)).1
    have inc (i) (hi : i ≤ n) : y i < y (i+1) := by
      cases i with
      | zero => rw [y0,yz _ (by omega)]; exact hl.2.trans (H 0 (by omega)).1.1
      | succ i =>
        rw [yz i hi]
        rcases hi.eq_or_lt with e|e
        · rw [e,yn]; exact (H i hi).1.2.trans hr.1
        rw [yz _ e]; exact (K i e).1
    have pair (i) (hi : i ≤ n) : ∃ t ∈ Ioo (y i) (y (i+1)),
        F (y (i+1))-F (y i) = G t * (y (i+1)-y i) := by
      have sub := Icc_subset_Ioo (loc i (by omega)).1 (loc (i+1) (by omega)).2
      obtain ⟨t,m,e⟩ := theorem_5_3_1 (f := F) (inc i hi)
        (fun v hv => (d n (by omega) v (sub hv)).continuousAt.continuousWithinAt)
        (fun v hv => (d n (by omega) v (sub (Ioo_subset_Icc_self hv))).differentiableWithinAt)
      exact ⟨t,m,by simpa only [G,iteratedDeriv_succ] using e⟩
    choose! t ht e using pair
    have alt (i) (hi : i < n) :
        R < |G (t i)| ∧ R < |G (t (i+1))| ∧ G (t i)*G (t (i+1)) < 0 := by
      have length (j) (hj : j ≤ n) : y (j+1)-y j ≤ 2 := by
        linarith [(loc j (by omega)).1,(loc (j+1) (by omega)).2]
      refine adjacentSlopes mp (by rw [yz i hi]; exact (H i hi).2) pr ?_ ?_
        (sub_pos.mpr (inc i hi.le)) (sub_pos.mpr (inc _ hi)) (length i hi.le)
        (length _ hi) (e i hi.le) (e _ hi)
      · cases i with
        | zero => exact Or.inl (by rwa [y0])
        | succ j => exact Or.inr (by rw [yz _ hi,yz j (by omega)]; exact (K j hi).2)
      rcases (show i+1 ≤ n from hi).eq_or_lt with q|q
      · left; rw [q,yn]; exact sr
      right; rw [yz _ q,yz _ hi]; exact (K i q).2
    refine ⟨t,fun i hi => ⟨⟨(loc i (by omega)).1.trans (ht i (Nat.le_of_lt_succ hi)).1,
      (ht i (Nat.le_of_lt_succ hi)).2.trans (loc (i+1) (by omega)).2⟩,?_⟩,
      fun i hi => ⟨(ht i (by omega)).2.trans (ht (i+1) (by omega)).1,
        (alt i (by omega)).2.2⟩⟩
    cases i with
    | zero => exact (alt 0 (by omega)).1
    | succ i => exact (alt i (by omega)).2.1

-- 251:53-57 At order n+1 there are n+1 ordered alternating values.
-- Darboux gives a zero in each gap without continuity of that derivative.
theorem exercise_5_3_6_c (n : ℕ) :
    ∃ T : ℝ, ∀ f : ℝ → ℝ,
      (∀ i < n+1, ∀ x ∈ Ioo (-1:ℝ) 1, DifferentiableAt ℝ (iteratedDeriv i f) x) →
      (∀ x ∈ Ioo (-1:ℝ) 1, |f x| ≤ 1) → T ≤ |deriv f 0| →
      ∃ p : Fin n → ℝ, StrictMono p ∧
        ∀ i, p i ∈ Ioo (-1:ℝ) 1 ∧ iteratedDeriv (n+1) f (p i) = 0 := by
  obtain ⟨T,P⟩ := alternatingRates (n+1) (by omega) 1 zero_lt_one le_rfl 0 le_rfl
  refine ⟨T+1,fun f d B h => ?_⟩
  obtain ⟨z,H,K⟩ := P f d B (by linarith)
  let F := iteratedDeriv (n+1) f
  have pairs (i : Fin n) : ∃ t ∈ Ioo (z i) (z (i.val+1)), F t = 0 := by
    obtain ⟨l,s⟩ := K i (Nat.succ_lt_succ i.isLt)
    have sub := Icc_subset_Ioo (H i (by omega)).1.1 (H (i.val+1) (Nat.succ_lt_succ i.isLt)).1.2
    have c : OrdConnected (F '' Icc (z i) (z (i.val+1))) := by
      unfold F
      rw [iteratedDeriv_succ]
      exact ordConnected_Icc.image_deriv (fun x hx => d n (by omega) x (sub hx))
    have a := (H i (by omega)).2
    have b := (H (i.val+1) (Nat.succ_lt_succ i.isLt)).2
    have m : (0:ℝ) ∈ uIcc (F (z i)) (F (z (i.val+1))) := by
      rw [mem_uIcc]
      rcases mul_neg_iff.mp s with w|w
      · exact Or.inr ⟨w.2.le,w.1.le⟩
      exact Or.inl ⟨w.1.le,w.2.le⟩
    obtain ⟨t,ht,e⟩ := c.uIcc_subset (mem_image_of_mem _ (left_mem_Icc.mpr l.le))
      (mem_image_of_mem _ (right_mem_Icc.mpr l.le)) m
    exact ⟨t,⟨lt_of_le_of_ne ht.1 (fun q => (abs_pos.mp a) (q ▸ e)),
      lt_of_le_of_ne ht.2 (fun q => (abs_pos.mp b) (q ▸ e))⟩,e⟩
  choose p hp e using pairs
  have ord : StrictMono p := by
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      rw [Fin.strictMono_iff_lt_succ]
      exact fun i => (hp i.castSucc).2.trans (hp i.succ).1
  exact ⟨p,ord,fun i => ⟨⟨(H i (by omega)).1.1.trans (hp i).1,
    (hp i).2.trans (H (i.val+1) (Nat.succ_lt_succ i.isLt)).1.2⟩,e i⟩⟩

end Alternation

private theorem rolleBetween {u v : ℝ} (ne : u ≠ v) (e : f u = f v)
    (d : ∀ t ∈ uIcc u v, HasDerivAt f (g t) t) :
    ∃ t ∈ uIcc u v, t ≠ u ∧ g t = 0 := by
  rcases ne.lt_or_gt with h|h
  · rw [uIcc_of_le h.le] at d ⊢
    obtain ⟨t,m,z⟩ := exists_hasDerivAt_eq_zero h
      (fun t ht => (d t ht).continuousAt.continuousWithinAt) e
      (fun t ht => d t (Ioo_subset_Icc_self ht))
    exact ⟨t,Ioo_subset_Icc_self m,m.1.ne',z⟩
  rw [uIcc_of_ge h.le] at d ⊢
  obtain ⟨t,m,z⟩ := exists_hasDerivAt_eq_zero h
    (fun t ht => (d t ht).continuousAt.continuousWithinAt) e.symm
    (fun t ht => d t (Ioo_subset_Icc_self ht))
  exact ⟨t,Ioo_subset_Icc_self m,m.2.ne,z⟩

private theorem tangentBound (d : ∀ t ∈ uIcc x y, HasDerivAt f (g t) t)
    (k : ∀ t ∈ uIcc x y, HasDerivAt g (w t) t) (B : ∀ t ∈ uIcc x y, |w t| ≤ N) :
    |f y-f x-(y-x)*g x| ≤ (y-x)^2*N/2 := by
  by_cases ne : x = y
  · simp [ne]
  let c := (f y-f x-(y-x)*g x)/(y-x)^2
  let F (t) := f t-f x-(t-x)*g x-(t-x)^2*c
  let G (t) := g t-g x-2*(t-x)*c
  have e : F x = F y := by
    have eq : (y-x)^2*c = f y-f x-(y-x)*g x := mul_div_cancel₀ _
      (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm ne)))
    simp [F,eq]
  have D (t) (h : t ∈ uIcc x y) : HasDerivAt F (G t) t := by
    have a := (hasDerivAt_id' t).sub_const x
    simpa [F,G] using! (((d t h).sub_const (f x)).sub
      (a.mul_const (g x))).sub ((a.pow 2).mul_const c)
  obtain ⟨t,m,nt,z⟩ := rolleBetween ne e D
  have K (s) (h : s ∈ uIcc x t) : HasDerivAt G (w s-2*c) s := by
    simpa [G] using! ((k s (ordConnected_uIcc.uIcc_subset left_mem_uIcc m h)).sub_const
      (g x)).sub ((((hasDerivAt_id' s).sub_const x).const_mul 2).mul_const c)
  obtain ⟨s,l,_,q⟩ := rolleBetween nt.symm (show G x = G t by rw [z]; simp [G]) K
  have P := B s (ordConnected_uIcc.uIcc_subset left_mem_uIcc m l)
  rw [sub_eq_zero.mp q,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at P
  have eq : f y-f x-(y-x)*g x = (y-x)^2*c := (mul_div_cancel₀ _
    (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm ne)))).symm
  rw [eq,abs_mul,abs_of_nonneg (sq_nonneg _)]
  linarith [mul_le_mul_of_nonneg_left P (sq_nonneg (y-x))]

-- 252:24-31 Use the Taylor formula to each endpoint from the same x.
-- No continuity of the second derivative is required.
theorem exercise_5_3_9_a (h : a < b) (m : x ∈ Icc a b)
    (d : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (k : ∀ t ∈ Icc a b, HasDerivAt g (w t) t)
    (A : ∀ t ∈ Icc a b, |f t| ≤ M) (B : ∀ t ∈ Icc a b, |w t| ≤ N) :
    (b-a)*|g x| ≤ 2*M + ((x-a)^2+(b-x)^2)*N/2 := by
  have P (y) (hy : y ∈ Icc a b) : |f y-f x-(y-x)*g x| ≤ (y-x)^2*N/2 := by
    have s := ordConnected_Icc.uIcc_subset m hy
    exact tangentBound (fun t ht => d t (s ht)) (fun t ht => k t (s ht))
      (fun t ht => B t (s ht))
  have l := left_mem_Icc.mpr h.le
  have r := right_mem_Icc.mpr h.le
  rw [← abs_of_pos (sub_pos.mpr h),← abs_mul,abs_le]
  constructor <;> linarith [abs_le.mp (P _ l),abs_le.mp (P _ r),abs_le.mp (A _ l),abs_le.mp (A _ r)]

theorem exercise_5_3_9_b_whole (d : ∀ t, HasDerivAt f (g t) t)
    (k : ∀ t, HasDerivAt g (w t) t) (A : ∀ t, |f t| ≤ M) (B : ∀ t, |w t| ≤ N)
    (x : ℝ) : |g x|^2 ≤ 2*M*N := by
  have m := (abs_nonneg _).trans (A x)
  have n := (abs_nonneg _).trans (B x)
  have p (r : ℝ) : 0 ≤ N*(r*r) + (-2*|g x|)*r + 2*M := by
    rcases le_or_gt r 0 with h|h
    · have := mul_nonneg_of_nonpos_of_nonpos (show -2*|g x| ≤ 0 by
        linarith [abs_nonneg (g x)]) h
      nlinarith [mul_nonneg n (mul_self_nonneg r)]
    have Q := exercise_5_3_9_a (a := x-r) (b := x+r) (x := x) (by linarith)
      ⟨by linarith,by linarith⟩ (fun t _ => d t) (fun t _ => k t) (fun t _ => A t) (fun t _ => B t)
    linarith
  have H := discrim_le_zero p
  unfold discrim at H
  nlinarith

-- For a finite interval take every radius up to half its length.
-- Beyond that range the quadratic test follows from the length
-- hypothesis. This also handles a zero upper bound without division.
theorem exercise_5_3_9_b (h : a < b) (m : x ∈ Icc a b)
    (d : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (k : ∀ t ∈ Icc a b, HasDerivAt g (w t) t)
    (A : ∀ t ∈ Icc a b, |f t| ≤ M) (B : ∀ t ∈ Icc a b, |w t| ≤ N)
    (len : M ≤ ((b-a)/2)^2*N) : |g x|^2 ≤ 4*M*N := by
  let L := (b-a)/2
  have lp : 0 < L := by unfold L; linarith
  have mn := (abs_nonneg _).trans (A x m)
  have nn := (abs_nonneg _).trans (B x m)
  have small (r : ℝ) (p : 0 < r) (s : r ≤ L) : r*|g x| ≤ M + r^2*N := by
    let l := max a (x-2*r)
    have ll : a ≤ l := le_max_left _ _
    have lx : l ≤ x := max_le m.1 (by linarith)
    have xr : x ≤ l+2*r := by unfold l; linarith [le_max_right a (x-2*r)]
    have rb : l+2*r ≤ b := by
      apply le_sub_iff_add_le.mp
      unfold L at s
      exact max_le (by linarith) (by linarith [m.2])
    have sub := Icc_subset_Icc ll rb
    have Q := exercise_5_3_9_a (show l < l+2*r by linarith) ⟨lx,xr⟩
      (fun t ht => d t (sub ht)) (fun t ht => k t (sub ht))
      (fun t ht => A t (sub ht)) (fun t ht => B t (sub ht))
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr lx) (sub_nonneg.mpr xr)) nn]
  have P (r : ℝ) : 0 ≤ N*(r*r) + (-|g x|)*r + M := by
    rcases le_or_gt r 0 with p|p
    · linarith [mul_nonneg nn (mul_self_nonneg r),mul_nonpos_of_nonpos_of_nonneg p (abs_nonneg (g x))]
    rcases le_or_gt r L with s|s
    · linarith [small r p s]
    have q : 0 ≤ L*r*N-M := by
      change M ≤ L^2*N at len
      linarith [mul_nonneg (mul_nonneg lp.le (sub_nonneg.mpr s.le)) nn]
    apply nonneg_of_mul_nonneg_right _ lp
    linarith [mul_nonneg (sub_nonneg.mpr s.le) q,mul_le_mul_of_nonneg_right (small L lp le_rfl) p.le]
  have H := discrim_le_zero P
  unfold discrim at H
  nlinarith

section Sharpness

private def tent (x : ℝ) := max (1-|x|) 0

private theorem tentC : Continuous tent := by unfold tent; fun_prop

private theorem tentLip (x y : ℝ) : |tent x-tent y| ≤ |x-y| := by
  have L (x y : ℝ) : tent x-tent y ≤ |x-y| := by
    have h := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm y x] at h
    unfold tent
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left (1-|y|) (0:ℝ)])
      (add_nonneg (abs_nonneg _) (le_max_right _ _))
  exact abs_le.mpr ⟨by linarith [L y x,abs_sub_comm y x],L x y⟩

private def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, f t

private theorem primitiveD (c : Continuous f) (x : ℝ) :
    HasDerivAt (primitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

private theorem tentArea (x : ℝ) : |primitive tent x| ≤ 1/2 := by
  have d := primitiveD tentC
  have mono : Monotone (primitive tent) := monotone_of_deriv_nonneg
    (fun t => (d t).differentiableAt) (fun t => by rw [(d t).deriv]; exact le_max_right _ _)
  have right : primitive tent 1 = 1/2 := by
    have P (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun t => t - t^2/2) (1-t) t := by
      convert! (hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2) using 1
      norm_num
    unfold primitive
    rw [intervalIntegral.integral_congr (g := fun t : ℝ => 1-t) ?_,
      intervalIntegral.integral_eq_sub_of_hasDerivAt P
        ((continuous_const.sub continuous_id').intervalIntegrable _ _)]
    · norm_num
    rw [uIcc_of_le zero_le_one]
    intro t ht
    rw [tent,abs_of_nonneg ht.1,max_eq_left (sub_nonneg.mpr ht.2)]
  have left : primitive tent (-1) = -(1/2) := by
    have P (t : ℝ) (_ : t ∈ uIcc (0:ℝ) (-1)) :
        HasDerivAt (fun t => t + t^2/2) (1+t) t := by
      convert! (hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 2).div_const 2) using 1
      norm_num
    unfold primitive
    rw [intervalIntegral.integral_congr (g := fun t : ℝ => 1+t) ?_,
      intervalIntegral.integral_eq_sub_of_hasDerivAt P
        ((continuous_const.add continuous_id').intervalIntegrable _ _)]
    · norm_num
    rw [uIcc_of_ge (by norm_num : (-1:ℝ) ≤ 0)]
    intro t ht
    rw [tent,abs_of_nonpos ht.2,sub_neg_eq_add,max_eq_left (by linarith [ht.1])]
  have H {u v : ℝ} (h : u < v) (z : ∀ t ∈ Ioo u v, 1 ≤ |t|) :
      primitive tent u = primitive tent v := by
    obtain ⟨t,m,e⟩ := theorem_5_3_1 (f := primitive tent) h
      (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt)
    rw [(d t).deriv,tent,max_eq_right (sub_nonpos.mpr (z t m))] at e
    linarith
  rw [abs_le,← left,← right]
  constructor
  · rcases le_or_gt (-1) x with a|a
    · exact mono a
    exact (H a (fun t ht => by linarith [neg_le_abs t,ht.2])).ge
  rcases le_or_gt x 1 with a|a
  · exact mono a
  exact (H a (fun t ht => ht.1.le.trans (le_abs_self _))).ge

-- 252:36-38 On [0,2] the quadratic attains equality. On the line
-- average the primitive of a tent over [x,x+h]. Its derivative at 0
-- approaches one, with uniform bounds 1/2 on values and 1 on curvature.
theorem exercise_5_3_9_c :
    (∃ f g w : ℝ → ℝ, Continuous w ∧ (∀ t ∈ Icc (0:ℝ) 2, HasDerivAt f (g t) t ∧
      HasDerivAt g (w t) t ∧ |f t| ≤ 1 ∧ |w t| ≤ 1) ∧ |g 2| = 2) ∧
    (∀ c : ℝ, c < 2 → ∃ f g w : ℝ → ℝ, Continuous w ∧ (∀ t, HasDerivAt f (g t) t ∧
      HasDerivAt g (w t) t ∧ |f t| ≤ 1/2 ∧ |w t| ≤ 1) ∧ c * (1/2) < |g 0|^2) := by
  constructor
  · refine ⟨fun t => t^2/2-1,id,fun _ => 1,continuous_const,fun t ht =>
      ⟨?_,hasDerivAt_id t,?_,by norm_num⟩,by norm_num⟩
    · convert! (((hasDerivAt_id' t).pow 2).div_const 2).sub_const 1 using 1
      norm_num
    rw [abs_le]
    constructor <;> nlinarith [ht.1,ht.2]
  intro c hc
  let F := primitive tent
  let G := primitive F
  have D := primitiveD tentC
  have K := primitiveD (f := F) (continuous_iff_continuousAt.mpr fun t => (D t).continuousAt)
  have lim : Tendsto (fun h : ℝ => |(F (0+h)-F 0)/h|^2) (𝓝[>] 0) (𝓝 1) := by
    simpa [F,tent,smul_eq_mul,div_eq_inv_mul] using (D 0).tendsto_slope_zero_right.abs.pow 2
  obtain ⟨h,p,e⟩ := (eventually_mem_nhdsWithin.and
    (lim.eventually (lt_mem_nhds (show c*(1/2) < 1 by linarith)))).exists
  change 0 < h at p
  refine ⟨fun x => (G (x+h)-G x)/h,fun x => (F (x+h)-F x)/h,
    fun x => (tent (x+h)-tent x)/h,
    ((tentC.comp (continuous_id'.add continuous_const)).sub tentC).div_const h,fun x => ⟨?_,?_,?_,?_⟩,e⟩
  · exact (((K (x+h)).comp_add_const x h).sub (K x)).div_const h
  · exact (((D (x+h)).comp_add_const x h).sub (D x)).div_const h
  · obtain ⟨t,_,q⟩ := exists_hasDerivAt_eq_slope G F (show x < x+h by linarith)
      (fun t _ => (K t).continuousAt.continuousWithinAt) (fun t _ => K t)
    rw [add_sub_cancel_left] at q
    change |(G (x+h)-G x)/h| ≤ 1/2
    rw [← q]
    exact tentArea t
  rw [abs_div,abs_of_pos p,div_le_iff₀ p,one_mul]
  simpa [abs_of_pos p] using tentLip (x+h) x

end Sharpness

def rateSup (f : ℝ → ℝ) (i : ℕ) := sSup (Set.range fun x => |iteratedDeriv i f x|)

private theorem boundedRates (d : ∀ j < n, Differentiable ℝ (iteratedDeriv j f))
    (A : ∀ x, |f x| ≤ M) (B : ∀ x, |iteratedDeriv n f x| ≤ N) (hi : i ≤ n) :
    BddAbove (Set.range fun x => |iteratedDeriv i f x|) := by
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨N,by rintro _ ⟨x,rfl⟩; exact B x⟩
  | of_succ i lt ih =>
    obtain ⟨C,hC⟩ := ih
    have H (x) : |iteratedDeriv (i+1) f x| ≤ C := hC ⟨x,rfl⟩
    have cp := (abs_nonneg _).trans (H 0)
    refine ⟨C + 2^(i*(i+1)/2)*(i:ℝ)^i*M,?_⟩
    rintro _ ⟨x,rfl⟩
    have h : x < x+1 := by linarith
    have T := exercise_5_3_6_b i h (f := f)
      (fun j hj t _ => d j (hj.trans lt) t) (fun t _ => A t)
    rw [add_sub_cancel_left,one_pow,mul_one] at T
    rw [← sub_le_iff_le_add']
    apply le_trans _ T
    unfold p251_l39
    apply le_csInf ((nonempty_Ioo.mpr h).image _)
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨t,_,e⟩ := theorem_5_3_1 (f := iteratedDeriv i f) hy.1
      (d i lt).continuous.continuousOn (d i lt).differentiableOn
    have P := H t
    rw [iteratedDeriv_succ] at P
    have u : |iteratedDeriv i f y-iteratedDeriv i f x| ≤ C := by
      rw [e,abs_mul,abs_of_pos (sub_pos.mpr hy.1)]
      exact (mul_le_mul_of_nonneg_right P (sub_nonneg.mpr hy.1.le)).trans
        (mul_le_of_le_one_right cp (by linarith [hy.2]))
    linarith [abs_sub_abs_le_abs_sub (iteratedDeriv i f x) (iteratedDeriv i f y),
      abs_sub_comm (iteratedDeriv i f y) (iteratedDeriv i f x)]

-- A positive comparison sequence satisfying the equality case bounds
-- the whole sequence. The leftmost maximum of the ratio is an endpoint.
private theorem compareRates (R Q : ℕ → ℝ)
    (r : ∀ j ≤ n, 0 ≤ R j) (q : ∀ j, 0 < Q j)
    (edge : R 0 ≤ Q 0) (last : R n ≤ Q n)
    (step : ∀ j, j+2 ≤ n → R (j+1)^2 ≤ 2 * R j * R (j+2))
    (eq : ∀ j, Q (j+1)^2 = 2 * Q j * Q (j+2)) (hi : i ≤ n) :
    R i ≤ Q i := by
  let v (j) := R j / Q j
  have endpt (j) (hj : j ≤ n) (mx : ∀ l ≤ n, v l ≤ v j) : v j ≤ 1 := by
    induction j with
    | zero => exact (div_le_one (q _)).mpr edge
    | succ j ih =>
      rcases hj.eq_or_lt with e|e
      · rw [e]; exact (div_le_one (q _)).mpr last
      have h : j+2 ≤ n := e
      have K : v (j+1)^2 ≤ v j * v (j+2) := by
        unfold v
        rw [div_pow,eq,div_mul_div_comm]
        have L := div_le_div_of_nonneg_right (step j h)
          (show 0 ≤ 2 * Q j * Q (j+2) by have h1 := q j; have h2 := q (j+2); positivity)
        apply L.trans
        apply le_of_eq
        rw [mul_assoc,mul_assoc (2:ℝ) (Q j),mul_div_mul_left _ _ two_ne_zero]
      have m := mx j (by omega)
      rcases m.eq_or_lt with a|a
      · rw [← a]; exact ih (by omega) (fun l hl => (mx l hl).trans a.ge)
      have p : 0 ≤ v j := div_nonneg (r j (by omega)) (q _).le
      have P := mul_lt_mul_of_pos_right a (p.trans_lt a)
      nlinarith [mul_le_mul_of_nonneg_left (mx (j+2) h) p]
  obtain ⟨j,hj,m⟩ := (Finset.range (n+1)).exists_max_image v
    ⟨i,Finset.mem_range.mpr (by omega)⟩
  have a (l) (hl : l ≤ n) := m l (Finset.mem_range.mpr (by omega))
  exact (div_le_one (q _)).mp ((a i hi).trans (endpt j
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) a))

private def majorant (n : ℕ) (a b : ℝ) (i : ℕ) :=
  (2:ℝ)^((i:ℝ)*(n-i:ℝ)/2) * a^(1-(i:ℝ)/n) * b^((i:ℝ)/n)

private theorem interpolateRates (R : ℕ → ℝ) (hn : 0 < n)
    (r : ∀ j ≤ n, 0 ≤ R j)
    (step : ∀ j, j+2 ≤ n → R (j+1)^2 ≤ 2 * R j * R (j+2))
    (hi : i ≤ n) : R i ≤ majorant n (R 0) (R n) i := by
  have z : majorant n (R 0) (R n) 0 = R 0 := by simp [majorant]
  have e : majorant n (R 0) (R n) n = R n := by simp [majorant,hn.ne']
  by_cases a : i = 0
  · rw [a,z]
  by_cases b : i = n
  · rw [b,e]
  have u := r 0 (by omega)
  have v := r n le_rfl
  have w : 0 ≤ majorant n (R 0) (R n) i := by unfold majorant; positivity
  rcases u.eq_or_lt with l|l
  · have small (j) (hj : j < n) : R j = 0 := by
      induction j with
      | zero => exact l.symm
      | succ j ih =>
        have H := step j hj
        rw [ih (by omega),mul_zero,zero_mul] at H
        exact sq_eq_zero_iff.mp (le_antisymm H (sq_nonneg _))
    exact (small i (by omega)).le.trans w
  rcases v.eq_or_lt with t|t
  · have small (j) (hj : j ≤ n) (p : 0 < j) : R j = 0 := by
      induction hj using Nat.decreasingInduction with
      | self => exact t.symm
      | of_succ j h ih =>
        obtain _|j := j
        · omega
        have H := step j h
        rw [ih (by omega),mul_zero] at H
        exact sq_eq_zero_iff.mp (le_antisymm H (sq_nonneg _))
    exact (small i hi (by omega)).le.trans w
  refine compareRates R (majorant n (R 0) (R n)) r
    (by intro j; unfold majorant; positivity) z.ge e.ge step ?_ hi
  intro j
  unfold majorant
  push_cast
  rw [sq]
  have E (x : ℝ) (h : 0 < x) (a b c : ℝ) (e : b+b = a+c) :
      x^b*x^b = x^a*x^c := by rw [← Real.rpow_add h,← Real.rpow_add h,e]
  let A (k : ℝ) := (2:ℝ)^(k*(n-k:ℝ)/2)
  let B (k : ℝ) := R 0 ^ (1-k/n)
  let C (k : ℝ) := R n ^ (k/n)
  have Aeq (k : ℝ) : A (k+1)*A (k+1) = 2*A k*A (k+2) := by
    unfold A
    conv_rhs => lhs; lhs; rw [← Real.rpow_one (2:ℝ)]
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),
      ← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1; ring
  have Beq (k : ℝ) : B (k+1)*B (k+1) = B k*B (k+2) := E _ l _ _ _ (by ring)
  have Ceq (k : ℝ) : C (k+1)*C (k+1) = C k*C (k+2) := E _ t _ _ _ (by ring)
  let k : ℝ := j
  change A (k+1)*B (k+1)*C (k+1)*(A (k+1)*B (k+1)*C (k+1)) =
    2*(A k*B k*C k)*(A (k+2)*B (k+2)*C (k+2))
  rw [mul_mul_mul_comm, mul_mul_mul_comm (A (k+1)),Aeq,Beq,Ceq]
  ring

-- 252:39-47 The intermediate suprema are obtained before they are used
-- in the two-derivative inequality.
theorem exercise_5_3_9_d (hn : 0 < n)
    (d : ∀ j < n, Differentiable ℝ (iteratedDeriv j f))
    (A : ∀ x, |f x| ≤ M) (B : ∀ x, |iteratedDeriv n f x| ≤ N) (hi : i ≤ n) :
    IsLUB (Set.range fun x => |iteratedDeriv i f x|) (rateSup f i) ∧
    rateSup f i ≤ (2:ℝ)^((i:ℝ)*(n-i:ℝ)/2) *
      rateSup f 0 ^ (1-(i:ℝ)/n) * rateSup f n ^ ((i:ℝ)/n) := by
  have L (j) (hj : j ≤ n) : IsLUB (Set.range fun x => |iteratedDeriv j f x|) (rateSup f j) :=
    isLUB_csSup (range_nonempty _) (boundedRates d A B hj)
  have H (j) (hj : j ≤ n) (x) : |iteratedDeriv j f x| ≤ rateSup f j :=
    (L j hj).1 ⟨x,rfl⟩
  have p (j) (hj : j ≤ n) := (abs_nonneg _).trans (H j hj 0)
  refine ⟨L i hi,interpolateRates (rateSup f) hn p ?_ hi⟩
  intro j hj
  have D (l) (hl : l < n) (t) :
      HasDerivAt (iteratedDeriv l f) (iteratedDeriv (l+1) f t) t := by
    rw [iteratedDeriv_succ]
    exact (d l hl t).hasDerivAt
  have pos := p j (by omega)
  have pos' := p (j+2) hj
  apply (Real.le_sqrt (p _ (by omega)) (by positivity)).mp
  apply (L _ (by omega)).2
  rintro _ ⟨t,rfl⟩
  exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    (exercise_5_3_9_b_whole (D j (by omega)) (D (j+1) hj)
      (H j (by omega)) (H (j+2) hj) t)

abbrev SeparatedInfima := @exercise_5_3_6_a
abbrev InfimalDerivativeBound := @exercise_5_3_6_b
abbrev LargeSlopeForcesZeros := @exercise_5_3_6_c
abbrev TwoEndpointBound := @exercise_5_3_9_a
abbrev LandauBound := @exercise_5_3_9_b
abbrev LandauSharpness := @exercise_5_3_9_c
abbrev IntermediateDerivativeBounds := @exercise_5_3_9_d
abbrev LandauWholeLine := @exercise_5_3_9_b_whole

end
end Zorich.MathematicalAnalysis1.Chapter05

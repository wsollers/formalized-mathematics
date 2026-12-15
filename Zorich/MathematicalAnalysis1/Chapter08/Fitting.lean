import Zorich.MathematicalAnalysis1.Chapter08.Graph
import Zorich.MathematicalAnalysis1.Chapter06.Criterion
import Mathlib.Analysis.Convex.Topology

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric MeasureTheory intervalIntegral
variable {m n : ℕ} {a b : ℝ} {K : Set (Point m)} {f : Point m × ℝ → ℝ}

-- 496:31-35 On any compact block the modulus in the last variable is independent of the base point.
theorem exercise_8_4_5_a (hK : IsCompact K) (hf : ContinuousOn f (K ×ˢ Icc a b)) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |u-v| < δ → |f (x,u)-f (x,v)| < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp ((hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hf) ε he
  refine ⟨δ,hδ,?_⟩
  intro x hx u hu v hv e
  simpa [Real.dist_eq] using h (x,u) (show (x,u) ∈ K ×ˢ Icc a b from ⟨hx,hu⟩) (x,v) ⟨hx,hv⟩ (by simpa [Prod.dist_eq,Real.dist_eq] using e)

-- 496:36-41 Each continuous slice has an integral and integrating over a fixed interval preserves continuity on the closed block.
theorem exercise_8_4_5_b (hK : IsCompact K) (hab : a ≤ b) (hf : ContinuousOn f (K ×ˢ Icc a b)) :
    (∀ x ∈ K, IntervalIntegrable (fun t => f (x,t)) volume a b) ∧
      ContinuousOn (fun x => ∫ t in a..b, f (x,t)) K := by
  have I (x) (hx : x ∈ K) : IntervalIntegrable (fun t => f (x,t)) volume a b :=
    (hf.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hx,ht⟩)).intervalIntegrable_of_Icc hab
  refine ⟨I,fun x hx => Metric.continuousWithinAt_iff.mpr ?_⟩
  intro ε he
  let c := ε/(|b-a|+1)
  have hc : 0<c := by unfold c; positivity
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp ((hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hf) c hc
  refine ⟨δ,hδ,fun y hy e => ?_⟩
  rw [dist_eq_norm,← integral_sub (I y hy) (I x hx)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := c) ?_).trans_lt
  · have q : c*(|b-a|+1) = ε := by unfold c; field_simp
    nlinarith
  intro t ht
  have ht' := (uIcc_of_le hab ▸ uIoc_subset_uIcc ht : t ∈ Icc a b)
  rw [← dist_eq_norm]
  exact (h (y,t) ⟨hy,ht'⟩ (x,t) ⟨hx,ht'⟩ (by simpa [Prod.dist_eq] using e)).le

-- 496:42-44 The dilation map stays inside the centered closed block and yields a jointly continuous composition.
theorem exercise_8_4_5_c (c : Fin m → ℝ) (g : Point m → ℝ) (hg : ContinuousOn g {x | ∀ i, |x i| ≤ c i}) :
    ContinuousOn (fun z : Point m × ℝ => g (z.2 • z.1)) ({x | ∀ i, |x i| ≤ c i} ×ˢ Icc (-1) 1) := by
  apply hg.comp (continuous_snd.smul continuous_fst).continuousOn
  intro z hz i
  change |z.2*z.1 i| ≤ c i
  rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hz.2)).trans (hz.1 i)

-- 496:45-61 Use the continuous extensions of the partials. The radial derivative is needed only strictly between the endpoints.
theorem exercise_8_4_5_d (g : Point m → ℝ) (A : Fin m → Point m → ℝ) (k : IsCompact K)
    (v : Convex ℝ K) (z : (0:Point m) ∈ interior K) (e : g 0=0) (c : ContinuousOn g K)
    (a : ∀ i, ContinuousOn (A i) K) (d : ∀ x ∈ interior K, DifferentiableAt ℝ g x ∧ ∀ i, partialAt g i x=A i x) :
    ∃ b : Fin m → Point m → ℝ, (∀ i, ContinuousOn (b i) K ∧ b i 0=partialAt g i 0) ∧
      ∀ x ∈ K, g x=∑ i, x i*b i x := by
  let b := fun i (x : Point m) => ∫ t in (0:ℝ)..1, A i (t • x)
  have r (x : Point m) (hx : x ∈ K) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t • x ∈ K := by
    simpa using v (interior_subset z) hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have aux (i) := exercise_8_4_5_b (f := fun p => A i (p.2 • p.1)) k zero_le_one
    ((a i).comp (continuous_snd.smul continuous_fst).continuousOn (fun p hp => r p.1 hp.1 p.2 hp.2))
  refine ⟨b,fun i => ⟨(aux i).2,by simp [b,(d 0 z).2 i]⟩,?_⟩
  intro x hx
  have der (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun t : ℝ => g (t • x)) (∑ i, x i*A i (t • x)) t := by
    have u := d (t • x) (v.openSegment_interior_self_subset_interior z hx
      ⟨1-t,t,sub_pos.mpr ht.2,ht.1,sub_add_cancel 1 t,by simp⟩)
    have w := (proposition_8_2_2 (s := univ) univ_mem u.1.hasFDerivAt.hasFDerivWithinAt).2 x
    simpa [Function.comp_def,w,← u.2,partialAt,mul_comm] using u.1.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).smul_const x)
  have con : ContinuousOn (fun t : ℝ => g (t • x)) (Icc 0 1) :=
    c.comp (continuous_id.smul continuous_const).continuousOn (r x hx)
  have int (i) (_ : i ∈ Finset.univ) := ((aux i).1 x hx).const_mul (x i)
  have l := integral_eq_sub_of_hasDerivAt_of_le zero_le_one con der (by
    convert! IntervalIntegrable.sum Finset.univ (f := fun i t => x i*A i (t • x)) int using 1
    funext t; simp)
  rw [integral_finsetSum int] at l
  simpa [b,intervalIntegral.integral_const_mul,e] using l.symm

-- 497:4-8 With positive radius and zero boundary data, a minimum or maximum is interior; if both values vanish the center works.
theorem exercise_8_4_6 (g : Point m → ℝ) (r : ℝ) (hr : 0<r) (c : ContinuousOn g (closedBall 0 r))
    (h : ∀ x ∈ sphere 0 r, g x = 0) (d : ∀ x ∈ ball 0 r, DifferentiableAt ℝ g x) :
    ∃ x ∈ ball 0 r, HasFDerivAt g (0 : Point m →L[ℝ] ℝ) x := by
  have z : (0:Point m) ∈ ball 0 r := by simp [hr]
  have o := ball_subset_closedBall z
  obtain ⟨x,hx,lo⟩ := (isCompact_closedBall 0 r).exists_isMinOn ⟨0,o⟩ c
  obtain ⟨y,hy,hi⟩ := (isCompact_closedBall 0 r).exists_isMaxOn ⟨0,o⟩ c
  by_cases a : x ∈ ball 0 r
  · exact ⟨x,a,by rw [← (lo.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds a) ball_subset_closedBall)).fderiv_eq_zero]; exact (d x a).hasFDerivAt⟩
  by_cases b : y ∈ ball 0 r
  · exact ⟨y,b,by rw [← (hi.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds b) ball_subset_closedBall)).fderiv_eq_zero]; exact (d y b).hasFDerivAt⟩
  have eq : g x = g y := (h _ (mem_sphere.mpr ((mem_closedBall.mp hx).eq_or_lt.resolve_right a))).trans
    (h _ (mem_sphere.mpr ((mem_closedBall.mp hy).eq_or_lt.resolve_right b))).symm
  refine ⟨0,z,(hasFDerivAt_const (𝕜 := ℝ) (g x) (0 : Point m)).congr_of_eventuallyEq ?_⟩
  filter_upwards [closedBall_mem_nhds _ hr] with u hu
  exact le_antisymm ((hi hu).trans_eq eq.symm) (lo hu)

def valley (x y : ℝ) := (y-x^2)*(y-3*x^2)

-- 497:9-15 Every nonconstant line through zero has a strict local minimum while two parabolas give opposite signs arbitrarily close to zero.
theorem exercise_8_4_7 (u v : ℝ) (h : u ≠ 0 ∨ v ≠ 0) :
    (∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < valley (t*u) (t*v)) ∧
    ∀ t : ℝ, t ≠ 0 → valley t (2*t^2) < 0 ∧ 0 < valley t 0 := by
  constructor
  · by_cases a : v = 0
    · subst v; have hu := h.resolve_right (not_not.mpr rfl)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : t ≠ 0 := ht
      unfold valley; rw [mul_zero]; apply mul_pos_of_neg_of_neg <;> nlinarith [sq_pos_of_ne_zero (mul_ne_zero this hu)]
    have q : Continuous (fun t : ℝ => (v-t*u^2)*(v-3*t*u^2)) := by fun_prop
    filter_upwards [(q.continuousAt.eventually (lt_mem_nhds (show 0 < (v-0*u^2)*(v-3*0*u^2) by
      simpa using mul_self_pos.mpr a))).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t e ht
    convert! mul_pos (sq_pos_of_ne_zero (show t ≠ 0 from ht)) e using 1; unfold valley; ring
  · intro t ht; unfold valley; constructor <;> nlinarith [sq_pos_of_ne_zero (pow_ne_zero 2 ht)]

-- 497:16-43 Observed residual sum of squares for an affine model; no distributional claim without a noise model.
def p497_l16 (x y : Fin n → ℝ) (a b : ℝ) := ∑ i, (a*x i+b-y i)^2

private lemma normal {r z : Fin n → ℝ} (h : ∀ t : ℝ, (∑ i, (r i)^2) ≤ ∑ i, (r i+t*z i)^2) :
    ∑ i, r i*z i = 0 := by
  have e : IsLocalMin (fun t : ℝ => ∑ i, (r i+t*z i)^2) 0 := Eventually.of_forall fun t => by simpa using h t
  have d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (((hasDerivAt_id' (0:ℝ)).mul_const (z i)).const_add (r i)).pow 2
  have q := d.deriv.symm.trans e.deriv_eq_zero
  simp only [zero_mul,add_zero,one_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_assoc,← Finset.mul_sum] at q
  linarith

-- 497:44-498:25 At a least-squares minimizer the residual vector is orthogonal to both the data abscissas and the constant column.
theorem exercise_8_4_8_a (x y : Fin n → ℝ) (a b : ℝ) (h : ∀ u v, p497_l16 x y a b ≤ p497_l16 x y u v) :
    (∑ i, (a*x i+b-y i)*x i) = 0 ∧ (∑ i, (a*x i+b-y i)) = 0 := by
  constructor
  · apply normal; intro t; unfold p497_l16 at h; convert! h (a+t) b using 1; apply Finset.sum_congr rfl; intros; ring
  · have e := normal (r := fun i => a*x i+b-y i) (z := fun _ => 1) (by
      intro t; unfold p497_l16 at h; convert! h a (b+t) using 1; apply Finset.sum_congr rfl; intros; ring)
    simpa using e

-- 498:4-22 The seven measurements at five-degree increments, with the reference reading normalized at fifteen degrees.
def table_8_1 : Fin 7 → ℝ × ℝ := ![(0,39),(5,54),(10,74),(15,100),(20,136),(25,182),(30,254)]

-- 498:26-33 For arbitrary predictors, including an appended constant column, each normal equation is orthogonality of the residual to that column.
theorem exercise_8_4_8_b (X : Fin n → Fin m → ℝ) (r : Fin n → ℝ)
    (h : ∀ u : Fin m → ℝ, (∑ i, r i ^2) ≤ ∑ i, (r i+∑ j, u j*X i j)^2) (j : Fin m) :
    ∑ i, r i*X i j = 0 := by
  apply normal; intro t; simpa [Pi.single_apply,ite_mul] using h (Pi.single j t)

-- 498:34-39 On positive observations take logs, fitting powers by coefficients and log c by the constant column (logarithmic loss).
theorem exercise_8_4_8_c (x d : Fin m → ℝ) (c : ℝ) (hc : 0<c) (hx : ∀ i, 0<x i) :
    Real.log (c*weight d x) = Real.log c + ∑ i, d i * Real.log (x i) := by
  have h (i) := (Real.rpow_pos_of_pos (hx i) (d i)).ne'
  rw [weight,Real.log_mul hc.ne' (Finset.prod_ne_zero_iff.mpr fun i _ => h i),Real.log_prod (fun i _ => h i)]
  simp_rw [Real.log_rpow (hx _)]

-- 498:40-45 Exact least-squares fit of logarithmic frequency: slope is the centered moment divided by 700 and A is exp(mean log rate minus 15b).
theorem exercise_8_4_8_d : let T := fun i => (table_8_1 i).1
    let Y := fun i => Real.log (table_8_1 i).2
    let b := (∑ i, (T i-15)*Y i)/700
    let c := (∑ i, Y i)/7-15*b
    ∀ u v : ℝ, p497_l16 T Y b (Real.log (Real.exp c)) ≤ p497_l16 T Y u v := by
  intro T Y b c u v
  rw [Real.log_exp]
  have d : p497_l16 T Y u v - p497_l16 T Y b c = 700*(u-b)^2+7*(15*(u-b)+v-c)^2 := by
    dsimp [p497_l16,c,b,T,table_8_1]; simp [Fin.sum_univ_succ]; ring
  nlinarith [sq_nonneg (u-b),sq_nonneg (15*(u-b)+v-c)]

section Cascade
open Real Finset

private lemma chainBound (a : ℕ → ℝ) (p : ∀ i, 0<a i) (j n : ℕ) (h : j≤n) :
    (∏ i ∈ Finset.range n, a (i+1)/(a i+a (i+1))) ≤ a n/a j := by
  let F := fun i => a (i+1)/(a i+a (i+1))
  have u (i) : 0<F i := div_pos (p _) (add_pos (p _) (p _))
  have q : (∏ i ∈ Finset.range j, F i)≤1 := prod_le_one (fun i _ => (u i).le)
    (fun i _ => (div_le_one (add_pos (p i) (p (i+1)))).mpr (le_add_of_nonneg_left (p _).le))
  have r (k : ℕ) : (∏ i ∈ Finset.range k, F (j+i))≤a (j+k)/a j := by
    induction k with
    | zero => simp [(p j).ne']
    | succ k ih =>
      rw [prod_range_succ,← Nat.add_assoc]
      have l : F (j+k) ≤ a (j+k+1)/a (j+k) := div_le_div_of_nonneg_left (p _).le (p _) (le_add_of_nonneg_right (p _).le)
      exact (mul_le_mul ih l (u _).le (div_pos (p _) (p _)).le).trans_eq (by field_simp [(p j).ne',(p (j+k)).ne'])
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  change (∏ i ∈ Finset.range (j+k), F i) ≤ _
  rw [prod_range_add];exact (mul_le_of_le_one_left (prod_nonneg fun _ _ => (u _).le) q).trans (r k)

-- 498:46-47 Split before the escaping mass. The prefix is at most one; the suffix telescopes against the terminal mass.
theorem exercise_8_4_9_a {X : Type} {l : Filter X} (a : X → ℕ → ℝ) (p : ∀ x i, 0<a x i)
    (j n : ℕ) (hj : 0<j) (hn : j<n+1) (M : ℝ) (k : ∀ x, a x (n+1)=M) (h : Tendsto (fun x => a x j) l atTop) :
    Tendsto (fun x => ∏ i ∈ Finset.range (n+1), a x (i+1)/(a x i+a x (i+1))) l (𝓝 0) := by
  have t : Tendsto (fun x => M/a x j) l (𝓝 0) := by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h).const_mul M
  exact squeeze_zero (fun x => prod_nonneg fun i _ => (div_pos (p x _) (add_pos (p x _) (p x _))).le)
    (fun x => by simpa [k] using chainBound (a x) (p x) j (n+1) hn.le) t

private lemma ratioSupport (r q : ℝ) (p : 0<r) (h : 0<q) :
    log (2*r/(1+r)) ≤ log (2*q/(1+q))+(log r-log q)/(1+q) := by
  have u := log_le_sub_one_of_pos (show 0<r/q*((1+q)/(1+r)) by positivity)
  have v := log_le_sub_one_of_pos (show 0<(1+q)/(1+r) by positivity)
  rw [log_mul (by positivity) (by positivity),log_div p.ne' h.ne',log_div (by positivity) (by positivity)] at u
  rw [log_div (by positivity) (by positivity)] at v
  have s : q*((r/q)*((1+q)/(1+r))-1)+((1+q)/(1+r)-1)=0 := by field_simp;ring
  rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_mul (by norm_num) p.ne',log_mul (by norm_num) h.ne']
  have e : log 2+log r-log (1+r)-(log 2+log q-log (1+q)) ≤ (log r-log q)/(1+q) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left u h.le]
  linarith

-- 498:48-49 For a fixed positive endpoint ratio the tangent inequalities telescope and the geometric chain attains the upper bound.
theorem exercise_8_4_9_b_corrected (a : ℕ → ℝ) (p : ∀ i, 0<a i) (N : ℕ) (q : ℝ) (h : 0<q) (k : a N=a 0*q^N) :
    (∏ i ∈ Finset.range N, 2*a (i+1)/(a i+a (i+1))) ≤ (2*q/(1+q))^N ∧
    (∏ i ∈ Finset.range N, 2*(a 0*q^(i+1))/(a 0*q^i+a 0*q^(i+1)))=(2*q/(1+q))^N := by
  have u := p 0
  constructor
  · have e (i : ℕ) : log (2*a (i+1)/(a i+a (i+1))) ≤ log (2*q/(1+q))+
        (log (a (i+1))-log (a i)-log q)/(1+q) := by
      have r := ratioSupport _ q (div_pos (p (i+1)) (p i)) h
      rw [log_div (p _).ne' (p _).ne',show 2*(a (i+1)/a i)/(1+a (i+1)/a i)=2*a (i+1)/(a i+a (i+1)) by
        have z := p i;have w := p (i+1); field_simp] at r
      exact r
    have z (i) : 0<2*a (i+1)/(a i+a (i+1)) := div_pos (mul_pos (by norm_num) (p _)) (add_pos (p _) (p _))
    apply (log_le_log_iff (prod_pos (fun i _ => z i)) (by positivity)).mp
    rw [log_prod (fun i _ => (z i).ne'),log_pow]
    refine (sum_le_sum (s:=Finset.range N) (fun i _ => e i)).trans_eq ?_
    rw [sum_add_distrib,← sum_div,sum_sub_distrib,sum_range_sub (fun i => log (a i)),k,log_mul u.ne' (pow_ne_zero _ h.ne'),log_pow]
    simp [nsmul_eq_mul]
  · have t (i : ℕ) : 2*(a 0*q^(i+1))/(a 0*q^i+a 0*q^(i+1))=2*q/(1+q) := by
      rw [pow_succ,div_eq_div_iff (by positivity) (by positivity)];ring
    simp_rw [t];simp [div_pow]

-- 498:48-49 For one intermediate mass, endpoints 1 and 2, positive output factors are unbounded near −1 from the left.
theorem exercise_8_4_9_b_obstruction (C : ℝ) : ∃ t : ℝ, t+1 ≠ 0 ∧ t+2 ≠ 0 ∧ C < t/(1+t)*(2/(t+2)) := by
  let d := 1/(|C|+2)
  have a : 0<d := by unfold d; positivity
  have b : d<1 := by unfold d; rw [div_lt_iff₀ (by positivity)]; linarith [abs_nonneg C]
  refine ⟨-1-d,by linarith,by linarith,?_⟩
  rw [show 1+(-1-d) = -d by ring,show -1-d+2=1-d by ring,show (-1-d)/(-d)=(1+d)/d by ring,div_mul_div_comm,lt_div_iff₀ (mul_pos a (sub_pos.mpr b))]
  have e : d*(|C|+2)=1 := by unfold d; field_simp
  calc
    C*(d*(1-d)) ≤ |C| * (d*(1-d)) := by gcongr; exact le_abs_self C
    _ ≤ |C| * d := by nlinarith [mul_nonneg (abs_nonneg C) (sq_nonneg d)]
    _ < (1+d)*2 := by nlinarith

-- 498:50-51 Add a transfer with ratio one, then redistribute the log ratio. The limit is a derivative at zero.
theorem exercise_8_4_9_c (R V : ℝ) (p : 0<R) (v : 0≤V) :
    let q := fun n : ℕ => exp (log R/((n+1:ℕ):ℝ))
    let speed := fun n => (2*q n/(1+q n))^(n+1)*V
    (∀ n, q n^(n+1)=R) ∧ Monotone speed ∧ Tendsto speed atTop (𝓝 (√R*V)) := by
  intro q speed
  have hp (n) : 0<q n := exp_pos _
  have u (n : ℕ) : ((n+1:ℕ):ℝ)*log (q n)=log R := by unfold q;rw [log_exp];field_simp
  refine ⟨fun n => ?_,monotone_nat_of_le_succ fun n => ?_,?_⟩
  · rw [← exp_log (pow_pos (hp n) (n+1)),log_pow,u,exp_log p]
  · apply mul_le_mul_of_nonneg_right _ v
    have a := ratioSupport _ _ (hp n) (hp (n+1))
    have b := ratioSupport _ _ one_pos (hp (n+1))
    norm_num at b
    apply (log_le_log_iff (pow_pos (div_pos (mul_pos (by norm_num) (hp n)) (add_pos one_pos (hp n))) _)
      (pow_pos (div_pos (mul_pos (by norm_num) (hp (n+1))) (add_pos one_pos (hp (n+1)))) _)).mp
    rw [log_pow,log_pow]
    have z : ((n+1:ℕ):ℝ)*((log (q n)-log (q (n+1)))/(1+q (n+1))) + (-log (q (n+1)))/(1+q (n+1))=0 := by
      rw [← mul_div_assoc,← add_div]; have t := u (n+1);have l := u n
      push_cast at t l ⊢; rw [div_eq_zero_iff];left; nlinarith
    have w := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (n+1))
    push_cast at z w ⊢;nlinarith
  · let g := fun t => log (2*exp (log R*t)/(1+exp (log R*t)))
    have d : HasDerivAt g (log R/2) 0 := by
      have a := ((hasDerivAt_id' (0:ℝ)).const_mul (log R)).exp
      convert! ((a.const_mul 2).div (a.const_add 1) (by norm_num)).log (by norm_num [Pi.div_apply]) using 1
      norm_num;ring
    have l : Tendsto (fun n : ℕ => (((n+1:ℕ):ℝ))⁻¹) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)),?_⟩
      exact Eventually.of_forall (fun n : ℕ => show 0 < (((n+1:ℕ):ℝ))⁻¹ by positivity)
    have z : g 0=0 := by norm_num [g]
    rw [← exp_log (sqrt_pos_of_pos p),log_sqrt p.le]
    apply ((Real.continuous_exp.continuousAt.tendsto.comp (d.tendsto_slope_zero_right.comp l)).mul_const V).congr'
    filter_upwards with n
    simp only [Function.comp_apply,zero_add,z,sub_zero,smul_eq_mul,inv_inv,exp_nat_mul]
    have e : g (((n+1:ℕ):ℝ)⁻¹)=log (2*q n/(1+q n)) := by simp [g,q,div_eq_mul_inv]
    have j := hp n
    rw [e,exp_log (by positivity)]

end Cascade

-- 498:52-499:24 Fig. 8.3: the damaged depth must not exceed remaining stock δ. Among admissible depths the largest rate is ψ(δ).
theorem exercise_8_4_10_a (ψ : ℝ → ℝ) (h : MonotoneOn ψ (Ici 0)) (δ : ℝ) (hd : 0 ≤ δ) :
    IsGreatest (ψ '' Icc 0 δ) (ψ δ) := ⟨⟨δ,right_mem_Icc.mpr hd,rfl⟩,by rintro _ ⟨s,hs,rfl⟩; exact h hs.1 hd hs.2⟩

-- 499:25-26 In the remaining-stock parametrization elapsed time increases with removed thickness; integrating −1/ψ gives total duration.
theorem exercise_8_4_10_b (H : ℝ) (ψ T : ℝ → ℝ) (h : ∀ d ∈ uIcc 0 H, HasDerivAt T (-(1/ψ d)) d)
    (i : IntervalIntegrable (fun d => 1/ψ d) volume 0 H) : T 0 - T H = ∫ d in (0:ℝ)..H, 1/ψ d := by
  have e := integral_eq_sub_of_hasDerivAt h i.neg; rw [intervalIntegral.integral_neg] at e; linarith

-- 499:27-31 Linear positive-slope law yields exponentially decreasing feed from its initial maximum and δ′=−s.
theorem exercise_8_4_10_c (H s rate t : ℝ) (hl : 0<rate) : let u := fun t => (s+rate*H)*Real.exp (-rate*t)
    let δ := fun t => (u t-s)/rate
    δ 0 = H ∧ s+rate*δ t = u t ∧ HasDerivAt δ (-u t) t := by
  intro u δ; refine ⟨by simp [δ,u];field_simp,by unfold δ;field_simp;ring,?_⟩
  convert! (((((hasDerivAt_id' t).const_mul (-rate)).exp.const_mul (s+rate*H)).sub_const s).div_const rate) using 1
  unfold u; field_simp <;> ring

-- 499:32-500:9 Geometric area under the reciprocal speed curve on the remaining-stock interval.
theorem exercise_8_4_10_d (H : ℝ) (h : 0 ≤ H) (ψ : ℝ → ℝ) : (∫ d in (0:ℝ)..H, 1/ψ d) = ∫ d in Ioc 0 H, 1/ψ d := integral_of_le h

-- 500:10-12 Each step loses the area between the upper rectangle and the reciprocal speed curve.
theorem exercise_8_4_10_e (u v : ℝ) (h : u≤v) (g : ℝ → ℝ) (hg : AntitoneOn g (Icc u v)) (hi : IntervalIntegrable g volume u v) :
    (v-u)*g u-(∫ t in u..v, g t) = (∫ t in u..v, g u-g t) ∧ 0 ≤ ∫ t in u..v, g u-g t := by
  exact ⟨by rw [integral_sub intervalIntegrable_const hi];simp,
    integral_nonneg h fun t ht => sub_nonneg.mpr (hg (left_mem_Icc.mpr h) ht ht.1)⟩

-- 500:13-27 At an interior minimizing switch, differentiate its two adjacent rectangles, with g=1/ψ differentiable there. The rate on each step is fixed by its lower endpoint.
theorem exercise_8_4_10_f_corrected (g : ℝ → ℝ) (l x r d : ℝ) (h : HasDerivAt g d x)
    (hm : IsLocalMin (fun t => (r-t)*g t+(t-l)*g l) x) : g l-g x = d*(x-r) := by
  have e := hm.hasDerivAt_eq_zero ((((hasDerivAt_id' x).const_sub r).mul h).add
    (((hasDerivAt_id' x).sub_const l).mul_const (g l)))
  linarith

theorem exercise_8_4_10_f_obstruction :
    IsLocalMin (fun x : ℝ => (3-x)*(1/(1+x))+x) 1 ∧
    (1:ℝ)-1/2 ≠ -(-(1/4))*(1-3) := by
  refine ⟨?_,by norm_num⟩
  filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with x hx
  change 0 < x at hx
  field_simp; nlinarith [sq_nonneg (x-1)]

abbrev ClosedBoxFactors := @exercise_8_4_5_d
abbrev SwitchSignFailure := @exercise_8_4_10_f_obstruction

-- 500:28-35 For g(t)=1/(s+λt) adjacent shifted switching points have equal ratios.
theorem exercise_8_4_10_g (s rate l x r : ℝ) (hs : 0<s) (h : 0<rate) (hl : 0≤l) (hx : 0≤x)
    (e : 1/(s+rate*l)-1/(s+rate*x) = -rate/(s+rate*x)^2*(x-r)) :
    (s/rate+x)/(s/rate+l) = (s/rate+r)/(s/rate+x) := by
  field_simp at e ⊢; nlinarith

-- 500:36-37 Velocities transform by the invertible coordinate map.
theorem exercise_8_4_11_a (L : Point m ≃L[ℝ] Point m) {c : ℝ → Point m} {v : Point m} (h : HasDerivAt c v 0) :
    HasDerivAt (L ∘ c) (L v) 0 := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h

-- 500:38-39 Changing base coordinates preserves the height assigned to a transformed displacement.
theorem exercise_8_4_11_b (g : Point m → ℝ) (x v : Point m) (h : DifferentiableAt ℝ g x) (L : Point m ≃L[ℝ] Point m) :
    fderiv ℝ (g ∘ L.symm) (L x) (L v) = fderiv ℝ g x v := by
  rw [(show HasFDerivAt g (fderiv ℝ g x) (L.symm (L x)) by simpa using h.hasFDerivAt).comp
    (L x) L.symm.toContinuousLinearMap.hasFDerivAt |>.fderiv]; simp

-- 500:40-43 A full ambient linear equivalence sends every curve on a graph and its velocity to the transformed graph and tangent, with converse by the inverse.
theorem exercise_8_4_11_c (L : (Point m × ℝ) ≃L[ℝ] (Point m × ℝ)) (S : Set (Point m × ℝ)) (p v : Point m × ℝ) :
    (∃ c : ℝ → Point m × ℝ, c 0 = p ∧ (∀ᶠ t in 𝓝 0, c t ∈ S) ∧ HasDerivAt c v 0) ↔
    ∃ c : ℝ → Point m × ℝ, c 0 = L p ∧ (∀ᶠ t in 𝓝 0, c t ∈ L '' S) ∧ HasDerivAt c (L v) 0 := by
  constructor
  · rintro ⟨c,h,e,d⟩; exact ⟨L ∘ c,by simp [h],e.mono fun t ht => ⟨_,ht,rfl⟩,L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ d⟩
  · rintro ⟨c,h,e,d⟩; refine ⟨L.symm ∘ c,by simp [h],?_,by simpa using L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d⟩
    filter_upwards [e] with t ht; obtain ⟨y,hy,b⟩ := ht; simp [← b,hy]

-- 500:44-49 Orthonormal frames give identical second differential traces under orthogonal changes.
theorem exercise_8_4_11_d (g : Point m → ℝ) (x : Point m) (u v : OrthonormalBasis (Fin m) ℝ (Point m)) :
    (∑ i, iteratedFDeriv ℝ 2 g x ![u i,u i]) = ∑ i, iteratedFDeriv ℝ 2 g x ![v i,v i] := by
  exact congrFun ((InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g u).symm.trans
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g v)) x

abbrev UniformSlices := @exercise_8_4_5_a
abbrev ContinuousParameterIntegral := @exercise_8_4_5_b
abbrev DilatedBox := @exercise_8_4_5_c
abbrev BallRolle := @exercise_8_4_6
abbrev LineMinimumTrap := @exercise_8_4_7
abbrev SquaredDiscrepancy := @p497_l16
abbrev AffineNormalEquations := @exercise_8_4_8_a
abbrev TemperatureObservations := @table_8_1
abbrev DesignColumns := @exercise_8_4_8_b
abbrev LogDesign := @exercise_8_4_8_c
abbrev TemperatureFit := @exercise_8_4_8_d
abbrev EscapingIntermediateMass := @exercise_8_4_9_a
abbrev GeometricChainMaximum := @exercise_8_4_9_b_corrected
abbrev OptimalSpeedLimit := @exercise_8_4_9_c
abbrev NegativeMassPole := @exercise_8_4_9_b_obstruction
abbrev GrindingEnvelope := @exercise_8_4_10_a
abbrev RemovalTime := @exercise_8_4_10_b
abbrev ExponentialFeed := @exercise_8_4_10_c
abbrev ReciprocalArea := @exercise_8_4_10_d
abbrev StaircaseLoss := @exercise_8_4_10_e
abbrev SwitchingEquation := @exercise_8_4_10_f_corrected
abbrev ShiftedGeometric := @exercise_8_4_10_g
abbrev TangentCovariance := @exercise_8_4_11_a
abbrev BaseChartTangent := @exercise_8_4_11_b
abbrev AmbientChartTangent := @exercise_8_4_11_c
abbrev OrthogonalTrace := @exercise_8_4_11_d

end
end Zorich.MathematicalAnalysis1.Chapter08

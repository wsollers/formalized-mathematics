import Trench.IntroductionToRealAnalysis.Chapter04.Rearranging
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Pairing

/-! Sums of series of real numbers in their given order: the facts that Sections
4.3 to 4.5 need before the numbered results. -/

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04.Ordered
open Filter Finset Rearranging
open scoped Topology
variable {a b : ℕ → ℝ} {x y : ℝ}

abbrev OrderedSum (a : ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun n => ∑ k ∈ range n, a k) atTop (𝓝 x)
abbrev Conv (a : ℕ → ℝ) : Prop := ∃ x, OrderedSum a x
abbrev AbsolutelyConvergent (a : ℕ → ℝ) : Prop := Conv fun n => |a n|
abbrev NonabsolutelyConvergent (a : ℕ → ℝ) : Prop := Conv a ∧ ¬AbsolutelyConvergent a
abbrev index (n : ℕ) : ℝ := (n:ℝ)+1
abbrev next (n : ℕ) : ℝ := ((n+2:ℕ):ℝ)
abbrev ratio (a : ℕ → ℝ) (n : ℕ) := a (n+1)/a n
abbrev root (a : ℕ → ℝ) (n : ℕ) : ℝ := a n^(index n)⁻¹
abbrev lower (f : ℕ → ℝ) := liminf (fun k => (f k : EReal)) atTop
abbrev upper (f : ℕ → ℝ) := limsup (fun k => (f k : EReal)) atTop
abbrev alternating (a : ℕ → ℝ) (n : ℕ) : ℝ := (-1)^n*a n
abbrev altPrefix (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, alternating a i
abbrev FormalProduct (a b : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range (k+1), a i*b (k-i)

theorem indexPos (n : ℕ) : 0 < index n := by positivity
theorem indexTop : Tendsto index atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem nonneg (p : ∀ n, 0 ≤ a n) : Conv a ↔ Summable a :=
  ⟨fun ⟨_,h⟩ => ((hasSum_iff_tendsto_nat_of_nonneg p _).mpr h).summable,
    fun h => ⟨_,h.hasSum.tendsto_sum_nat⟩⟩
theorem absolute : AbsolutelyConvergent a ↔ Summable a :=
  (nonneg fun _ => abs_nonneg _).trans summable_abs_iff
theorem vanish (h : OrderedSum a x) : Tendsto a atTop (𝓝 0) := by
  simpa [sum_range_succ] using (h.comp (tendsto_add_atTop_nat 1)).sub h

theorem tails (h : OrderedSum a x) (ε : ℝ) (p : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ y, OrderedSum (fun k => a (n+k)) y ∧ |y| < ε := by
  obtain ⟨N,t⟩ := Metric.tendsto_atTop.mp h ε p
  refine ⟨N,fun n hn => ⟨x-∑ k ∈ range n, a k,?_,by rw [abs_sub_comm]; exact t n hn⟩⟩
  refine ((h.comp (tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id)).sub_const
    (∑ k ∈ range n, a k)).congr fun k => ?_
  simp [sum_range_add]

theorem succession (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (r : ∀ᶠ n in atTop, ratio a n ≤ ratio b n) (h : Conv b) : Conv a := by
  obtain ⟨N,e⟩ := eventually_atTop.mp r
  have k := (summable_nat_add_iff N).mpr ((nonneg fun n => (hb n).le).mp h)
  refine (nonneg fun n => (ha n).le).mpr ((summable_nat_add_iff N).mp
    (.of_nonneg_of_le (fun n => (ha _).le) (fun n => ?_) (k.mul_left (a N/b N))))
  induction n with
  | zero => simp [(hb N).ne']
  | succ n ih =>
    have := (div_le_div_iff₀ (ha _) (hb _)).mp (e (n+N) (by omega))
    rw [div_mul_eq_mul_div,le_div_iff₀ (hb N)] at ih ⊢
    rw [show n+1+N = n+N+1 by omega]
    refine le_of_mul_le_mul_right ?_ (hb (n+N))
    calc a (n+N+1)*b N*b (n+N) = a (n+N+1)*b (n+N)*b N := by ring
      _ ≤ b (n+N+1)*a (n+N)*b N := mul_le_mul_of_nonneg_right this (hb N).le
      _ = b (n+N+1)*(a (n+N)*b N) := by ring
      _ ≤ b (n+N+1)*(a N*b (n+N)) := mul_le_mul_of_nonneg_left ih (hb _).le
      _ = _ := by ring

theorem upperRatio (ha : ∀ n, 0 < a n) (h : upper (ratio a) < 1) : Conv a := by
  obtain ⟨r,l,u⟩ := EReal.exists_between_coe_real h
  refine (nonneg fun n => (ha n).le).mpr (summable_of_ratio_norm_eventually_le
    (EReal.coe_lt_coe_iff.mp (u : (r:EReal) < ((1:ℝ):EReal))) ?_)
  filter_upwards [eventually_lt_of_limsup_lt l] with n e
  rw [Real.norm_of_nonneg (ha _).le,Real.norm_of_nonneg (ha _).le]
  exact ((div_lt_iff₀ (ha n)).mp (EReal.coe_lt_coe_iff.mp e)).le

theorem lowerRatio (ha : ∀ n, 0 < a n) (h : 1 < lower (ratio a)) :
    ¬Conv a ∧ Tendsto a atTop atTop := by
  obtain ⟨r,l,u⟩ := EReal.exists_between_coe_real h
  obtain ⟨N,e⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf u)
  have t : Tendsto a atTop atTop := (tendsto_add_atTop_iff_nat N).mp
    (tendsto_atTop_of_geom_le (ha _) (EReal.coe_lt_coe_iff.mp (l : ((1:ℝ):EReal) < r)) fun n => by
      have := ((lt_div_iff₀ (ha _)).mp (EReal.coe_lt_coe_iff.mp (e (n+N) (by omega)))).le
      rwa [show n+1+N = n+N+1 by omega])
  exact ⟨fun ⟨_,s⟩ => not_tendsto_nhds_of_tendsto_atTop t _ (vanish s),t⟩

theorem powers (p : ℝ) : Conv (fun n => 1/index n^p) ↔ 1 < p := by
  rw [nonneg fun n => by positivity,← Real.summable_one_div_nat_rpow,
    ← summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^p) 1]
  simp
theorem harmonic : ¬Conv (fun n => 1/index n) := by
  simpa using mt (powers 1).mp (lt_irrefl _)

theorem witness (k : ℕ) : let w := fun n => (1/index n)^k
    (∀ n, 0 < w n) ∧ lower (ratio w) = 1 ∧ upper (ratio w) = 1 ∧ upper (root w) = 1 := by
  intro w
  have p (n) : 0 < w n := by positivity
  have r : Tendsto (ratio w) atTop (𝓝 1) := by
    have : Tendsto (fun n => (1-1/index (n+1))^k) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
        (indexTop.comp (tendsto_add_atTop_nat 1)))).pow k
    refine this.congr fun n => ?_
    simp only [ratio,w,← div_pow,index,Nat.cast_add_one]
    congr 1; field_simp; ring
  have s : Tendsto (root w) atTop (𝓝 1) := by
    have := ((tendsto_rpow_div.comp indexTop).inv₀ one_ne_zero).pow k
    rw [inv_one,one_pow] at this
    refine this.congr fun n => ?_
    simp only [root,w,Function.comp_apply,one_div]
    rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (by positivity),
      mul_comm,Real.rpow_mul (by positivity),Real.inv_rpow (by positivity),
      Real.inv_rpow (by positivity),Real.inv_rpow (by positivity)]
  exact ⟨p,(EReal.tendsto_coe.mpr r).liminf_eq,(EReal.tendsto_coe.mpr r).limsup_eq,
    (EReal.tendsto_coe.mpr s).limsup_eq⟩
theorem witnessConv (k : ℕ) : Conv (fun n => (1/index n)^k) ↔ 1 < k := by
  simpa using powers k

theorem ratioBoundary :
    (∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ lower (ratio a) ≤ 1 ∧ 1 ≤ upper (ratio a) ∧ Conv a) ∧
    (∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ lower (ratio b) ≤ 1 ∧ 1 ≤ upper (ratio b) ∧ ¬Conv b) :=
  ⟨⟨_,(witness 2).1,(witness 2).2.1.le,(witness 2).2.2.1.ge,(witnessConv 2).mpr (by norm_num)⟩,
    ⟨_,(witness 1).1,(witness 1).2.1.le,(witness 1).2.2.1.ge,mt (witnessConv 1).mp (by norm_num)⟩⟩
theorem rootBoundary :
    (∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ upper (root a) = 1 ∧ Conv a) ∧
    (∃ b : ℕ → ℝ, (∀ n, 0 < b n) ∧ upper (root b) = 1 ∧ ¬Conv b) :=
  ⟨⟨_,(witness 2).1,(witness 2).2.2.2,(witnessConv 2).mpr (by norm_num)⟩,
    ⟨_,(witness 1).1,(witness 1).2.2.2,mt (witnessConv 1).mp (by norm_num)⟩⟩

theorem parts (a b : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), a i*b i =
      (∑ i ∈ range n, (∑ j ∈ range (i+1), a j)*(b i-b (i+1))) + (∑ j ∈ range (n+1), a j)*b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun i => (∑ j ∈ range (i+1), a j)*(b i-b (i+1))) n,
      sum_range_succ a (n+1)]; ring

theorem dirichlet {M : ℝ} (hb : Antitone b) (h0 : Tendsto b atTop (𝓝 0))
    (ha : ∀ n, |∑ i ∈ range n, a i| ≤ M) : Conv fun i => a i*b i := by
  obtain ⟨s,t⟩ := cauchySeq_tendsto_of_complete
    (hb.cauchySeq_series_mul_of_tendsto_zero_of_bounded (z := a) h0 ha)
  exact ⟨s,t.congr fun n => sum_congr rfl fun i _ => mul_comm (b i) (a i)⟩

theorem leibniz (ha : Antitone a) (h0 : Tendsto a atTop (𝓝 0)) :
    ∃ s, OrderedSum (alternating a) s ∧ ∀ n, s ∈ Set.uIcc (altPrefix a n) (altPrefix a (n+1)) := by
  obtain ⟨s,t⟩ := ha.tendsto_alternating_series_of_tendsto_zero h0
  have l := ha.alternating_series_le_tendsto t
  have u := ha.tendsto_le_alternating_series t
  refine ⟨s,t,fun n => Set.mem_uIcc.mpr ?_⟩
  obtain ⟨k,rfl|rfl⟩ := n.even_or_odd'
  · exact .inl ⟨l k,u k⟩
  · exact .inr ⟨l (k+1),u k⟩

theorem alternatingPowers (p : ℝ) :
    let a := alternating (fun n => 1/index n^p)
    (Conv (fun n => |a n|) ↔ 1 < p) ∧ (Conv a ↔ 0 < p) ∧
    ((Conv a ∧ ¬Conv (fun n => |a n|)) ↔ 0 < p ∧ p ≤ 1) := by
  intro a
  have e (n) : |a n| = 1/index n^p := by
    have : 0 < index n^p := Real.rpow_pos_of_pos (indexPos n) _
    simp [a,abs_mul,abs_of_pos this]
  have A : Conv (fun n => |a n|) ↔ 1 < p := by simp_rw [e]; exact powers p
  have B : Conv a ↔ 0 < p := by
    refine ⟨fun ⟨s,t⟩ => by_contra fun h => ?_,fun h => ?_⟩
    · have v := (vanish t).abs
      simp_rw [e,abs_zero] at v
      refine absurd (ge_of_tendsto' v fun n => ?_) (not_le.mpr one_pos)
      exact (one_le_div (Real.rpow_pos_of_pos (indexPos n) _)).mpr
        (Real.rpow_le_one_of_one_le_of_nonpos (by simp [index]) (not_lt.mp h))
    · obtain ⟨s,t,_⟩ := leibniz (a := fun n => 1/index n^p) (fun m n k => by
        have : index m ≤ index n := by simpa [index] using k
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (indexPos m) _)
          (Real.rpow_le_rpow (indexPos m).le this h.le))
        (tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop h).comp indexTop))
      exact ⟨s,t⟩
  exact ⟨A,B,by rw [A,B,not_lt]⟩

theorem unitSigns : (∀ n, |∑ k ∈ range n, (-1:ℝ)^k| ≤ 1) ∧ ¬Conv (fun k => (-1:ℝ)^k) := by
  refine ⟨fun n => by rw [neg_one_geom_sum]; split <;> simp,fun ⟨_,t⟩ => ?_⟩
  simpa using tendsto_nhds_unique (vanish t).abs
    (tendsto_const_nhds.congr fun n => (abs_neg_one_pow n).symm)

theorem bothEscape (h : OrderedSum a x) (n : ¬AbsolutelyConvergent a) :
    ¬Summable (pos a) ∧ ¬Summable (neg a) ∧ Tendsto a atTop (𝓝 0) := by
  have d := diff a
  have e : (fun n => pos a n-a n) = neg a := funext fun n => by linarith [congrFun d n]
  have f : (fun n => neg a n+a n) = pos a := funext fun n => by linarith [congrFun d n]
  have k : ¬(Summable (pos a) ∧ Summable (neg a)) := fun s =>
    n (absolute.mpr (d ▸ s.1.sub s.2))
  refine ⟨fun s => k ⟨s,(nonneg (a := neg a) fun _ => le_max_right _ _).mp ?_⟩,
    fun s => k ⟨(nonneg (a := pos a) fun _ => le_max_right _ _).mp ?_,s⟩,vanish h⟩
  · rw [← e]; exact ⟨_,by simpa [OrderedSum] using s.hasSum.tendsto_sum_nat.sub h⟩
  · rw [← f]; exact ⟨_,by simpa [OrderedSum,sum_add_distrib] using s.hasSum.tendsto_sum_nat.add h⟩

theorem extremes (h : OrderedSum a x) (n : ¬AbsolutelyConvergent a) (α β : EReal) (k : α ≤ β) :
    ∃ σ : Equiv.Perm ℕ, liminf (fun n => (sums (a ∘ σ) n : EReal)) atTop = α ∧
      limsup (fun n => (sums (a ∘ σ) n : EReal)) atTop = β :=
  let ⟨p,q,t⟩ := bothEscape h n
  prescribe p q t k
theorem everyOrder (h : ∀ σ : Equiv.Perm ℕ, OrderedSum (a ∘ σ) x) : AbsolutelyConvergent a := by
  by_contra n
  obtain ⟨p,q,_⟩ := bothEscape (h (Equiv.refl _)) n
  obtain ⟨σ,t⟩ := toTop p q
  exact not_tendsto_nhds_of_tendsto_atTop t _ (h σ)

theorem insertion {f : ℕ → ℕ} (m : StrictMono f) (i : ∀ i, b (f i) = a i)
    (o : ∀ j ∉ Set.range f, b j = 0) (x : ℝ) : OrderedSum a x ↔ OrderedSum b x := by
  have part (n k : ℕ) (l : ∀ i < k, f i < n) (u : ∀ i, f i < n → i < k) :
      ∑ j ∈ range n, b j = ∑ j ∈ range k, a j := by
    symm
    rw [← sum_congr rfl fun j _ => i j,← sum_image (f := b) m.injective.injOn]
    refine sum_subset (image_subset_iff.mpr fun j hj => mem_range.mpr (l j (mem_range.mp hj)))
      fun j hj hn => o j ?_
    rintro ⟨t,rfl⟩
    exact hn (mem_image_of_mem f (mem_range.mpr (u t (mem_range.mp hj))))
  have E (n : ℕ) : ∃ k, n ≤ f k := ⟨n,m.le_apply⟩
  constructor <;> intro h
  · have g : Tendsto (fun n => Nat.find (E n)) atTop atTop := tendsto_atTop.mpr fun k =>
      eventually_atTop.mpr ⟨f k,fun n hn => m.le_iff_le.mp (hn.trans (Nat.find_spec (E n)))⟩
    exact (h.comp g).congr fun n => (part n _ (fun j hj => not_le.mp (Nat.find_min (E n) hj))
      fun j hj => m.lt_iff_lt.mp (hj.trans_le (Nat.find_spec (E n)))).symm
  · exact (h.comp m.tendsto_atTop).congr fun n => part _ n (fun j hj => m hj) fun j hj =>
      m.lt_iff_lt.mp hj

theorem enumerated (h : HasSum a x) (k : HasSum b y) (e : ℕ ≃ ℕ × ℕ) :
    OrderedSum (fun i => a (e i).1*b (e i).2) (x*y) ∧
    HasSum (fun i => |a (e i).1*b (e i).2|) ((∑' i, |a i|)*∑' j, |b j|) := by
  have s := h.summable.abs.hasSum.mul k.summable.abs.hasSum (summable_mul_of_summable_norm
    (f := fun i => |a i|) (g := fun i => |b i|) (by simpa using h.summable.abs)
    (by simpa using k.summable.abs))
  have t := h.mul k (summable_mul_of_summable_norm (by simpa using h.summable.abs)
    (by simpa using k.summable.abs))
  exact ⟨(e.hasSum_iff.mpr t).tendsto_sum_nat,by simpa [Function.comp_def,abs_mul] using e.hasSum_iff.mpr s⟩

theorem squares (a b : ℕ → ℝ) :
    ∃ e : ℕ ≃ ℕ × ℕ, (∀ m j, j < m → e (m^2+j) = (m,j)) ∧
      (∀ m i, i ≤ m → e (m^2+m+i) = (i,m)) ∧ ∀ n,
      (∑ k ∈ range (n^2), a (e k).1*b (e k).2) =
        (∑ i ∈ range n, a i)*(∑ j ∈ range n, b j) := by
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm.trans (Equiv.prodComm _ _)
  have p (m j : ℕ) (h : j < m) : e (m^2+j) = (m,j) := by
    rw [← Equiv.eq_symm_apply]; simp [e,Nat.pair,h,sq]
  have q (m i : ℕ) (h : i ≤ m) : e (m^2+m+i) = (i,m) := by
    rw [← Equiv.eq_symm_apply]; simp [e,Nat.pair,h.not_gt,sq]
  refine ⟨e,p,q,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have u : ∑ j ∈ range n, a (e (n^2+j)).1*b (e (n^2+j)).2 = a n*∑ j ∈ range n, b j := by
      rw [mul_sum]; exact sum_congr rfl fun j hj => by rw [p n j (mem_range.mp hj)]
    have v : ∑ i ∈ range (n+1), a (e (n^2+n+i)).1*b (e (n^2+n+i)).2 = (∑ i ∈ range (n+1), a i)*b n := by
      rw [sum_mul]; exact sum_congr rfl fun i hi => by rw [q n i (Nat.lt_succ_iff.mp (mem_range.mp hi))]
    rw [show (n+1)^2 = n^2+n+(n+1) by ring,sum_range_add,sum_range_add,ih,u,v,
      sum_range_succ,sum_range_succ]; ring

theorem damped (h : OrderedSum a x) {r : ℝ} (p : |r| < 1) : Summable fun n => ‖a n*r^n‖ := by
  refine .of_norm_bounded_eventually_nat (summable_geometric_of_lt_one (abs_nonneg r) p) ?_
  filter_upwards [(vanish h).abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1))] with n e
  rw [norm_norm,norm_mul,norm_pow]
  exact mul_le_of_le_one_left (by positivity) e.le
theorem nearOne : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ |r| < 1 := by
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r h
  exact ⟨h.1,by rw [abs_of_pos h.1]; exact h.2⟩

theorem productValue {z : ℝ} (ha : OrderedSum a x) (hb : OrderedSum b y)
    (hc : OrderedSum (FormalProduct a b) z) : z = x*y := by
  refine tendsto_nhds_unique (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hc)
    (((Real.tendsto_tsum_powerSeries_nhdsWithin_lt ha).mul
      (Real.tendsto_tsum_powerSeries_nhdsWithin_lt hb)).congr' ?_)
  filter_upwards [nearOne] with r p
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (damped ha p.2) (damped hb p.2)]
  refine tsum_congr fun n => ?_
  rw [sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [← pow_mul_pow_sub r (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring

theorem geometricSquare (x s : ℝ) :
    OrderedSum (fun k => ((k:ℝ)+1)*x^k) s ↔ |x| < 1 ∧ s = 1/(1-x)^2 := by
  have h (p : |x| < 1) : OrderedSum (fun k => ((k:ℝ)+1)*x^k) (1/(1-x)^2) := by
    simpa using (hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := x) p).tendsto_sum_nat
  refine ⟨fun t => ?_,fun ⟨p,e⟩ => e ▸ h p⟩
  have p : |x| < 1 := by
    by_contra! k
    have v := (vanish t).abs
    rw [abs_zero] at v
    refine absurd (ge_of_tendsto' v fun n => ?_) (not_le.mpr one_pos)
    rw [abs_mul,abs_pow,abs_of_pos (indexPos n)]
    exact one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ k)
  exact ⟨p,tendsto_nhds_unique t (h p)⟩

theorem logTwo : OrderedSum (fun n => (-1:ℝ)^n/((n:ℝ)+1)) (Real.log 2) := by
  obtain ⟨l,t⟩ := (alternatingPowers 1).2.1.mpr one_pos
  have h : OrderedSum (fun n => (-1:ℝ)^n/((n:ℝ)+1)) l := by
    simpa [alternating,index,div_eq_mul_inv] using t
  have u := (Real.tendsto_tsum_powerSeries_nhdsWithin_lt h).mul
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (1:ℝ))))
  have v : Tendsto (fun r : ℝ => Real.log (1+r)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    have : ContinuousAt (fun r : ℝ => Real.log (1+r)) 1 :=
      (by fun_prop : ContinuousAt (fun r : ℝ => 1+r) 1).log (by norm_num)
    simpa [ContinuousAt,one_add_one_eq_two] using this.tendsto.mono_left nhdsWithin_le_nhds
  refine (tendsto_nhds_unique v (u.congr' ?_)) ▸ by simpa using h
  filter_upwards [nearOne] with r p
  have := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -r) (by rw [abs_neg]; exact p.2)).tsum_eq
  rw [sub_neg_eq_add] at this
  rw [← neg_neg (Real.log _),← this,id,← tsum_mul_right,← tsum_neg]
  refine tsum_congr fun n => ?_
  rw [pow_succ,neg_pow r n]; ring

theorem expCoefficients (x y : ℝ) :
    FormalProduct (fun n => x^n/n.factorial) (fun n => y^n/n.factorial) =
      fun n => (x+y)^n/n.factorial := by
  ext n
  simp only [FormalProduct]
  rw [add_pow,sum_div]
  refine sum_congr rfl fun k hk => ?_
  rw [Nat.cast_choose ℝ (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  field_simp
theorem expProduct (x y : ℝ) :
    (∑' n : ℕ, (x+y)^n/n.factorial) =
      (∑' n : ℕ, x^n/n.factorial)*(∑' n : ℕ, y^n/n.factorial) ∧
    Real.exp (x+y) = Real.exp x*Real.exp y := by
  have e (z : ℝ) : ∑' n : ℕ, z^n/n.factorial = Real.exp z := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  simp_rw [e]; exact ⟨Real.exp_add x y,Real.exp_add x y⟩

theorem logScale {t : ℝ} (p : 0 < t) :
    Summable (fun n : ℕ => 1/((n:ℝ)*Real.log n^t)) ↔ 1 < t := by
  have q (k : ℕ) (h : 2 ≤ k) : 0 < (k:ℝ) ∧ 0 < Real.log k :=
    ⟨by positivity,Real.log_pos (by exact_mod_cast h)⟩
  rw [← summable_condensed_iff_of_eventually_nonneg]
  · rw [← Real.summable_one_div_nat_rpow,
      ← summable_mul_right_iff (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) t).ne']
    refine summable_congr fun k => ?_
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.mul_rpow (by positivity) (Real.log_pos one_lt_two).le]
    field_simp
  · exact Eventually.of_forall fun n => by
      have := Real.log_natCast_nonneg n
      simp only [Pi.zero_apply]; positivity
  · filter_upwards [eventually_ge_atTop 2] with k h
    obtain ⟨u,v⟩ := q k h
    have w : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by simp
    exact one_div_le_one_div_of_le (mul_pos u (Real.rpow_pos_of_pos v _))
      (mul_le_mul w (Real.rpow_le_rpow v.le (Real.log_le_log u w) p.le) (by positivity) (by positivity))

theorem logPowers (s t : ℝ) :
    Conv (fun n => 1/(next n^s*Real.log (next n)^t)) ↔ 1 < s ∨ (s = 1 ∧ 1 < t) := by
  have l : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have nn (s t : ℝ) (n : ℕ) : 0 ≤ 1/((n:ℝ)^s*Real.log n^t) := by
    have := Real.log_natCast_nonneg n
    positivity
  rw [nonneg fun n => nn s t (n+2),summable_nat_add_iff (f := fun n : ℕ => 1/((n:ℝ)^s*Real.log n^t)) 2]
  have small (r u : ℝ) (h : 0 < r) : ∀ᶠ n : ℕ in atTop, Real.log n^u ≤ (n:ℝ)^r := by
    filter_upwards [l.eventually ((isLittleO_log_rpow_rpow_atTop u h).bound one_pos)] with n e
    have := Real.log_natCast_nonneg n
    simpa [abs_of_nonneg (Real.rpow_nonneg this u),
      abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg r)] using e
  have good : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) ∧ 1 ≤ Real.log n :=
    (l.eventually_gt_atTop 0).and ((Real.tendsto_log_atTop.comp l).eventually_ge_atTop 1)
  have lift {u v : ℕ → ℝ} (p : ∀ n, 0 ≤ u n) (h : ∀ᶠ n in atTop, u n ≤ v n) (k : Summable v) :
      Summable u := .of_norm_bounded_eventually_nat k (h.mono fun n e => by rwa [Real.norm_of_nonneg (p n)])
  rcases lt_trichotomy s 1 with h|rfl|h
  · simp only [h.not_gt,h.ne,false_and,or_self,iff_false]
    refine fun k => Real.not_summable_one_div_natCast (lift (fun n => by positivity) ?_ k)
    filter_upwards [small (1-s) t (by linarith),good] with n e ⟨p,q⟩
    refine one_div_le_one_div_of_le (mul_pos (Real.rpow_pos_of_pos p _)
      (Real.rpow_pos_of_pos (one_pos.trans_le q) _)) ?_
    calc _ ≤ (n:ℝ)^s*(n:ℝ)^(1-s) := mul_le_mul_of_nonneg_left e (by positivity)
      _ = n := by rw [← Real.rpow_add p]; simp
  · simp only [lt_irrefl,false_or,true_and,Real.rpow_one]
    rcases lt_or_ge 0 t with p|p
    · exact logScale p
    · refine iff_of_false (fun k => ?_) (by linarith)
      refine absurd ((logScale one_pos).mp (lift (fun n => by simpa using nn 1 1 n) ?_ k)) (lt_irrefl _)
      filter_upwards [good] with n ⟨u,v⟩
      exact one_div_le_one_div_of_le (mul_pos u (Real.rpow_pos_of_pos (one_pos.trans_le v) _))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le v (by linarith)) u.le)
  · refine iff_of_true (lift (nn s t) ?_ (Real.summable_one_div_nat_rpow.mpr
      (show 1 < (s+1)/2 by linarith))) (.inl h)
    filter_upwards [small ((s-1)/2) (-t) (by linarith),good] with n e ⟨p,q⟩
    rw [Real.rpow_neg (by linarith)] at e
    rw [one_div,one_div,mul_inv,← Real.rpow_neg p.le,← Real.rpow_neg p.le]
    calc _ ≤ (n:ℝ)^(-s)*(n:ℝ)^((s-1)/2) := mul_le_mul_of_nonneg_left e (by positivity)
      _ = _ := by rw [← Real.rpow_add p]; congr 1; ring
theorem logThreshold (t : ℝ) : Conv (fun n => 1/(next n*Real.log (next n)^t)) ↔ 1 < t := by
  simpa using logPowers 1 t

end Trench.IntroductionToRealAnalysis.Chapter04.Ordered

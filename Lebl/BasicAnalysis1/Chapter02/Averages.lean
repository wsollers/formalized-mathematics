import Lebl.BasicAnalysis1.Chapter02.MoreSeries
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology
variable {x : Sequence} {a : ℝ}

def p111_l32 (x : Sequence) (a : ℝ) :=
  Lim (fun n => (n⁻¹ : ℝ) * ∑ i ∈ Finset.range n, prefixSum x (i+1)) a
abbrev Cesaro := p111_l32
theorem exercise_2_6_11_a (h : OrderedSum x a) : Cesaro x a :=
  (p087_l38.mp h).cesaro
abbrev CesaroRegularity := @exercise_2_6_11_a
theorem exercise_2_6_11_b : Cesaro swing (-1/2) := by
  have e (i : ℕ) : prefixSum swing (i+1) = (swing i-1)/2 := by
    induction i with
    | zero => norm_num [prefixSum,swing]
    | succ i ih => rw [remark_2_5_3,ih]; unfold swing; rw [pow_succ _ (i+1)]; ring
  have b : bounded (prefixSum swing) := by
    refine ⟨1,fun i => ?_⟩
    cases i with
    | zero => simp [prefixSum]
    | succ i =>
      rw [e,abs_le]
      obtain ⟨l,u⟩ := abs_le.mp (swingAbs i).le
      constructor <;> linarith
  have t := exercise_2_2_12_a b (show Lim (fun i => (i⁻¹ : ℝ)) 0 from
    tendsto_inv_atTop_nhds_zero_nat)
  have u := (t.sub_const 1).div_const 2
  rw [zero_sub] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [e,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_one]
  unfold prefixSum
  field_simp
abbrev GrandiCesaro := exercise_2_6_11_b

open Classical in
def pulse (n : ℕ) : ℝ :=
  if h : ∃ k : ℕ, k^3 = n then (h.choose : ℝ) else 0
def cubeTerms (i : ℕ) := pulse (i+1) - pulse i
theorem pulseCube (k : ℕ) : pulse (k^3) = k := by
  unfold pulse
  split
  · rename_i h
    exact congrArg (Nat.cast : ℕ → ℝ) (Nat.pow_left_injective (by decide : 3 ≠ 0) h.choose_spec)
  · rename_i h; exact (h ⟨k,rfl⟩).elim
theorem noCubeNext (k : ℕ) (h : 0 < k) : pulse (k^3+1) = 0 := by
  unfold pulse; split
  · rename_i e
    obtain ⟨m,u⟩ := e
    have l : k < m := by
      by_contra! g; have := Nat.pow_le_pow_left g 3; omega
    have v := Nat.pow_le_pow_left l 3
    nlinarith
  · rfl
theorem noCubePrev (k : ℕ) (h : 0 < k) : pulse (k^3-1) = 0 := by
  unfold pulse; split
  · rename_i e
    have p := e.choose_spec
    by_cases z : e.choose = 0
    · simp [z]
    have l : e.choose < k := by
      by_contra! g
      have := Nat.pow_le_pow_left g 3
      have : 0 < k^3 := by positivity
      omega
    have t := Nat.pow_le_pow_left l 3
    have : 0 < e.choose := Nat.pos_of_ne_zero z
    have q : e.choose^3 + 1 = k^3 := by
      have : 0 < k^3 := by positivity
      omega
    nlinarith
  · rfl
theorem pulseSum (n : ℕ) : prefixSum cubeTerms n = pulse n := by
  have e : pulse 0 = 0 := by simpa using pulseCube 0
  unfold prefixSum cubeTerms
  rw [Finset.sum_range_sub,e,sub_zero]
theorem pulseBound (m n : ℕ) (h : n < (m+1)^3) :
    (∑ i ∈ Finset.range n, pulse (i+1)) ≤ (m:ℝ)^2 := by
  let s := (Finset.range n).filter fun i => pulse (i+1) ≠ 0
  have spec (i) (hi : i ∈ s) :
      ∃ k, k < m ∧ (k+1)^3-1 = i ∧ pulse (i+1) ≤ m := by
    obtain ⟨l,g⟩ := Finset.mem_filter.mp hi
    have a := Finset.mem_range.mp l
    unfold pulse at g
    split at g
    · rename_i e
      obtain ⟨k,q⟩ := e
      cases k with
      | zero => simp at q
      | succ k =>
        have b : k < m := by
          by_contra! d
          have : (m+1)^3 ≤ (k+1)^3 := Nat.pow_le_pow_left (Nat.succ_le_succ d) 3
          change (k+1)^3 = i+1 at q
          omega
        exact ⟨k,b,by omega,by rw [← q,pulseCube]; exact_mod_cast Nat.succ_le_of_lt b⟩
    · contradiction
  have sub : s ⊆ (Finset.range m).image (fun k => (k+1)^3-1) := by
    intro i hi
    obtain ⟨k,l,e,_⟩ := spec i hi
    exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr l,e⟩
  have card : s.card ≤ m :=
    (Finset.card_le_card sub).trans (Finset.card_image_le.trans (Finset.card_range m).le)
  calc
    _ = ∑ i ∈ s, pulse (i+1) := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi ne
      by_contra g
      exact ne (Finset.mem_filter.mpr ⟨hi,g⟩)
    _ ≤ ∑ _i ∈ s, (m:ℝ) := Finset.sum_le_sum fun i hi => by
      obtain ⟨_,_,_,e⟩ := spec i hi; exact e
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
theorem exercise_2_6_11_c :
    (∀ k : ℕ, 0 < k → cubeTerms (k^3-1) = k ∧ cubeTerms (k^3) = -(k:ℝ)) ∧
    (∀ i, (∀ k : ℕ, 0 < k → i+1 ≠ k^3 ∧ i ≠ k^3) → cubeTerms i = 0) ∧
    ¬bounded cubeTerms ∧ ¬bounded (prefixSum cubeTerms) ∧ ¬seriesConv cubeTerms ∧
    Cesaro cubeTerms 0 := by
  have v (k : ℕ) (h : 0 < k) : cubeTerms (k^3-1) = k ∧ cubeTerms (k^3) = -(k:ℝ) := by
    have u : 1 ≤ k^3 := Nat.one_le_pow _ _ h
    simp [cubeTerms,Nat.sub_add_cancel u,noCubePrev k h,noCubeNext k h,pulseCube]
  have b : ¬bounded (prefixSum cubeTerms) := by
    rintro ⟨B,g⟩
    obtain ⟨k,h⟩ := exists_nat_gt B
    exact h.not_ge (by have t := g (k^3); rw [pulseSum,pulseCube] at t; simpa using t)
  refine ⟨v,?_,?_,b,fun h => b (proposition_2_1_7 h),?_⟩
  · intro i h
    have z (n) (g : ∀ k : ℕ, 0 < k → n ≠ k^3) : pulse n = 0 := by
      unfold pulse; split
      · rename_i e; by_cases t : e.choose = 0
        · simp [t]
        · exact (g _ (Nat.pos_of_ne_zero t) e.choose_spec.symm).elim
      · rfl
    rw [cubeTerms,z _ (fun k l => (h k l).1),z _ (fun k l => (h k l).2),sub_zero]
  · rintro ⟨B,g⟩
    obtain ⟨k,h⟩ := exists_nat_gt (max B 0)
    obtain ⟨u,l⟩ := max_lt_iff.mp h
    exact u.not_ge (by have t := g (k^3-1); rw [(v k (by exact_mod_cast l)).1] at t; simpa using t)
  · apply definition_2_1_2.mpr
    intro ε e
    obtain ⟨M,hM⟩ := exists_nat_gt (1/ε)
    refine ⟨M^3,fun n hn => ?_⟩
    have f : ∃ k : ℕ, n < (k+1)^3 :=
      ⟨n,by nlinarith [Nat.zero_le (n^3)]⟩
    let m := Nat.find f
    have l : m^3 ≤ n := by
      cases g : m with
      | zero => simp
      | succ k => exact not_lt.mp (Nat.find_min f (show k < m by omega))
    have upper : n < (m+1)^3 := Nat.find_spec f
    have q : M ≤ m := by
      by_contra! g
      exact upper.not_ge ((Nat.pow_le_pow_left (Nat.succ_le_of_lt g) 3).trans hn)
    have t : 1/ε < (m:ℝ) := hM.trans_le (by exact_mod_cast q)
    have p : (0:ℝ) < m := lt_trans (by positivity) t
    have r : (m:ℝ)^3 ≤ n := by exact_mod_cast l
    have u : (0:ℝ) < n := lt_of_lt_of_le (by positivity) r
    simp only [pulseSum,sub_zero]
    have j : 0 ≤ ∑ i ∈ Finset.range n, pulse (i+1) :=
      Finset.sum_nonneg fun i _ => by unfold pulse; split <;> positivity
    rw [abs_of_nonneg (by positivity),inv_mul_lt_iff₀ u]
    apply lt_of_le_of_lt (pulseBound m n upper)
    nlinarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ e).mp t) (pow_pos p 2),
      mul_le_mul_of_nonneg_right r e.le]
abbrev CubicPulseCesaro := exercise_2_6_11_c

theorem exercise_2_6_12 : ∃ x : Sequence, (∀ i, 0 < x i) ∧ Lim x 0 ∧
    ¬Antitone x ∧ ¬seriesConv (alternating x) := by
  let u : Sequence := fun i => (2+swing i)*reciprocal i
  have p (i : ℕ) : 0 < u i := by
    have g := (abs_le.mp (swingAbs i).le).1
    exact mul_pos (by linarith) (one_div_pos.mpr (idxPos _))
  have b : bounded (fun i => 2+swing i) := ⟨3,fun i => by
    have g := abs_add_le 2 (swing i); rw [swingAbs] at g; norm_num at g; exact g⟩
  have t : Lim u 0 := exercise_2_2_12_a b example_2_1_4
  have d : ¬seriesConv (alternating u) := by
    rintro ⟨a,s⟩
    obtain ⟨b,h⟩ := exercise_2_5_8
    have f : (fun i => alternating u i + -2 * alternating reciprocal i) = reciprocal := by
      ext i
      have z : swing i ^ 2 = 1 := by rw [← sq_abs,swingAbs,one_pow]
      unfold alternating u; linear_combination reciprocal i * z
    apply example_2_5_11.2
    exact ⟨_,by rw [← f]; exact addOrdered s (scaleOrdered _ h)⟩
  exact ⟨u,p,t,fun m => d (proposition_2_6_2 m p t),d⟩
abbrev NonmonotoneAlternationFails := exercise_2_6_12
theorem exercise_2_6_13 : seriesConv halfPower ∧ ¬seriesConv (fun i => halfPower i^2) := by
  have e (i : ℕ) : halfPower i ^ 2 = reciprocal i := by
    rw [halfPower,div_pow,Real.sq_sqrt (idxPos i).le,← sq_abs,abs_pow,abs_neg,
      abs_one,one_pow,one_pow]
  exact ⟨example_2_6_6.1.1,by simp only [e]; exact example_2_5_11.2⟩
abbrev SignedSquareDivergence := exercise_2_6_13
theorem exercise_2_6_14 (c : Sequence) {r : ℝ} (h : r ∈ Ioo (0:ℝ) 1) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, 0 < n i) ∧
      ∀ z ∈ Icc (-r) r, absolute (fun i => c i*z^(n i)) := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one h.1.le h.2
  have f (i k : ℕ) : ∃ n > k, |c i| * r^n < ((1:ℝ)/2)^i := by
    have g : Lim (fun n => |c i| * r^n) 0 := by simpa using t.const_mul |c i|
    exact ((eventually_gt_atTop k).and (g.eventually (gt_mem_nhds (by positivity)))).exists
  choose m hm using f
  let n : ℕ → ℕ := Nat.rec (m 0 0) (fun i k => m (i+1) k)
  have d : StrictMono n := strictMono_nat_of_lt_succ fun i => (hm _ _).1
  have v (i) : |c i| * r^(n i) < ((1:ℝ)/2)^i := by
    cases i with
    | zero => exact (hm 0 0).2
    | succ i => exact (hm (i+1) (n i)).2
  refine ⟨n,d,fun i => ((hm 0 0).1.trans_le (d.monotone (Nat.zero_le i))),fun z g =>
    absoluteBridge.mpr (Summable.of_norm_bounded hasSum_geometric_two.summable ?_)⟩
  intro i; rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr g) _)
    (abs_nonneg _)).trans (v i).le
abbrev SparseExponentSelection := @exercise_2_6_14

def p112_l31 (f : ℕ × ℕ → ℝ) (a : ℝ) :=
  ∃ g : Sequence, (∀ i, OrderedSum (fun j => f (i,j)) (g i)) ∧ OrderedSum g a
abbrev IteratedSum := p112_l31
theorem sumRows {f : ℕ × ℕ → ℝ} (t : HasSum f a) : IteratedSum f a :=
  ⟨_,fun i => (t.summable.prod_factor i).hasSum.tendsto_sum_nat,
    (t.prod_fiberwise (fun i => (t.summable.prod_factor i).hasSum)).tendsto_sum_nat⟩
theorem positiveRows {f : ℕ × ℕ → ℝ} (p : ∀ i, 0 ≤ f i) :
    IteratedSum f a ↔ HasSum f a := by
  refine ⟨?_,sumRows⟩
  rintro ⟨g,r,t⟩
  have h (i : ℕ) : HasSum (fun j => f (i,j)) (g i) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun j => p (i,j)) _).mpr (r i)
  have s := (hasSum_iff_tendsto_nat_of_nonneg (f := g)
    (fun i => HasSum.nonneg (fun j => p (i,j)) (h i)) a).mpr t
  have b : Summable f := (summable_prod_of_nonneg p).mpr ⟨fun i => (h i).summable,
    by simpa only [funext fun i => (h i).tsum_eq] using s.summable⟩
  exact ((b.hasSum.prod_fiberwise h).unique s) ▸ b.hasSum
theorem exercise_2_6_15_a (f : ℕ × ℕ → ℝ) (σ : ℕ ≃ ℕ × ℕ) (p : ∀ i, 0 ≤ f i) (a : ℝ) :
    (OrderedSum (f ∘ σ) a ↔ IteratedSum f a) ∧
    (OrderedSum (f ∘ σ) a ↔ IteratedSum (f ∘ Prod.swap) a) := by
  have t : OrderedSum (f ∘ σ) a ↔ HasSum f a :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun i => p (σ i)) _).symm.trans σ.hasSum_iff
  exact ⟨t.trans (positiveRows p).symm,t.trans
    ((Equiv.prodComm ℕ ℕ).hasSum_iff.symm.trans (positiveRows (fun i => p i.swap)).symm)⟩
abbrev TonelliByRowsAndColumns := exercise_2_6_15_a

def rowInfinity (f : ℕ × ℕ → ℝ) :=
  (∃ i, Tendsto (prefixSum (fun j => f (i,j))) atTop atTop) ∨
  ∃ g : Sequence, (∀ i, OrderedSum (fun j => f (i,j)) (g i)) ∧
    Tendsto (prefixSum g) atTop atTop
theorem rowFailure {f : ℕ × ℕ → ℝ} (p : ∀ i, 0 ≤ f i) (h : ¬Summable f) :
    rowInfinity f := by
  by_cases c : ∀ i, seriesConv (fun j => f (i,j))
  · unfold seriesConv at c
    choose g t using c
    have u (i) : 0 ≤ g i :=
      HasSum.nonneg (fun j => p (i,j))
        ((hasSum_iff_tendsto_nat_of_nonneg (fun j => p (i,j)) _).mpr (t i))
    refine .inr ⟨g,t,(p092_l30 u).2.2 ?_⟩
    rintro ⟨s,v⟩
    exact h ((positiveRows p).mp (show IteratedSum f s from ⟨g,t,v⟩)).summable
  · push Not at c
    obtain ⟨i,u⟩ := c
    exact .inl ⟨i,(p092_l30 (fun j => p (i,j))).2.2 u⟩

theorem p112_l34 (f : ℕ × ℕ → ℝ) (σ : ℕ ≃ ℕ × ℕ) (p : ∀ i, 0 ≤ f i)
    (d : ¬seriesConv (f ∘ σ)) :
    Tendsto (prefixSum (f ∘ σ)) atTop atTop ∧ rowInfinity f ∧ rowInfinity (f ∘ Prod.swap) := by
  have h : ¬Summable f := fun g => d (summableOrdered (σ.summable_iff.mpr g))
  exact ⟨(p092_l30 (fun i => p (σ i))).2.2 d,rowFailure p h,
    rowFailure (fun i => p i.swap) (mt (Equiv.prodComm ℕ ℕ).summable_iff.mp h)⟩
abbrev TonelliInfiniteAlternative := p112_l34

theorem exercise_2_6_15_b (f : ℕ × ℕ → ℝ) (σ : ℕ ≃ ℕ × ℕ) (h : absolute (f ∘ σ)) :
    ∃ a, OrderedSum (f ∘ σ) a ∧ IteratedSum f a ∧ IteratedSum (f ∘ Prod.swap) a := by
  obtain ⟨a,t⟩ := proposition_2_5_15 h
  have g : HasSum f a := σ.hasSum_iff.mp (unconditional h t)
  exact ⟨a,t,sumRows g,sumRows ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr g)⟩
abbrev FubiniByRowsAndColumns := @exercise_2_6_15_b

end Lebl.BasicAnalysis1.Chapter02

import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Boundary
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Filter Set Metric FormalMultilinearSeries
open scoped Topology ENNReal NNReal

variable {a b c : ℕ → ℂ} {p z : ℂ} {R : ℝ≥0∞} {f g : ℂ → ℂ}

def value (a : ℕ → ℂ) (p z : ℂ) := ∑' n, Term a p z n

lemma expValue (p : ℂ) (h : R ≤ Radius a) : Expands (value a p) a p R :=
  fun _ hz => p042_l29 (absoluteInside (lt_of_lt_of_le hz h))

theorem exercise_2_3_9 (ha : R ≤ Radius a) (hb : R ≤ Radius b) :
    R ≤ Radius (a+b) ∧ Expands (value a 0 + value b 0) (a+b) 0 R ∧
    ∀ z x y : ℂ, OrderedSum (Term a 0 z) x → OrderedSum (Term b 0 z) y →
      OrderedSum (Term (a+b) 0 z) (x+y) := by
  have add (z x y : ℂ) (u : OrderedSum (Term a 0 z) x) (v : OrderedSum (Term b 0 z) y) :
      OrderedSum (Term (a+b) 0 z) (x+y) := by
    unfold OrderedSum p041_l11 at u v ⊢
    simpa [Term,p041_l06,add_mul,Finset.sum_add_distrib] using u.add v
  refine ⟨?_,fun z hz => add z _ _ (expValue 0 ha z hz) (expValue 0 hb z hz),add⟩
  · unfold Radius p042_l66
    rw [ofScalars_add]
    exact (le_min ha hb).trans (min_radius_le_radius_add _ _)
abbrev AddSeries := @exercise_2_3_9

theorem p045_l14 (h : 1 < R) : ∃ c, Radius c = R := by
  by_cases ht : R = ∞
  · refine ⟨0,?_⟩
    rw [ht]; apply top_unique; apply radiusByTests
    intro r _; simp
  lift R to ℝ≥0 using ht
  have hr : 0 < (R:ℝ) := by exact_mod_cast (zero_lt_one.trans h)
  refine ⟨fun n => ((R:ℂ)⁻¹)^n,ofScalars_radius_eq_of_tendsto ℂ _ (by exact_mod_cast hr.ne') ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  simp [norm_pow,norm_inv,pow_succ]
  field_simp
abbrev PrescribeLargeRadius := @p045_l14

lemma minusRadius (a b : ℕ → ℂ) : min (Radius a) (Radius b) ≤ Radius (a-b) := by
  apply allInside (p := 0)
  intro z hz
  obtain ⟨ha,hb⟩ := lt_min_iff.mp (show ‖z-0‖ₑ < min (Radius a) (Radius b) from hz)
  refine ⟨value a 0 z - value b 0 z,?_⟩
  unfold OrderedSum p041_l11
  simpa [value,Term,p041_l06,sub_mul] using
    ((absoluteInside ha).of_norm.hasSum.sub (absoluteInside hb).of_norm.hasSum).tendsto_sum_nat

theorem exercise_2_3_10 (h : 1 < R) :
    ∃ a b : ℕ → ℂ, Radius a = 1 ∧ Radius b = 1 ∧ Radius (a+b) = R := by
  obtain ⟨c,hc⟩ := p045_l14 h
  let a : ℕ → ℂ := fun _ => 1
  have ha : Radius a = 1 := p043_l17.1
  refine ⟨a,c-a,ha,le_antisymm ?_ ((le_min (h.trans_eq hc.symm).le ha.ge).trans
    (minusRadius c a)),by rw [add_comm,sub_add_cancel,hc]⟩
  by_contra! e
  have k := (lt_min (h.trans_eq hc.symm) e).trans_le (minusRadius c (c-a))
  simp [ha] at k
abbrev ExactCancellationRadius := @exercise_2_3_10

def convolution (a b : ℕ → ℂ) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), a (n-k) * b k

theorem p045_l21 (h : Absolute (Term a 0 z)) (k : Absolute (Term b 0 z)) :
    Absolute (Term (convolution a b) 0 z) ∧
    OrderedSum (Term (convolution a b) 0 z) (value a 0 z * value b 0 z) := by
  have e : Term (convolution a b) 0 z =
      fun n => ∑ i ∈ Finset.range (n+1), Term b 0 z i * Term a 0 z (n-i) := by
    funext n
    simp only [Term,p041_l06,convolution,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have l := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [show (z-0)^n = (z-0)^i*(z-0)^(n-i) by rw [← pow_add,Nat.add_sub_of_le l]]
    ring
  rw [e,mul_comm,value,value,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm k h]
  have s := summable_norm_sum_mul_range_of_summable_norm k h
  exact ⟨s,s.of_norm.hasSum.tendsto_sum_nat⟩
abbrev AbsoluteCauchyProduct := @p045_l21

theorem exercise_2_3_11 (ha : R ≤ Radius a) (hb : R ≤ Radius b) :
    R ≤ Radius (convolution a b) ∧
      Expands (value a 0 * value b 0) (convolution a b) 0 R := by
  have k : Expands (value a 0 * value b 0) (convolution a b) 0 R :=
    fun z hz => (p045_l21 (absoluteInside (lt_of_lt_of_le hz ha))
      (absoluteInside (lt_of_lt_of_le hz hb))).2
  exact ⟨allInside (fun z hz => ⟨_,k z hz⟩),k⟩
abbrev MultiplySeries := @exercise_2_3_11

theorem p045_l26_first (h : a ≠ 0) : ∃ k : ℕ, a k ≠ 0 ∧ ∀ i < k, a i = 0 := by
  classical
  have e : ∃ k, a k ≠ 0 := by
    by_contra! e
    exact h (funext e)
  exact ⟨Nat.find e,Nat.find_spec e,fun i hi => not_ne_iff.mp (Nat.find_min e hi)⟩
abbrev LeastIndexWitness := @p045_l26_first

lemma shiftSeries (h : Expands f a p R) (r : 0 < R) {k : ℕ} (v : ∀ i < k, a i = 0) :
    ∃ g : ℂ → ℂ, Expands g (fun i => a (i+k)) p R ∧ g p = a k ∧
      ∀ w ∈ Disk p R, f w = (w-p)^k*g w := by
  let b := fun i => a (i+k)
  have H (w : ℂ) (hw : w ∈ Disk p R) : HasSum (Term b p w) (value b p w) ∧
      f w = (w-p)^k * value b p w := by
    have t : HasSum (fun i => (w-p)^i • a i) (f w) := by
      rw [disk_eq] at hw
      simpa [ofScalars_apply_eq,smul_eq_mul,mul_comm] using (formal h r).hasSum_sub hw
    obtain ⟨x,hx,s⟩ := t.exists_hasSum_smul_of_apply_eq_zero v
    have y : HasSum (Term b p w) x := by
      unfold Term p041_l06
      simpa [b,smul_eq_mul,mul_comm] using s
    exact ⟨y.summable.hasSum,by rw [value,y.tsum_eq]; exact hx.symm⟩
  have T : Expands (value b p) b p R := fun w hw => (H w hw).1.tendsto_sum_nat
  have hp : p ∈ Disk p R := by simp [Disk,p042_l67,r]
  exact ⟨_,T,by simpa [b] using tendsto_nhds_unique (T p hp) (p041_l12 b p),
    fun w hw => (H w hw).2⟩

theorem p045_l26 (h : 0 < R) (ha : Expands (fun _ => 0) a 0 R) : a = 0 := by
  by_contra n
  obtain ⟨k,u,v⟩ := p045_l26_first n
  obtain ⟨g,H,e,E⟩ := shiftSeries ha h v
  have d : ∀ᶠ z in 𝓝 (0:ℂ), g z ≠ 0 :=
    (formal H h).analyticAt.continuousAt.eventually_ne (by rw [e]; exact u)
  have b : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ Disk 0 R := by
    rw [disk_eq]; exact isOpen_eball.eventually_mem (by simpa using h)
  obtain ⟨z,hz,t,s⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ ({0} : Set ℂ)ᶜ).and
    ((d.and b).filter_mono nhdsWithin_le_nhds)).exists
  exact mul_ne_zero (pow_ne_zero k (sub_ne_zero.mpr (show z ≠ 0 from hz))) t (E z s).symm
abbrev ZeroExpansion := @p045_l26

theorem exercise_2_3_12 (hr : 0 < R) (ha : Expands f a 0 R)
    (hb : Expands f b 0 R) : a = b := by
  apply sub_eq_zero.mp
  apply p045_l26 hr
  intro z hz
  have A := ha z hz
  have B := hb z hz
  unfold OrderedSum p041_l11 at A B
  simpa [OrderedSum,p041_l11,Term,p041_l06,sub_mul,Finset.sum_sub_distrib] using A.sub B
abbrev UniqueSeries := @exercise_2_3_12

theorem remark_2_3_5 (ha : R ≤ Radius a) (hb : R ≤ Radius b) :
    Expands (value a 0 + value b 0) (a+b) 0 R ∧
    Expands (value a 0 * value b 0) (convolution a b) 0 R :=
  ⟨(exercise_2_3_9 ha hb).2.1,(exercise_2_3_11 ha hb).2⟩
abbrev SeriesArithmetic := @remark_2_3_5

def definition_2_4_1 (f : ℂ → ℂ) (U : Set ℂ) :=
  ∀ p ∈ U, ∃ (R : ℝ≥0∞) (c : ℕ → ℂ), 0 < R ∧ Disk p R ⊆ U ∧ Expands f c p R
abbrev Analytic := definition_2_4_1

lemma scalarAnalytic {U : Set ℂ} (o : IsOpen U) :
    Analytic f U ↔ AnalyticOnNhd ℂ f U := by
  constructor
  · intro h p hp
    obtain ⟨R,c,r,_,e⟩ := h p hp
    exact (formal e r).analyticAt
  intro h p hp
  obtain ⟨q,R,e⟩ := h p hp
  obtain ⟨s,hs,hsU⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds hp)
  let t : ℝ≥0 := ⟨s,hs.le⟩
  refine ⟨min R t,q.coeff,lt_min e.r_pos (by exact_mod_cast hs),?_,?_⟩
  · rw [disk_eq]
    exact (eball_subset_eball (min_le_right R (t:ℝ≥0∞))).trans (by rwa [eball_coe])
  intro z hz
  rw [disk_eq] at hz
  have E := e.hasSum_sub (eball_subset_eball (min_le_left _ _) hz)
  unfold OrderedSum p041_l11
  simpa only [apply_eq_pow_smul_coeff,smul_eq_mul,Term,p041_l06,mul_comm]
    using E.tendsto_sum_nat

theorem exercise_2_4_1 (P : Polynomial ℂ) : Analytic (fun z => P.eval z) univ :=
  (scalarAnalytic isOpen_univ).mpr <|
    ((p027_l15 isOpen_univ).mp (proposition_2_1_2 P)).analyticOnNhd isOpen_univ
abbrev AnalyticPolynomials := exercise_2_4_1

theorem exercise_2_4_2 : Analytic (fun z : ℂ => 1/z) {0}ᶜ := by
  intro p hp
  have n : p ≠ 0 := hp
  refine ⟨‖p‖ₑ,fun k => p⁻¹ * (-p⁻¹)^k,enorm_pos.mpr n,?_,?_⟩
  · rintro z hz (rfl : z = 0); simp [Disk,p042_l67] at hz
  intro z hz
  have d : ‖z-p‖ < ‖p‖ := by
    have v : ‖z-p‖ₑ < ‖p‖ₑ := hz
    exact ENNReal.coe_lt_coe.mp v
  have nz : z ≠ 0 := by intro e; simp [e] at d
  have b : ‖-p⁻¹*(z-p)‖ < 1 := by
    rw [norm_mul,norm_neg,norm_inv,inv_mul_lt_iff₀ (norm_pos_iff.mpr n),mul_one]; exact d
  have e : 1/z = p⁻¹ * (1 - -p⁻¹*(z-p))⁻¹ := by
    rw [show 1 - -p⁻¹*(z-p) = z/p by field_simp; ring]; field_simp
  dsimp only
  rw [e]
  unfold OrderedSum p041_l11
  simpa only [mul_pow,Term,p041_l06,mul_assoc] using
    ((hasSum_geometric_of_norm_lt_one b).mul_left p⁻¹).tendsto_sum_nat
abbrev GeometricReciprocal := exercise_2_4_2

theorem exercise_2_4_3 (h : Expands f a 0 1) (e : ∀ z : ℂ, ‖z‖ < 1 → f z = f (-z)) :
    ∃ g b, Expands g b 0 1 ∧ ∀ z : ℂ, ‖z‖ < 1 → f z = g (z^2) := by
  let b := fun n => a (2*n)
  have F := formal h zero_lt_one
  have k (z : ℂ) (hz : ‖z‖ < 1) : HasSum (Term b 0 (z^2)) (f z) := by
    have he : ‖z‖ₑ < 1 := ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < 1 from hz)
    have u := F.hasSum_sub (y := z) (by simpa using he)
    have v := F.hasSum_sub (y := -z) (by simpa using he)
    rw [← e z hz] at v
    have p := ((u.add v).div_const 2)
    rw [show (f z + f z)/2 = f z by ring] at p
    have S : Summable (Term b 0 (z^2)) := by
      unfold Term p041_l06
      simpa [b,← pow_mul,ofScalars_apply_eq,smul_eq_mul,Function.comp_def,mul_comm] using
        u.summable.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by
          intro m n hm; dsimp only at hm; omega)
    have q : HasSum (fun n => (ofScalars ℂ a n (fun _ => z-0) +
        ofScalars ℂ a n (fun _ => -z-0))/2) (value b 0 (z^2)+0) := by
      apply HasSum.even_add_odd
      · convert! S.hasSum using 1
        funext n
        simp [Term,p041_l06,b,ofScalars_apply_eq,smul_eq_mul,pow_mul]; ring
      · convert! (hasSum_zero (α := ℂ) (β := ℕ)) using 1
        funext n
        simp [ofScalars_apply_eq,smul_eq_mul,pow_succ,pow_mul]
    rw [add_zero] at q
    rw [p.unique q]; exact S.hasSum
  refine ⟨value b 0,b,?_,fun z hz => (k z hz).tsum_eq.symm⟩
  intro w hw
  have t : ‖sqrt w‖ < 1 := by
    have a : ‖sqrt w‖^2 < 1 := by
      rw [← norm_pow,rootSquare]
      have he : ‖w‖ₑ < 1 := by simpa [Disk,p042_l67] using hw
      exact ENNReal.coe_lt_coe.mp he
    nlinarith
  have q := k (sqrt w) t
  rw [rootSquare] at q
  exact q.summable.hasSum.tendsto_sum_nat
abbrev EvenFactorThroughSquare := @exercise_2_4_3

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02

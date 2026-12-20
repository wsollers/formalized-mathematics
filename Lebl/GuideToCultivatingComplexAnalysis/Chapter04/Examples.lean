import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Calculus
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Identity
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Equations

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Filter Chapter01 Chapter02 Chapter03
open scoped Topology ComplexConjugate
variable {p z a : ℂ} {r s t : ℝ} {R : WithTop ℝ} {f g : ℂ → ℂ} {c : ℤ → ℂ}

theorem exercise_4_4_2 (h : 0 < s) (l : s < t) (d : Holomorphic f (ball p t)) :
    (∀ n : ℕ, moment f p s n = taylor f p n) ∧
    ∀ n : ℕ, moment f p s (-(n:ℤ)-1) = 0 := by
  have e := (p027_l15 isOpen_ball).mp d
  constructor
  · intro n
    unfold moment; rw [← Nat.cast_succ]; simp only [zpow_natCast]; exact ((theorem_3_3_1 e).2 s h l n).symm
  intro n
  have k : DiffContOnCl ℂ (fun w => f w * (w-p)^n) (ball p s) :=
    DifferentiableOn.diffContOnCl ((e.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball l))).mul ((differentiableOn_id.sub_const p).pow _))
  simp [moment,zpow_neg,div_eq_mul_inv,k.circleIntegral_eq_zero h.le]
abbrev DiscMomentsAreTaylor := @exercise_4_4_2

theorem exercise_4_4_3 (h : 0 < s) (u : ContinuousOn f (sphere p s))
    (v : ContinuousOn g (sphere p s)) (α β : ℂ) (n : ℤ) :
    moment (fun w => α*f w + β*g w) p s n = α*moment f p s n + β*moment g p s n := by
  have D (a : ℂ) {F} (k : ContinuousOn F (sphere p s)) :=
    (continuousOn_const (c := a) |>.mul (k.div
      ((continuousOn_id.sub continuousOn_const).zpow₀ (n+1) fun _ hw => .inl (away h hw))
      (fun _ hw => zpow_ne_zero _ (away h hw)))).circleIntegrable h.le
  unfold moment
  simp_rw [add_div,mul_div_assoc]
  have E := circleIntegral.integral_add (D α u) (D β v)
  simp only [Pi.mul_apply,Pi.div_apply,Pi.sub_apply,id_eq] at E
  rw [E,circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul]; ring
abbrev LinearMoments := @exercise_4_4_3

def insideCoeffs (a : ℂ) (n : ℤ) := if 0 ≤ n then -(a^(n+1))⁻¹ else 0
def outsideCoeffs (a : ℂ) (n : ℤ) := if n < 0 then a^(-n-1) else 0

lemma insideSeries (h : ‖z‖ < ‖a‖) :
    Bilateral (insideCoeffs a) 0 z (z-a)⁻¹ := by
  have k := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  have d := sub_ne_zero.mpr (show z ≠ a by rintro rfl; exact h.false)
  have e := (hasSum_geometric_of_norm_lt_one (show ‖z/a‖ < 1 by
    rw [norm_div,div_lt_one (norm_pos_iff.mpr k)]; simpa)).mul_left (-a⁻¹)
  have q : -a⁻¹ * (1-z/a)⁻¹ = (z-a)⁻¹ := by
    rw [show 1-z/a = -(z-a)/a by field_simp; ring,inv_div]; field_simp
  rw [q] at e
  refine ⟨_,0,?_,?_,(add_zero _).symm⟩
  · have E (n : ℕ) : a^((n:ℤ)+1) = a^(n+1) := by rw [← Nat.cast_succ,zpow_natCast]
    simpa [posPart,insideCoeffs,E,pow_succ,mul_pow,div_pow,div_eq_mul_inv,
      mul_inv_rev,mul_comm,mul_assoc,mul_left_comm,OrderedSum,p041_l11] using e.tendsto_sum_nat
  · have b (n : ℕ) : ¬ 0 ≤ -(n:ℤ)-1 := by omega
    simp only [negPart,insideCoeffs,if_neg (b _),zero_mul,OrderedSum,p041_l11]; simp

lemma outsideSeries (h : ‖a‖ < ‖z‖) :
    Bilateral (outsideCoeffs a) 0 z (z-a)⁻¹ := by
  have k := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  have e := (hasSum_geometric_of_norm_lt_one (show ‖a/z‖ < 1 by
    rw [norm_div,div_lt_one (norm_pos_iff.mpr k)]; simpa)).mul_left z⁻¹
  have q : z⁻¹ * (1-a/z)⁻¹ = (z-a)⁻¹ := by
    rw [show 1-a/z = (z-a)/z by field_simp,inv_div,div_eq_mul_inv,← mul_assoc,
      inv_mul_cancel₀ k,one_mul]
  rw [q] at e
  have b (n : ℕ) : -(n:ℤ)-1 < 0 := by omega
  have j (n : ℕ) : -(-(n:ℤ)-1)-1 = n := by ring
  refine ⟨0,_,?_,?_,(zero_add _).symm⟩
  · simp [posPart,outsideCoeffs,show ∀ x : ℕ, ¬ (x:ℤ) < 0 by intro x; omega,OrderedSum,p041_l11]
  · simpa [negPart,outsideCoeffs,b,j,pow_succ,mul_pow,div_pow,div_eq_mul_inv,
      mul_comm,mul_assoc,mul_left_comm,OrderedSum,p041_l11] using e.tendsto_sum_nat

theorem p107_l40 :
    Laurent (fun n => if n ≤ 0 then ((-n).toNat.factorial:ℂ)⁻¹ else 0) 0
      (fun z => exp (1/z)) (Ann 0 0 ⊤) := by
  suffices H : ∀ z ∈ Ann 0 0 ⊤, Bilateral
      (fun n => if n ≤ 0 then ((-n).toNat.factorial:ℂ)⁻¹ else 0) 0 z (exp (1/z)) from
    ⟨normalOfPointwise le_rfl H,H⟩
  intro w _
  have e := proposition_2_4_6.1 (1/w)
  have k := (hasSum_nat_add_iff' 1).mpr e
  have l (n : ℕ) : -(n:ℤ)-1 ≤ 0 := by omega
  have t (n : ℕ) : (-(-(n:ℤ)-1)).toNat = n+1 := by omega
  refine ⟨1,exp (1/w)-1,?_,?_,by ring⟩
  · apply HasSum.tendsto_sum_nat
    convert hasSum_single (f := fun n => posPart
      (fun i => if i ≤ 0 then ((-i).toNat.factorial:ℂ)⁻¹ else 0) 0 n w) 0
      (fun n hn => by simp [posPart,hn]) using 1
    simp [posPart]
  · simpa [OrderedSum,p041_l11,negPart,l,t,show ∀ n : ℕ, ((1:ℤ)+n).toNat = n+1 by intro n; omega,Term,p041_l06,expCoeff,one_div] using k.tendsto_sum_nat
abbrev ExponentialAtPuncture := p107_l40

theorem p107_l59 : Laurent (fun n => if n < 0 then -1 else 0) 0
    (fun z => 1/(1-z)) (Ann 0 1 ⊤) := by
  suffices H : ∀ z ∈ Ann 0 1 ⊤, Bilateral (fun n => if n < 0 then -1 else 0)
      0 z (1/(1-z)) from ⟨normalOfPointwise zero_le_one H,H⟩
  intro w hw
  obtain ⟨a,b,e,k,j⟩ := outsideSeries (a := 1) (z := w) (by simpa using hw.1)
  refine ⟨-a,-b,?_,?_,by rw [one_div,← neg_sub w,inv_neg,j]; ring⟩
  · unfold OrderedSum p041_l11 at e
    simpa [OrderedSum,p041_l11,posPart,outsideCoeffs,show ∀ x : ℕ, ¬ (x:ℤ) < 0 by intro x; omega] using e.neg
  · have l (n : ℕ) : -(n:ℤ)-1 < 0 := by omega
    unfold OrderedSum p041_l11 at k
    simpa [OrderedSum,p041_l11,negPart,outsideCoeffs,l] using k.neg
abbrev ExteriorGeometric := p107_l59

def twoPole (z : ℂ) := 1/((z-1)*(z-2))

lemma twoExpansion {b : ℤ → ℂ} (a : Bilateral c 0 z (z-2)⁻¹)
    (d : Bilateral b 0 z (z-1)⁻¹) (h : z ≠ 1) (k : z ≠ 2) :
    Bilateral (c-b) 0 z (twoPole z) := by
  obtain ⟨u,v,i,j,e⟩ := a
  obtain ⟨w,t,l,m,q⟩ := d
  unfold OrderedSum p041_l11 at i j l m
  refine ⟨u-w,v-t,?_,?_,?_⟩
  · simpa [OrderedSum,p041_l11,posPart,sub_mul,Finset.sum_sub_distrib] using i.sub l
  · simpa [OrderedSum,p041_l11,negPart,sub_mul,Finset.sum_sub_distrib] using j.sub m
  · rw [show u-w+(v-t) = (u+v)-(w+t) by ring,← e,← q,twoPole]
    field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr k]; ring

lemma twoSeries (hr : 0 ≤ r) (j : ∀ z ∈ Ann 0 r R, Bilateral c 0 z (twoPole z)) :
    Laurent c 0 twoPole (Ann 0 r R) := ⟨normalOfPointwise hr j,j⟩

theorem exercise_4_4_5_a :
    Laurent (insideCoeffs 2 - insideCoeffs 1) 0 twoPole (Ann 0 0 (↑(1:ℝ))) := by
  apply twoSeries le_rfl
  intro w hw
  have h : ‖w‖ < 1 := by simpa using hw.2
  have a : ‖w‖ < ‖(1:ℂ)‖ := by simpa
  have b : ‖w‖ < ‖(2:ℂ)‖ := by norm_num; linarith
  exact twoExpansion (insideSeries b) (insideSeries a) (ne_of_apply_ne norm a.ne)
    (ne_of_apply_ne norm b.ne)
abbrev TwoPolesInner := exercise_4_4_5_a

theorem exercise_4_4_5_b :
    Laurent (insideCoeffs 2 - outsideCoeffs 1) 0 twoPole (Ann 0 1 (↑(2:ℝ))) := by
  apply twoSeries zero_le_one
  intro w hw
  have a : ‖(1:ℂ)‖ < ‖w‖ := by simpa using hw.1
  have b : ‖w‖ < ‖(2:ℂ)‖ := by norm_num; apply WithTop.coe_lt_coe.mp; simpa using hw.2
  exact twoExpansion (insideSeries b) (outsideSeries a) (ne_of_apply_ne norm a.ne')
    (ne_of_apply_ne norm b.ne)
abbrev TwoPolesMiddle := exercise_4_4_5_b

theorem exercise_4_4_5_c :
    Laurent (outsideCoeffs 2 - outsideCoeffs 1) 0 twoPole (Ann 0 2 ⊤) := by
  apply twoSeries (by norm_num)
  intro w hw
  have h : 2 < ‖w‖ := by simpa using hw.1
  have a : ‖(1:ℂ)‖ < ‖w‖ := by norm_num; linarith
  have b : ‖(2:ℂ)‖ < ‖w‖ := by norm_num; exact h
  exact twoExpansion (outsideSeries b) (outsideSeries a) (ne_of_apply_ne norm a.ne')
    (ne_of_apply_ne norm b.ne')
abbrev TwoPolesOuter := exercise_4_4_5_c

theorem p107_l83 (hr : 0 ≤ r) (h : Fits r R s) (d : Holomorphic f (Ann p r R))
    (m : ∀ n : ℕ, moment f p s (-(n:ℤ)-1) = 0) :
    let G := series (posPart (moment f p s) p)
    Holomorphic G {w | (↑‖w-p‖ : WithTop ℝ) < R} ∧ EqOn f G (Ann p r R) := by
  intro G
  have c := ((p027_l15 (openAnn p r R)).mp d).continuousOn
  constructor
  · intro w hw
    have Q : (↑(max r ‖w-p‖) : WithTop ℝ) < R := by
      rcases le_total r ‖w-p‖ with v|v
      · rw [max_eq_right v]; exact hw
      · rw [max_eq_left v]; exact (WithTop.coe_lt_coe.mpr h.1).trans h.2
    obtain ⟨t,l,k⟩ := nextRadius Q
    have j : Fits r R t := ⟨(le_max_left _ _).trans_lt l,k⟩
    have e : w ∈ ball p t := by rw [mem_ball,dist_eq_norm]; exact (le_max_right _ _).trans_lt l
    refine (corollary_3_4_3 (c.mono (j.sub p)) w e).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.eventually_mem e] with x hx
    unfold G
    rw [p106_l75 hr h j d]
    have a := p105_l61 (hr.trans_lt j.1) (c.mono (j.sub p))
      (z := x) (by rwa [← dist_eq_norm])
    obtain ⟨y,b,v⟩ := exists_between (mem_ball.mp hx)
    have q : ‖p+(y:ℂ)-p‖ = y := radiusWitness _ (dist_nonneg.trans b.le)
    have L := p105_l61 (hr.trans_lt j.1) (c.mono (j.sub p))
      (z := p+(y:ℂ)) (by rwa [q])
    have M : Dominated (posPart (moment f p t) p) {x} := by
      have E := (dist_nonneg.trans_lt b)
      have B : ‖x-p‖/y < 1 := (div_lt_one E).mpr (by simpa [dist_eq_norm] using b)
      refine ratioBound L (by positivity) B ?_
      rintro n _ (rfl : _ = x)
      simp only [posPart,norm_mul,norm_pow,q,mul_assoc,← mul_pow,mul_div_cancel₀ _ E.ne']
      exact le_rfl
    exact tendsto_nhds_unique (M.uniform.tendsto_at (mem_singleton x)) a
  · intro w hw
    obtain ⟨a,b,l,k,e⟩ := momentExpansion hr h d hw
    have v := (normalOfPointwise hr (fun z hz => momentExpansion hr h d (z := z) hz))
      _ (singleton_subset_iff.mpr hw) isCompact_singleton
    have j : b = 0 := tendsto_nhds_unique k (by simp [negPart,m])
    rw [e,j,add_zero]
    exact tendsto_nhds_unique l (v.1.uniform.tendsto_at (mem_singleton w))
abbrev NoPrincipalPart := @p107_l83

theorem p107_l85 (hr : 0 ≤ r) (h : Fits r R s) (l : Laurent c p f (Ann p r R))
    (j : IsExactOn f (Ann p r R)) : c (-1) = 0 := by
  have e := hr.trans_lt h.1
  have u := exactCycle (roundCycle e (h.sub p)) (openAnn p r R) j
  rw [roundAlong] at u
  rw [p107_l04 e (fun w hw => l.2 w (h.sub p hw)) (l.1 _ (h.sub p) (isCompact_sphere p s))]
  simp [moment,u]
abbrev ResidueObstruction := @p107_l85

theorem exercise_4_4_7 (hr : 0 ≤ r) (h : Fits r R s) (d : Holomorphic f (Ann p r R))
    (m : ∀ n : ℕ, (∮ z in C(p,s), f z * (z-p)^n) = 0) :
    ∃ g, Holomorphic g {w | (↑‖w-p‖ : WithTop ℝ) < R} ∧ EqOn f g (Ann p r R) :=
  ⟨_,p107_l83 hr h d (fun n => by simp [moment,div_eq_mul_inv,zpow_neg,m])⟩
abbrev FillLaurentHole := @exercise_4_4_7

theorem exercise_4_4_8 {U : Set ℂ} (o : PlaneDomain U) (d : Holomorphic f U)
    (j : sphere (0:ℂ) 1 ⊆ U)
    (m : ∀ n : ℤ, (∮ w in C(0,1), f w * (conj w)^n) = 0) : EqOn f 0 U := by
  obtain ⟨δ,h,_,_,u⟩ := p084_l60 o.1 (isCompact_sphere _ _) j
  let r := max 0 (1-δ)
  let R : WithTop ℝ := ↑(1+δ)
  have hr : 0 ≤ r := le_max_left _ _
  have a : Fits r R 1 := ⟨max_lt one_pos (by linarith),WithTop.coe_lt_coe.mpr (by linarith)⟩
  have l : Ann 0 r R ⊆ U := by
    intro w hw
    have b : r < ‖w‖ := by simpa using hw.1
    have v : ‖w‖ < 1+δ := by apply WithTop.coe_lt_coe.mp; simpa [R] using hw.2
    have n := hr.trans_lt b
    let y := (‖w‖:ℂ)⁻¹*w
    have t : ‖y‖ = 1 := by simp [y,norm_mul,inv_mul_cancel₀ n.ne']
    apply u
    refine mem_iUnion₂.mpr ⟨y,by simp [mem_sphere,t],?_⟩
    have e : w-y = ((‖w‖:ℂ)-1)*y := by
      rw [sub_mul,one_mul,show (‖w‖:ℂ)*y = w from mul_inv_cancel_left₀ (by exact_mod_cast n.ne') _]
    rw [mem_closedBall,dist_eq_norm,e,norm_mul,t,mul_one,← ofReal_one,← ofReal_sub,
      norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [le_max_right 0 (1-δ)]
  have E (n : ℤ) : moment f 0 1 n = 0 := by
    unfold moment
    rw [circleIntegral.integral_congr (g := fun w => f w * (conj w)^(n+1)) zero_le_one
      (fun w hw => by dsimp only; rw [unitInverse hw,sub_zero,inv_zpow,div_eq_mul_inv]),m,mul_zero]
  have t : (1:ℂ) ∈ Ann 0 r R := a.sub _ (by simp [mem_sphere])
  apply p049_l48 o.1 o.2.isPreconnected ((corollary_3_3_2 o.1).mp d) (l t)
  filter_upwards [(openAnn _ _ _).eventually_mem t] with w hw
  obtain ⟨x,y,X,Y,e⟩ := momentExpansion hr a (fun z hz => d z (l hz)) hw
  have A : x = 0 := tendsto_nhds_unique X (by simp [posPart,E])
  have B : y = 0 := tendsto_nhds_unique Y (by simp [negPart,E])
  simp [e,A,B]
abbrev VanishingCircleFourierData := @exercise_4_4_8

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04

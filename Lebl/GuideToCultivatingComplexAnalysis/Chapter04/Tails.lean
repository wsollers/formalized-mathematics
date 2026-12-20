import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Annulus
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Radius
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Filter Chapter02 Chapter03
open scoped Topology ENNReal
variable {p z x y : ℂ} {r s : ℝ} {R : WithTop ℝ} {f : ℂ → ℂ}
  {c : ℤ → ℂ} {K U : Set ℂ}

def posPart (c : ℤ → ℂ) (p : ℂ) (n : ℕ) (z : ℂ) := c n * (z-p)^n
def negPart (c : ℤ → ℂ) (p : ℂ) (n : ℕ) (z : ℂ) := c (-(n:ℤ)-1) * (z-p)⁻¹^(n+1)

def p104_l26 (c : ℤ → ℂ) (p z w : ℂ) :=
  ∃ a b, OrderedSum (fun n => posPart c p n z) a ∧
    OrderedSum (fun n => negPart c p n z) b ∧ w = a+b
abbrev Bilateral := p104_l26

theorem p104_l49 (c : ℤ → ℂ) (p z : ℂ) (n : ℕ) :
    posPart c p n z = c n * (z-p)^(n:ℤ) ∧
    negPart c p n z = c (-(n:ℤ)-1) * (z-p)^(-(n:ℤ)-1) := by
  simp only [posPart,negPart,zpow_natCast,true_and,inv_pow]
  rw [show -(n:ℤ)-1 = -((n:ℤ)+1) by ring,zpow_neg,← Nat.cast_succ,zpow_natCast]
abbrev InvertedPowerTail := p104_l49

def Dominated (F : ℕ → ℂ → ℂ) (K : Set ℂ) :=
  ∃ u : ℕ → ℝ, Summable u ∧ ∀ n z, z ∈ K → ‖F n z‖ ≤ u n

def Normal (c : ℤ → ℂ) (p : ℂ) (U : Set ℂ) :=
  ∀ K ⊆ U, IsCompact K → Dominated (posPart c p) K ∧ Dominated (negPart c p) K

def sectionSum (F : ℕ → ℂ → ℂ) (N : ℕ) (z : ℂ) := ∑ n ∈ Finset.range N, F n z
def series (F : ℕ → ℂ → ℂ) (z : ℂ) := ∑' n, F n z

lemma Dominated.uniform {F : ℕ → ℂ → ℂ} (h : Dominated F K) :
    TendstoUniformlyOn (sectionSum F) (series F) atTop K := by
  obtain ⟨u,a,b⟩ := h
  exact tendstoUniformlyOn_tsum_nat a b

theorem p104_l80 {F : ℕ → ℂ → ℂ} (h : Dominated F K) :
    (∀ z ∈ K, Absolute (fun n => F n z)) ∧
    TendstoUniformlyOn (fun N z => ∑ n ∈ Finset.range N, ‖F n z‖)
      (fun z => ∑' n, ‖F n z‖) atTop K ∧
    TendstoUniformlyOn (sectionSum F) (series F) atTop K := by
  refine ⟨?_,?_,h.uniform⟩
  · obtain ⟨u,d,b⟩ := h
    exact fun z hz => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => b n z hz) d
  · obtain ⟨u,d,b⟩ := h
    exact tendstoUniformlyOn_tsum_nat d fun n z hz => by simpa using b n z hz
abbrev NormalTailLimits := @p104_l80

def reverseCoeffs (c : ℤ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => c (-(n:ℤ)-1)

theorem p104_l81 (p : ℂ) (c : ℤ → ℂ) (k : IsCompact K) :
    ((∀ z ∈ K, ‖z-p‖ₑ < Radius (fun n => c n)) → Dominated (posPart c p) K) ∧
    ((∀ z ∈ K, z ≠ p ∧ ‖(z-p)⁻¹‖ₑ < Radius (reverseCoeffs c)) →
      Dominated (negPart c p) K) := by
  rcases K.eq_empty_or_nonempty with e|v
  · constructor <;> intro <;> exact ⟨_,summable_zero,by simp [e]⟩
  constructor
  · intro h
    obtain ⟨w,hw,m⟩ := k.exists_isMaxOn v
      (show ContinuousOn (fun z => ‖z-p‖) K by fun_prop)
    have S : Summable (fun n : ℕ => ‖posPart c p n w‖) := absoluteInside (h w hw)
    refine ⟨_,S,fun n z hz => ?_⟩
    simp only [posPart,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (m hz) n) (norm_nonneg _)
  intro h
  have d : ContinuousOn (fun z => (z-p)⁻¹) K :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun _ hz => sub_ne_zero.mpr (h _ hz).1
  obtain ⟨w,hw,m⟩ := k.exists_isMaxOn v d.norm
  have S : Absolute (Term (reverseCoeffs c) 0 (w-p)⁻¹) :=
    absoluteInside (by rw [sub_zero]; exact (h w hw).2)
  have L : Summable (fun n => ‖negPart c p n w‖) := by
    simpa only [Term,p041_l06,sub_zero,reverseCoeffs,negPart] using
      (summable_nat_add_iff 1).mpr S
  refine ⟨_,L,fun n z hz => ?_⟩
  simp only [negPart,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (m hz) _) (norm_nonneg _)
abbrev SeparateConvergenceRadii := @p104_l81

theorem p104_l47 (n : Normal c p U) (j : z ∈ U) {w : ℂ} (b : Bilateral c p z w) :
    HasSum (fun i : ℤ => c i * (z-p)^i) w := by
  obtain ⟨a,d,l,k,rfl⟩ := b
  have h := n {z} (singleton_subset_iff.mpr j) isCompact_singleton
  have u := (p104_l80 h.1).1 z (mem_singleton z)
  have v := (p104_l80 h.2).1 z (mem_singleton z)
  rw [tendsto_nhds_unique l (p042_l29 u),tendsto_nhds_unique k (p042_l29 v)]
  apply HasSum.of_nat_of_neg_add_one
  · simpa [posPart] using (summable_norm_iff.mp u).hasSum
  · have E (m : ℕ) : c (-((m:ℤ)+1)) * (z-p)^(-((m:ℤ)+1)) = negPart c p m z := by
      rw [(p104_l49 c p z m).2,show -(m:ℤ)-1 = -((m:ℤ)+1) by ring]
    simpa only [E] using (summable_norm_iff.mp v).hasSum
abbrev UnorderedLaurentSum := @p104_l47

lemma ratioBound {F : ℕ → ℂ → ℂ} {w : ℂ} (h : OrderedSum (fun n => F n x) w)
    (a : 0 ≤ s) (b : s < 1) (m : ∀ n z, z ∈ K → ‖F n z‖ ≤ ‖F n x‖ * s^n) :
    Dominated F K := by
  obtain ⟨M,k⟩ := (termsZero h).norm.bddAbove_range
  exact ⟨_,(summable_geometric_of_lt_one a b).mul_left M,fun n z hz =>
    (m n z hz).trans (mul_le_mul_of_nonneg_right (k (mem_range_self n)) (pow_nonneg a n))⟩

lemma posBound (h : Bilateral c p y z) (k : IsCompact K)
    (j : ∀ w ∈ K, ‖w-p‖ < ‖y-p‖) : Dominated (posPart c p) K := by
  rcases K.eq_empty_or_nonempty with e|v
  · exact ⟨_,summable_zero,by simp [e]⟩
  obtain ⟨a,b,l,_,_⟩ := h
  obtain ⟨u,hu,t⟩ := k.exists_isMaxOn v (show ContinuousOn (fun x => ‖x-p‖) K by fun_prop)
  have e := (norm_nonneg _).trans_lt (j u hu)
  have g : ‖u-p‖ / ‖y-p‖ < 1 := (div_lt_one e).mpr (by simpa using j u hu)
  refine ratioBound l (by positivity) g ?_
  intro i w hw
  simp only [posPart,norm_mul,norm_pow,mul_assoc,← mul_pow]
  rw [mul_div_cancel₀ _ e.ne']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (t hw) i) (norm_nonneg _)

lemma negBound (h : Bilateral c p x z) (a : 0 < ‖x-p‖) (k : IsCompact K)
    (j : ∀ w ∈ K, ‖x-p‖ < ‖w-p‖) : Dominated (negPart c p) K := by
  rcases K.eq_empty_or_nonempty with e|v
  · exact ⟨_,summable_zero,by simp [e]⟩
  obtain ⟨b,d,_,l,_⟩ := h
  obtain ⟨u,hu,t⟩ := k.exists_isMinOn v (show ContinuousOn (fun x => ‖x-p‖) K by fun_prop)
  have e := a.trans (j u hu)
  have g : ‖x-p‖ / ‖u-p‖ < 1 := (div_lt_one e).mpr (by simpa using j u hu)
  refine ratioBound l (by positivity) g ?_
  intro i w hw
  simp only [negPart,norm_mul,norm_pow,norm_inv,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ (‖x-p‖⁻¹ * (‖x-p‖ / ‖u-p‖))^(i+1) := by
      rw [← mul_div_assoc,inv_mul_cancel₀ a.ne',one_div]
      exact pow_le_pow_left₀ (by positivity) (by
        simpa only [one_div] using one_div_le_one_div_of_le e (t hw)) _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) g.le
        (Nat.le_succ _)) (by positivity)

theorem exercise_4_4_9 {a b : ℂ} (h : Bilateral c p x a) (j : Bilateral c p y b)
    (l : 0 < ‖x-p‖) (m : ‖x-p‖ < ‖y-p‖) : Normal c p (Ann p ‖x-p‖ (↑‖y-p‖)) :=
  fun _ u k => ⟨posBound j k (fun _ hw => WithTop.coe_lt_coe.mp (u hw).2),
    negBound h l k (fun _ hw => (u hw).1)⟩
abbrev TwoPointLaurentTest := @exercise_4_4_9

lemma radiusWitness (p : ℂ) (hs : 0 ≤ s) : ‖(p+(s:ℂ))-p‖ = s := by
  simp [abs_of_nonneg hs]

lemma normalOfPointwise (hr : 0 ≤ r) (h : ∀ z ∈ Ann p r R, Bilateral c p z (f z)) :
    Normal c p (Ann p r R) := by
  intro K u k
  rcases K.eq_empty_or_nonempty with e|v
  · constructor <;> exact ⟨_,summable_zero,by simp [e]⟩
  have d : ContinuousOn (fun w => ‖w-p‖) K := by fun_prop
  obtain ⟨x,hx,a⟩ := k.exists_isMinOn v d
  obtain ⟨y,hy,b⟩ := k.exists_isMaxOn v d
  obtain ⟨t,l,m⟩ := exists_between (u hx).1
  obtain ⟨s,j,q⟩ := nextRadius (u hy).2
  have e := radiusWitness p (hr.trans l.le)
  have g := radiusWitness p ((norm_nonneg _).trans j.le)
  have w : p+(s:ℂ) ∈ Ann p r R := by
    simp only [Ann,definition_4_4_1,mem_setOf,g]; exact ⟨(u hy).1.trans j,q⟩
  have z : p+(t:ℂ) ∈ Ann p r R := by
    simp only [Ann,definition_4_4_1,mem_setOf,e]
    exact ⟨l,(WithTop.coe_lt_coe.mpr m).trans (u hx).2⟩
  exact ⟨posBound (h _ w) k (fun _ hw => by rw [g]; exact (b hw).trans_lt j),
    negBound (h _ z) (by rw [e]; exact hr.trans_lt l) k
      (fun _ hw => by rw [e]; exact m.trans_le (a hw))⟩

theorem p106_l98 {a b : ℂ} (h : Bilateral c p x a) (j : Bilateral c p y b)
    (l : 0 < ‖x-p‖) (k : IsCompact K) :
    (K ⊆ ball p ‖y-p‖ → Dominated (posPart c p) K) ∧
    (K ⊆ (closedBall p ‖x-p‖)ᶜ → Dominated (negPart c p) K) :=
  ⟨fun m => posBound j k fun _ hw => by rw [← dist_eq_norm,← mem_ball]; exact m hw,
    fun m => negBound h l k fun _ hw => by
      rw [← not_le,← dist_eq_norm,← mem_closedBall]; exact m hw⟩
abbrev AnnularNormalConvergence := @p106_l98

theorem exercise_4_4_4 (m : ℤ) (d : ∀ n, m < n → c n = 0) (p : ℂ) :
    (∀ x ≠ p, ¬∃ w, Bilateral c p x w) ∨ ∃ r : ℝ, 0 ≤ r ∧ Normal c p (Ann p r ⊤) := by
  by_cases h : ∃ x ≠ p, ∃ w, Bilateral c p x w
  · obtain ⟨x,l,w,b⟩ := h
    refine Or.inr ⟨‖x-p‖,norm_nonneg _,fun K u k => ⟨?_,negBound b
      (norm_pos_iff.mpr (sub_ne_zero.mpr l)) k (fun _ hw => (u hw).1)⟩⟩
    choose v hv using fun n => k.exists_bound_of_continuousOn
      (show ContinuousOn (posPart c p n) K by unfold posPart; fun_prop)
    refine ⟨fun n => if n ≤ m.toNat then v n else 0,
      summable_of_ne_finset_zero (s := Finset.range (m.toNat+1)) (fun n hn => by
        simp only [Finset.mem_range] at hn; rw [if_neg (by omega)]),?_⟩
    intro n z hz
    dsimp only
    split_ifs with e
    · exact hv n z hz
    · simp [posPart,d n (by omega)]
  · exact Or.inl fun x hx b => h ⟨x,hx,b⟩
abbrev FiniteUpperTail := @exercise_4_4_4

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04

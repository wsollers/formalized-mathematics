import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Zeros
import Mathlib.Analysis.Meromorphic.Order

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Complex Set Filter Bornology Metric Chapter02
open scoped Topology
variable {f g : ℂ → ℂ} {p q : ℂ} {k : ℕ} {U : Set ℂ}

def definition_5_2_1 (f : ℂ → ℂ) (p : ℂ) :=
  ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ f z
abbrev Isolated := definition_5_2_1
def p124_l42 (f : ℂ → ℂ) (p : ℂ) :=
  ∃ g, AnalyticAt ℂ g p ∧ f =ᶠ[𝓝[≠] p] g
abbrev Removable := p124_l42
def p124_l43 (f : ℂ → ℂ) (p : ℂ) :=
  Isolated f p ∧ Tendsto f (𝓝[≠] p) (cobounded ℂ)
abbrev Pole := p124_l43
def p124_l46 (f : ℂ → ℂ) (p : ℂ) :=
  Isolated f p ∧ ¬ Removable f p ∧ ¬ Pole f p
abbrev Essential := p124_l46

def BoundedNear (f : ℂ → ℂ) (p : ℂ) := ∃ M : ℝ, ∀ᶠ z in 𝓝[≠] p, ‖f z‖ ≤ M

lemma puncture (o : IsOpen U) (hp : p ∈ U) (d : Holomorphic f (U \ {p})) :
    Isolated f p := by
  filter_upwards [(o.eventually_mem hp).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz h
  exact d z ⟨hz,h⟩

lemma boundedLimit (h : Tendsto f (𝓝[≠] p) (𝓝 q)) : BoundedNear f p :=
  ⟨‖q‖+1,(h.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ l => le_of_lt l⟩

lemma fillLimit (d : Isolated f p) (h : Tendsto f (𝓝[≠] p) (𝓝 q)) :
    AnalyticAt ℂ (Function.update f p q) p := by
  apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ (continuousAt_update_same.mpr h)
  filter_upwards [d,self_mem_nhdsWithin] with z hz h
  apply hz.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds (show z ≠ p from h)] with x hx
  exact Function.update_of_ne hx _ _

lemma fillEq (f : ℂ → ℂ) (p q : ℂ) : f =ᶠ[𝓝[≠] p] Function.update f p q := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (Function.update_of_ne (show z ≠ p from hz) _ _).symm

lemma finiteLimit (h : Removable f p) : ∃ c, Tendsto f (𝓝[≠] p) (𝓝 c) := by
  obtain ⟨g,a,b⟩ := h
  exact ⟨_,(a.continuousAt.continuousWithinAt.tendsto).congr' b.symm⟩

lemma boundedExtension (d : Isolated f p) : BoundedNear f p ↔ Removable f p := by
  constructor
  · rintro ⟨M,m⟩
    have h := tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under d
      ⟨M+‖f p‖,m.mono fun z hz => (norm_sub_le _ _).trans (add_le_add_left hz _)⟩
    exact ⟨_,fillLimit d h,fillEq _ _ _⟩
  exact fun h => (finiteLimit h).elim fun _ w => boundedLimit w

theorem p125_l03 (o : IsOpen U) (hp : p ∈ U) (d : Holomorphic f (U \ {p})) :
    Removable f p ↔ ∃ g, Holomorphic g U ∧ EqOn f g (U \ {p}) := by
  constructor
  · intro h
    obtain ⟨q,t⟩ := finiteLimit h
    refine ⟨Function.update f p q,?_,fun z hz => (Function.update_of_ne
      (show z ≠ p from hz.2) _ _).symm⟩
    intro z hz
    by_cases n : z = p
    · subst z; exact (fillLimit (puncture o hp d) t).differentiableAt
    apply (d z ⟨hz,n⟩).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds n] with x hx
    exact Function.update_of_ne hx _ _
  rintro ⟨g,a,b⟩
  refine ⟨g,analytic o a p hp,?_⟩
  filter_upwards [(o.eventually_mem hp).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz h
  exact b ⟨hz,h⟩
abbrev GermToGlobalExtension := @p125_l03

theorem theorem_5_2_2 (o : IsOpen U) (hp : p ∈ U) (d : Holomorphic f (U \ {p}))
    (h : BoundedNear f p) : ∃ g, Holomorphic g U ∧ EqOn f g (U \ {p}) :=
  (p125_l03 o hp d).mp ((boundedExtension (puncture o hp d)).mp h)
abbrev RiemannExtension := @theorem_5_2_2

lemma meromorphicFill (h : Removable f p) : MeromorphicAt f p := by
  obtain ⟨g,a,e⟩ := h
  exact a.meromorphicAt.congr e.symm

lemma poleAvoids (h : Pole f p) : ∀ᶠ z in 𝓝[≠] p, f z ≠ 0 :=
  ((tendsto_norm_cobounded_atTop.comp h.2).eventually (eventually_gt_atTop 0)).mono
    fun _ l => norm_pos_iff.mp l

lemma inverseZero (h : Pole f p) :
    ∃ g k, ZeroOfOrder g p k ∧ f⁻¹ =ᶠ[𝓝[≠] p] g := by
  have d : Isolated f⁻¹ p := by
    filter_upwards [h.1,poleAvoids h] with z hz n
    exact hz.inv n
  have a := fillLimit d (tendsto_inv₀_cobounded.comp h.2)
  have e := fillEq f⁻¹ p 0
  obtain ⟨k,w⟩ := isolatedOrder a (by simp) (by
    filter_upwards [e,poleAvoids h] with z ez hz
    rw [← ez]; exact inv_ne_zero hz)
  exact ⟨_,k,w,e⟩

lemma meromorphicPole (h : Pole f p) : MeromorphicAt f p := by
  obtain ⟨g,k,v,e⟩ := inverseZero h
  simpa using (v.2.1.meromorphicAt.congr e.symm).inv

lemma tame (d : Isolated f p) : MeromorphicAt f p ↔ Removable f p ∨ Pole f p := by
  refine ⟨fun m => ?_,fun e => e.elim meromorphicFill meromorphicPole⟩
  rcases le_or_gt 0 (meromorphicOrderAt f p) with h|h
  · exact .inl (m.meromorphicOrderAt_nonneg_iff.mp h)
  exact .inr ⟨d,tendsto_cobounded_of_meromorphicOrderAt_neg h⟩

lemma wild (d : Isolated f p) : Essential f p ↔ ¬MeromorphicAt f p := by
  rw [tame d,not_or]
  exact ⟨fun h => h.2,fun h => ⟨d,h⟩⟩

def clearPower (f : ℂ → ℂ) (p : ℂ) (k : ℕ) := fun z => (z-p)^k*f z

lemma clearIso (d : Isolated f p) : Isolated (clearPower f p k) p := by
  filter_upwards [d] with z hz
  exact ((differentiableAt_fun_id.sub_const p).pow _).mul hz

theorem corollary_5_2_3_ii (d : Isolated f p) (h : BoundedNear (clearPower f p k) p) :
    Removable f p ∨ Pole f p := by
  have a : AnalyticAt ℂ (fun z => (z-p)^k) p := (analyticAt_id.sub analyticAt_const).pow _
  apply (tame d).mp
  apply ((meromorphicFill ((boundedExtension (clearIso d)).mp h)).div a.meromorphicAt).congr
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact mul_div_cancel_left₀ _ (pow_ne_zero k (sub_ne_zero.mpr hz))
abbrev PolynomialGrowthDichotomy := @corollary_5_2_3_ii

def definition_5_2_4 (f : ℂ → ℂ) (p : ℂ) (k : ℕ) :=
  Pole f p ∧ IsLeast {n : ℕ | BoundedNear (clearPower f p n) p} k
abbrev PoleOfOrder := definition_5_2_4
abbrev p126_l33 (f : ℂ → ℂ) (p : ℂ) := PoleOfOrder f p 1
abbrev SimplePole := p126_l33

lemma clearBound (d : Isolated f p) (m : MeromorphicAt f p) {j : ℤ}
    (e : meromorphicOrderAt f p = j) :
    BoundedNear (clearPower f p k) p ↔ 0 ≤ (k:ℤ)+j := by
  have a : MeromorphicAt (fun z => (z-p)^k) p := by fun_prop
  rw [boundedExtension (clearIso d)]
  change Removable ((fun z => (z-p)^k) * f) p ↔ _
  rw [show Removable ((fun z => (z-p)^k) * f) p ↔ _ from
    (a.mul m).meromorphicOrderAt_nonneg_iff.symm,meromorphicOrderAt_mul a m,e]
  change 0 ≤ meromorphicOrderAt ((· - p) ^ k) p + ↑j ↔ _
  rw [meromorphicOrderAt_pow_id_sub_const]
  norm_cast

lemma zeroSigned (v : ZeroOfOrder f p k) : meromorphicOrderAt f p = ((k:ℤ) : WithTop ℤ) := by
  rw [v.2.1.meromorphicOrderAt_eq,v.2.2]
  simp

lemma invSigned (v : ZeroOfOrder g p k) (e : f⁻¹ =ᶠ[𝓝[≠] p] g) :
    meromorphicOrderAt f p = ((-(k:ℤ)) : WithTop ℤ) := by
  have E : f =ᶠ[𝓝[≠] p] g⁻¹ := by simpa using e.inv
  rw [meromorphicOrderAt_congr E,meromorphicOrderAt_inv,zeroSigned v]

lemma reciprocalOrder (h : Pole f p) (v : ZeroOfOrder g p k)
    (e : f⁻¹ =ᶠ[𝓝[≠] p] g) : PoleOfOrder f p k := by
  have W := fun n => clearBound (k := n) (j := -(k:ℤ)) h.1 (meromorphicPole h) (invSigned v e)
  exact ⟨h,(W k).mpr (by omega),fun n hn => by have := (W n).mp hn; omega⟩

theorem corollary_5_2_3_i (h : Pole f p) :
    ∃ k, 0 < k ∧ PoleOfOrder f p k ∧ Removable (clearPower f p k) p := by
  obtain ⟨g,k,v,e⟩ := inverseZero h
  have b := reciprocalOrder h v e
  exact ⟨k,v.1,b,(boundedExtension (clearIso h.1)).mp b.2.1⟩
abbrev ClearPole := @corollary_5_2_3_i

theorem p126_l39 (h : PoleOfOrder f p k) :
    ∃ g, ZeroOfOrder g p k ∧ f⁻¹ =ᶠ[𝓝[≠] p] g := by
  obtain ⟨g,j,v,e⟩ := inverseZero h.1
  obtain rfl := h.2.unique (reciprocalOrder h.1 v e).2
  exact ⟨g,v,e⟩
abbrev PoleToReciprocalZero := @p126_l39

lemma poleSigned (h : PoleOfOrder f p k) :
    0 < k ∧ meromorphicOrderAt f p = ((-(k:ℤ)) : WithTop ℤ) := by
  obtain ⟨g,v,e⟩ := p126_l39 h
  exact ⟨v.1,invSigned v e⟩

theorem p126_l37 (v : ZeroOfOrder f p k) : PoleOfOrder f⁻¹ p k := by
  have t : Tendsto f (𝓝[≠] p) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by rw [← zeroValue v]; exact v.2.1.continuousAt.continuousWithinAt,
      zeroGerm v⟩
  refine reciprocalOrder ⟨?_,tendsto_inv₀_nhdsNE_zero.comp t⟩ v (by simp)
  filter_upwards [zeroGerm v,v.2.1.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
    with z n a
  exact a.differentiableAt.inv n
abbrev ZeroToReciprocalPole := @p126_l37

theorem p126_l34 (h : PoleOfOrder f p k) :
    ∃ g, AnalyticAt ℂ g p ∧ g p ≠ 0 ∧ ∀ᶠ z in 𝓝[≠] p, f z = g z / (z-p)^k := by
  obtain ⟨g,a,b,e⟩ := (meromorphicOrderAt_eq_int_iff (meromorphicPole h.1)).mp (poleSigned h).2
  exact ⟨g,a,b,by simpa [smul_eq_mul,zpow_neg,div_eq_mul_inv,mul_comm] using e⟩
abbrev PoleUnitQuotient := @p126_l34

theorem p126_l42 (h : Removable f p ∨ Pole f p) (n : ¬∀ᶠ z in 𝓝[≠] p, f z = 0) :
    ∃ j : ℤ, ∃ g, AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
      (∀ᶠ z in 𝓝[≠] p, f z = (z-p)^j*g z) ∧ meromorphicOrderAt f p = j := by
  have m := h.elim meromorphicFill meromorphicPole
  have e := WithTop.coe_untop₀_of_ne_top (mt meromorphicOrderAt_eq_top_iff.mp n)
  obtain ⟨g,a,b,c⟩ := (meromorphicOrderAt_eq_int_iff m).mp e.symm
  exact ⟨_,g,a,b,c,e.symm⟩
abbrev SignedLocalFactor := @p126_l42

theorem exercise_5_2_9 (h : PoleOfOrder f p k) :
    ∃ g, AnalyticAt ℂ g p ∧ g p = 0 ∧ deriv g p ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] p, f z = 1 / (g z)^k := by
  obtain ⟨G,v,e⟩ := p126_l39 h
  obtain ⟨U,b,o,hp⟩ := _root_.mem_nhds_iff.mp v.2.1.eventually_analyticAt
  obtain ⟨V,_,u,t,g,a,l,r,w⟩ := theorem_5_1_3 o hp (fun z hz =>
    (show AnalyticAt ℂ G z from b hz).differentiableAt) v
  refine ⟨g,analytic u a p t,l,r,?_⟩
  filter_upwards [e,(u.eventually_mem t).filter_mono nhdsWithin_le_nhds] with z hz j
  rw [← w _ j,← hz,Pi.inv_apply,one_div,inv_inv]
abbrev LocalReciprocalPower := @exercise_5_2_9

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05

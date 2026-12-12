import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.SideDerivatives

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

variable {l : Filter ℝ} {A : EReal}

def helper_endpoint (l : Filter ℝ) : Prop :=
  l = atTop ∨ l = atBot ∨ ∃ x, l = 𝓝[>] x ∨ l = 𝓝[<] x
noncomputable abbrev FiniteOrInfiniteEndpointFilter := @helper_endpoint

theorem helper_tail (hl : helper_endpoint l) {P : ℝ → Prop} (h : ∀ᶠ x in l, P x) :
    ∃ s ∈ l, OrdConnected s ∧ ∀ x ∈ s, P x := by
  rcases hl with rfl|rfl|⟨a,rfl|rfl⟩
  · obtain ⟨t,k⟩ := eventually_atTop.1 h
    exact ⟨Ici t,Ici_mem_atTop t,inferInstance,k⟩
  · obtain ⟨t,k⟩ := eventually_atBot.1 h
    exact ⟨Iic t,Iic_mem_atBot t,inferInstance,k⟩
  · obtain ⟨t,ht,k⟩ := (nhdsGT_basis a).eventually_iff.mp h
    exact ⟨Ioo a t,(nhdsGT_basis a).mem_of_mem ht,inferInstance,k⟩
  obtain ⟨t,ht,k⟩ := (nhdsLT_basis a).eventually_iff.mp h
  exact ⟨Ioo t a,(nhdsLT_basis a).mem_of_mem ht,inferInstance,k⟩
noncomputable abbrev OrderConnectedTailAtEndpoint := @helper_tail

theorem theorem_5_13_secants {s : Set ℝ} (hs : OrdConnected s) {r : ℝ}
    (h : ∀ t ∈ s, HasDerivAt f (F t) t ∧ HasDerivAt g (G t) t ∧ G t ≠ 0 ∧ F t/G t < r)
    (hx : x ∈ s) (hy : y ∈ s) (hne : g x ≠ g y) :
    (f x-f y)/(g x-g y) < r := by
  have K {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (e : u < v) (hn : g v ≠ g u) :
      (f v-f u)/(g v-g u) < r := by
    have H := hs.out hu hv
    obtain ⟨t,ht,he⟩ := theorem_5_9 (F := F) (G := G) e
      (fun z hz => (h z (H hz)).1.continuousAt.continuousWithinAt)
      (fun z hz => (h z (H (Ioo_subset_Icc_self hz))).1)
      (fun z hz => (h z (H hz)).2.1.continuousAt.continuousWithinAt)
      (fun z hz => (h z (H (Ioo_subset_Icc_self hz))).2.1)
    have k := (h t (H (Ioo_subset_Icc_self ht))).2.2
    rw [(div_eq_div_iff (sub_ne_zero.mpr hn) k.1).mpr (he.trans (mul_comm _ _))]
    exact k.2
  rcases lt_or_gt_of_ne (ne_of_apply_ne g hne) with e|e
  · rw [← neg_sub (f y), ← neg_sub (g y), neg_div_neg_eq]
    exact K hx hy e hne.symm
  exact K hy hx e hne
noncomputable abbrev DerivativeRatioControlsSecantRatio := @theorem_5_13_secants

theorem helper_infinite_upper [l.NeBot] (hl : helper_endpoint l)
    (hf : ∀ᶠ t in l, HasDerivAt f (F t) t) (hg : ∀ᶠ t in l, HasDerivAt g (G t) t)
    (hn : ∀ᶠ t in l, G t ≠ 0) (hd : Tendsto g l atTop ∨ Tendsto g l atBot)
    {r q : ℝ} (hr : ∀ᶠ t in l, F t/G t < r) (hq : r < q) :
    ∀ᶠ t in l, f t/g t < q := by
  obtain ⟨s,hs,ho,h⟩ := helper_tail hl (hf.and (hg.and (hn.and hr)))
  obtain ⟨y,hy⟩ := Filter.nonempty_of_mem hs
  have hi : Tendsto (fun t => (g t)⁻¹) l (𝓝 0) :=
    hd.elim (fun h => tendsto_inv_atTop_zero.comp h) (fun h => tendsto_inv_atBot_zero.comp h)
  have H : Tendsto (fun t => r+(f y-r*g y)/g t) l (𝓝 r) := by
    simpa [div_eq_mul_inv] using (hi.const_mul (f y-r*g y)).const_add r
  have he : ∀ᶠ t in l, 0 < (g t-g y)/g t := by
    rcases hd with k|k
    · filter_upwards [k.eventually (eventually_gt_atTop (max 0 (g y)))] with t ht
      exact div_pos (sub_pos.mpr (max_lt_iff.mp ht).2) (max_lt_iff.mp ht).1
    filter_upwards [k.eventually (eventually_lt_atBot (min 0 (g y)))] with t ht
    exact div_pos_of_neg_of_neg (sub_neg.mpr (lt_min_iff.mp ht).2) (lt_min_iff.mp ht).1
  filter_upwards [hs,he,H.eventually (gt_mem_nhds hq)] with t ht hp hq'
  have hn' : g t ≠ g y := by intro e; simp [e] at hp
  have e := theorem_5_13_secants ho h ht hy hn'
  have k := mul_lt_mul_of_pos_right e hp
  rw [div_mul_div_cancel₀ (sub_ne_zero.mpr hn')] at k
  simp only [div_eq_mul_inv] at k hq' ⊢
  have hn₀ : g t ≠ 0 := by intro e; simp [e] at hp
  linarith [congrArg (fun z : ℝ => r*z) (mul_inv_cancel₀ hn₀)]
noncomputable abbrev InfiniteDenominatorUpperEstimate := @helper_infinite_upper

theorem theorem_5_13 (hl : helper_endpoint l)
    (hf : ∀ᶠ t in l, HasDerivAt f (F t) t) (hg : ∀ᶠ t in l, HasDerivAt g (G t) t)
    (hn : ∀ᶠ t in l, G t ≠ 0)
    (hd : (Tendsto f l (𝓝 0) ∧ Tendsto g l (𝓝 0)) ∨ Tendsto g l atTop ∨ Tendsto g l atBot)
    (H : Tendsto (fun t => ((F t/G t : ℝ) : EReal)) l (𝓝 A)) :
    Tendsto (fun t => ((f t/g t : ℝ) : EReal)) l (𝓝 A) := by
  rcases hd with ⟨h,k⟩|hd
  · have h' : Tendsto (fun t => F t/G t) l (comap ((↑) : ℝ → EReal) (𝓝 A)) :=
      tendsto_comap_iff.mpr H
    change Tendsto (((↑) : ℝ → EReal) ∘ (fun t => f t/g t)) l _
    apply tendsto_comap_iff.mp
    rcases hl with rfl|rfl|⟨x,rfl|rfl⟩
    · exact HasDerivAt.lhopital_zero_atTop hf hg hn h k h'
    · exact HasDerivAt.lhopital_zero_atBot hf hg hn h k h'
    · exact HasDerivAt.lhopital_zero_nhdsGT hf hg hn h k h'
    exact HasDerivAt.lhopital_zero_nhdsLT hf hg hn h k h'
  haveI : l.NeBot := by rcases hl with rfl|rfl|⟨x,rfl|rfl⟩ <;> infer_instance
  apply tendsto_order.mpr
  constructor
  · intro p hp
    obtain ⟨q,hpq,hqa⟩ := EReal.exists_between_coe_real hp
    obtain ⟨r,hqr,hra⟩ := EReal.exists_between_coe_real hqa
    have he : ∀ᶠ t in l, (-F t)/G t < -r := by
      filter_upwards [H.eventually (lt_mem_nhds hra)] with t ht
      rw [neg_div]
      exact neg_lt_neg (EReal.coe_lt_coe_iff.mp ht)
    have hk := helper_infinite_upper (F := -F) (f := -f) hl (hf.mono fun _ h => h.neg)
      hg hn hd he (neg_lt_neg (EReal.coe_lt_coe_iff.mp hqr))
    filter_upwards [hk] with t ht
    simp only [Pi.neg_apply,neg_div,neg_lt_neg_iff] at ht
    exact hpq.trans (EReal.coe_lt_coe_iff.mpr ht)
  intro p hp
  obtain ⟨q,haq,hqp⟩ := EReal.exists_between_coe_real hp
  obtain ⟨r,har,hrq⟩ := EReal.exists_between_coe_real haq
  have he := (H.eventually (gt_mem_nhds har)).mono fun _ ht => EReal.coe_lt_coe_iff.mp ht
  filter_upwards [helper_infinite_upper hl hf hg hn hd he (EReal.coe_lt_coe_iff.mp hrq)] with t ht
  exact (EReal.coe_lt_coe_iff.mpr ht).trans hqp
noncomputable abbrev ExtendedRealLHopitalAtEitherEndpoint := @theorem_5_13

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05

import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.Series

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Set Metric Filter OnePoint Chapter01 Chapter02 Chapter03 Chapter05 Chapter08
open scoped Topology
variable {U K S : Set ℂ} {p q : ℂ} {f g : ℂ → ℂ} {k : ℕ}

structure DataAt where
  order : ℕ
  pos : 0 < order
  coeff : ℕ → ℂ
  top : coeff order ≠ 0

def p217_l16 (a : DataAt) (p z : ℂ) :=
  ∑ i ∈ Finset.range a.order, a.coeff (i+1) / (z-p)^(i+1)
abbrev PolarSum := p217_l16

lemma polarDiff (a : DataAt) (h : q ≠ p) : DifferentiableAt ℂ (PolarSum a p) q :=
  DifferentiableAt.fun_sum fun i _ => (differentiableAt_const _).div
    ((differentiableAt_id.sub_const _).pow _) (pow_ne_zero _ (sub_ne_zero.mpr h))

lemma quotientGerm (v : 0 < k) (d : Isolated f p)
    (a : AnalyticAt ℂ g p) (b : g p ≠ 0)
    (e : ∀ᶠ z in 𝓝[≠] p, f z = g z / (z-p)^k) : PoleOfOrder f p k := by
  let H := fun z : ℂ => (z-p)^k
  have A : AnalyticAt ℂ H p := by unfold H; fun_prop
  have Z : ZeroOfOrder H p k := ⟨v,A,A.analyticOrderAt_eq_natCast.mpr
    ⟨fun _ => 1,analyticAt_const,one_ne_zero,by simp [H]⟩⟩
  have r := ratioPole a b Z
  obtain ⟨w,j,l⟩ := p126_l39 r
  have m : f =ᶠ[𝓝[≠] p] g/H := e
  exact reciprocalOrder ⟨d,r.1.2.congr' m.symm⟩ j (m.inv.trans l)

theorem p217_l34 (a : DataAt) (d : AnalyticAt ℂ (fun z => f z-PolarSum a p z) p) :
    PoleOfOrder f p a.order := by
  let G := fun z => f z - PolarSum a p z
  let N := fun z => ∑ i ∈ Finset.range a.order, a.coeff (i+1)*(z-p)^(a.order-(i+1))
  have B : AnalyticAt ℂ N p := by
    have h : Differentiable ℂ N := fun z => DifferentiableAt.fun_sum fun i _ => by fun_prop
    exact h.analyticAt _
  have n : N p = a.coeff a.order := by
    unfold N
    rw [Finset.sum_eq_single_of_mem (a.order-1) (Finset.mem_range.mpr (by have := a.pos; omega))]
    · simp [Nat.sub_add_cancel a.pos]
    intro i hi l
    have u := Finset.mem_range.mp hi
    rw [sub_self,zero_pow (by omega : a.order-(i+1) ≠ 0),mul_zero]
  have A : AnalyticAt ℂ (fun z => N z + (z-p)^a.order * G z) p :=
    B.add ((((analyticAt_id.sub analyticAt_const).pow _)).mul d)
  have i : Isolated f p := by
    filter_upwards [d.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z dz hz
    have v : DifferentiableAt ℂ (f - PolarSum a p) z := dz.differentiableAt
    simpa using v.add (polarDiff a (show z ≠ p from hz))
  apply quotientGerm a.pos i A
  · simpa [n,zero_pow a.pos.ne'] using a.top
  filter_upwards [self_mem_nhdsWithin] with z hz
  have l := sub_ne_zero.mpr (show z ≠ p from hz)
  have m : N z = PolarSum a p z * (z-p)^a.order := by
    unfold N PolarSum p217_l16
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := Finset.mem_range.mp hj
    rw [pow_sub₀ _ l (by omega : j+1 ≤ a.order)]
    simp only [div_eq_mul_inv]; ring
  rw [eq_div_iff (pow_ne_zero _ l),m]
  unfold G; ring
abbrev PreservePolarOrder := @p217_l34

theorem p217_l24 (a : DataAt) (p : ℂ) :
    PoleOfOrder (PolarSum a p) p a.order ∧ Holomorphic (PolarSum a p) {p}ᶜ :=
  ⟨p217_l34 a (by simp only [sub_self]; exact analyticAt_const),fun _ h => polarDiff a h⟩
abbrev SinglePolarModel := p217_l24

theorem p217_l25 (a b : DataAt) (h : p ≠ q) :
    let F := PolarSum a p + PolarSum b q
    Holomorphic F {p,q}ᶜ ∧ PoleOfOrder F p a.order ∧ PoleOfOrder F q b.order ∧
      AnalyticAt ℂ (F - PolarSum a p) p ∧ AnalyticAt ℂ (F - PolarSum b q) q := by
  intro F
  have t : AnalyticAt ℂ (F - PolarSum a p) p := by
    simpa [F] using analytic isClosed_singleton.isOpen_compl (p217_l24 b q).2 p h
  have u : AnalyticAt ℂ (F - PolarSum b q) q := by
    simpa [F] using analytic isClosed_singleton.isOpen_compl (p217_l24 a p).2 q h.symm
  exact ⟨fun z hz => (polarDiff a (fun l => hz (Or.inl l))).add
    (polarDiff b (fun l => hz (Or.inr l))),p217_l34 a t,p217_l34 b u,t,u⟩
abbrev TwoPolarModels := @p217_l25

theorem theorem_9_4_1 (o : IsOpen U) (s : S ⊆ U) (h : sparse U S) (a : ℂ → DataAt) :
    ∃ f, WithPoles f U S ∧ ∀ p ∈ S, PoleOfOrder f p (a p).order ∧
      AnalyticAt ℂ (fun z => f z-PolarSum (a p) p z) p := by
  obtain ⟨f,d,t⟩ := synthesize (P := fun p => PolarSum (a p) p) o s h
    (fun p _ _ n => polarDiff (a p) n)
  have v p hp := p217_l34 (a p) (t p hp)
  exact ⟨f,⟨s,sparseOpen o h,fun _ m => h _ (s m),d,fun p hp => (v p hp).1⟩,
    fun p hp => ⟨v p hp,t p hp⟩⟩
abbrev PrescribedPrincipalParts := @theorem_9_4_1

theorem exercise_9_4_3_counterexample :
    let U : Set ℂ := univ
    let K : Set ℂ := ∅
    let P := fun z : ℂ => (0:ℂ)/(z-0)
    IsOpen U ∧ (0:ℂ) ∈ U ∧ Holomorphic (fun _ => 0) U ∧ IsCompact K ∧ K ⊆ U \ {0} ∧
      ¬ Bornology.IsBounded (connectedComponentIn Kᶜ 0) ∧
      ¬ ∃ g, Pole g 0 ∧ Removable (fun z => g z-P z) 0 := by
  intro U K P
  refine ⟨isOpen_univ,trivial,fun _ _ => differentiableAt_const _,isCompact_empty,
    empty_subset _,?_,?_⟩
  · have j : Kᶜ = univ := compl_empty
    rw [j,isConnected_univ.isPreconnected.connectedComponentIn (mem_univ _)]
    intro b
    obtain ⟨R,w⟩ := b.exists_norm_le
    obtain ⟨n,e⟩ := exists_nat_gt R
    exact e.not_ge (by simpa using w (n:ℂ) trivial)
  rintro ⟨g,h,r⟩
  have a : Removable g 0 := by simpa [P] using r
  obtain ⟨c,t⟩ := finiteLimit a
  exact not_tendsto_atTop_of_tendsto_nhds t.norm (tendsto_norm_cobounded_atTop.comp h.2)
abbrev ZeroPrincipalPartCannotGivePole := exercise_9_4_3_counterexample

theorem exercise_9_4_3_corrected (o : IsOpen U) (hp : p ∈ U) (d : Holomorphic f U)
    (a : DataAt) (k : IsCompact K) (s : K ⊆ U \ {p})
    (v : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ p)) {ε : ℝ} (e : 0 < ε) :
    ∃ g, Holomorphic g (U \ {p}) ∧ PoleOfOrder g p a.order ∧
      AnalyticAt ℂ (fun z => g z-PolarSum a p z) p ∧ ∀ z ∈ K, ‖f z-g z‖ < ε := by
  have m := fromExterior k (fun b => (s b).2 rfl) v
  have l := ratAlg k (singleton_subset_iff.mpr infinityOutside)
  have t : p210_l149 K (Rat {∞}) (PolarSum a p) := by
    unfold PolarSum p217_l16
    simp only [div_eq_mul_inv,← inv_pow]
    exact linearSum (nearLinear l.linear) _ _ fun i _ =>
      (nearLinear l.linear).scale _ (exercise_9_2_1_a l.bounded (fun _ _ x y => .mul x y) m i)
  obtain ⟨R,b,w⟩ := t ε e
  have r := ratDiff (U := U) (singleton_subset_iff.mpr infinityOutside) b
  let g := fun z => f z + (PolarSum a p z-R z)
  have A : AnalyticAt ℂ (fun z => g z-PolarSum a p z) p := by
    convert! (analytic o d p hp).sub (r.analyticOnNhd o _ hp) using 1
    funext z; simp [g]; ring
  refine ⟨g,fun z hz => (d z hz.1).add ((polarDiff a hz.2).sub
    (r.differentiableAt (o.mem_nhds hz.1))),p217_l34 a A,A,fun z hz => ?_⟩
  simpa [g,dist_eq_norm] using (show dist (R z) (PolarSum a p z) < ε by rw [dist_comm]; exact w z hz)
abbrev ApproximateWithInsertedPole := @exercise_9_4_3_corrected

theorem exercise_9_4_5 (o : IsOpen U) (s : S ⊆ U) (h : sparse U S)
    (P : ℂ → ℂ → ℂ) (d : regularOff S P) (e : ∀ p ∈ S, Essential (P p) p) :
    ∃ f, Holomorphic f (U \ S) ∧ ∀ p ∈ S, Essential f p ∧
      AnalyticAt ℂ (fun z => f z-P p z) p := by
  obtain ⟨f,a,t⟩ := synthesize o s h d
  refine ⟨f,a,fun p hp => ⟨?_,t p hp⟩⟩
  have i : Isolated f p := by
    filter_upwards [(o.eventually_mem (s hp)).filter_mono nhdsWithin_le_nhds,h p (s hp)]
      with z hz n
    exact a z ⟨hz,n⟩
  apply (wild i).mpr
  intro b
  apply (wild (e p hp).1).mp (e p hp)
  have l : MeromorphicAt (f - P p) p := (t p hp).meromorphicAt
  simpa using b.sub l
abbrev PrescribeEssentialGerms := @exercise_9_4_5

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09

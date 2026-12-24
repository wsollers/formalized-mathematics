import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.SheetSelection
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.AnalyticDivision
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.PowerSums

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Function Metric Polynomial SheetSelection
open scoped Topology
variable {n k : ℕ}

namespace ComponentFactor

lemma productForm (a : Space k) :
    rootProduct a = ∏ i, (X - C (a i)) := by
  simp [rootProduct,Finset.prod,Function.comp_def]

lemma permute {a b : Space k} (ha : Injective a) (hb : Injective b)
    (same : range a = range b) : rootProduct a = rootProduct b := by
  have pick (i) : ∃ j, b j = a i := same.subset (mem_range_self i)
  choose σ e using pick
  have bij : Bijective σ := by
    constructor
    · intro i j h
      exact ha (by rw [← e i,← e j,h])
    intro j
    obtain ⟨i,h⟩ := same.symm.subset (mem_range_self j)
    exact ⟨i,hb ((e i).trans h)⟩
  rw [productForm,productForm]
  exact Fintype.prod_equiv (Equiv.ofBijective σ bij) _ _ fun i => by simp [e]

def factor (k : ℕ) (Z : Set ℂ) : ℂ[X] := by
  classical
  exact if h : ∃ b : Space k, Injective b ∧ range b = Z then rootProduct h.choose else 0

lemma labels {a : Space k} (inj : Injective a) :
    factor k (range a) = rootProduct a := by
  classical
  have h : ∃ b : Space k, Injective b ∧ range b = range a := ⟨a,inj,rfl⟩
  rw [factor,dif_pos h]
  exact permute h.choose_spec.1 inj h.choose_spec.2

lemma coefficient (i : Fin k) :
    Differentiable ℂ (fun a : Space k => (rootProduct a).coeff i.val) := by
  have power (m : ℕ) : DifferentiableOn ℂ (fun a : Space k => ∑ j, a j ^ m) univ := by
    fun_prop
  have elementary := powerToElementary (α := id) power (Nat.sub_le k i.val)
  apply differentiableOn_univ.mp
  apply ((differentiableOn_const ((-1 : ℂ) ^ (k-i.val))).mul elementary).congr
  intro x _
  have formula := p171_l40 (P := rootProduct x) (monic_multisetProd_X_sub_C _)
    (i := i.val) (by rw [productDegree]; exact i.isLt.le)
  rw [productDegree, rootProduct, roots_multiset_prod_X_sub_C] at formula
  exact formula



variable {U B : Set (Space n)} {D : Set ℂ} {S : Set (Space (n+1))}
    {Δ : Space n → ℂ}

def orders (S : Set (Space (n+1))) (B : Set (Space n)) (k : ℕ) :=
  ∀ x ∈ B, ∃ V, Chapter00.Domain V ∧ x ∈ V ∧ V ⊆ B ∧ ordered S V k

lemma orderAt (ord : orders S B k) {x} (hx : x ∈ B) :
    ∃ a : Space k, Injective a ∧ values S x = range a := by
  obtain ⟨_,_,h,_,β,_,l⟩ := ord x hx
  exact ⟨_,l _ h⟩

lemma extendCoefficient (u : Chapter00.Domain U) (g : DifferentiableOn ℂ Δ U)
    (ne : ¬ EqOn Δ 0 U) (ord : orders S (regularSet U Δ) k)
    (bounded : Bornology.IsBounded D) (inside : ∀ z ∈ S, z 0 ∈ D) (i : Fin k) :
    ∃ f : Space n → ℂ, DifferentiableOn ℂ f U ∧
      EqOn f (fun x => (factor k (values S x)).coeff i.val) (regularSet U Δ) := by
  let a := fun x => (factor k (values S x)).coeff i.val
  have hol := of_joint u.1 g
  have diff : DifferentiableOn ℂ a (regularSet U Δ) := by
    intro x hx
    obtain ⟨V,v,hxv,_,β,d,eq⟩ := ord x hx
    have localDiff : DifferentiableAt ℂ (fun y i => β i y) x :=
      differentiableAt_pi.mpr fun j => (d j).differentiableAt (v.1.mem_nhds hxv)
    apply DifferentiableAt.differentiableWithinAt
    apply (((coefficient i) _).comp x localDiff).congr_of_eventuallyEq
    filter_upwards [v.1.mem_nhds hxv] with y hy
    unfold a
    rw [(eq y hy).2,labels (eq y hy).1]
    rfl
  have bound : p040_l43 U (regularSet U Δ) a := by
    obtain ⟨r,sub⟩ := bounded.subset_closedBall 0
    have compact : IsCompact {b : Space k | ∀ j, b j ∈ closedBall 0 r} :=
      isCompact_pi_infinite fun _ => isCompact_closedBall _ _
    obtain ⟨M,bound⟩ := compact.exists_bound_of_continuousOn (coefficient i).continuous.continuousOn
    intro x _
    refine ⟨M,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨b,inj,e⟩ := orderAt ord hy
    unfold a
    rw [e,labels inj]
    refine bound b fun j => sub ?_
    have mem : b j ∈ values S y := e.symm ▸ mem_range_self j
    exact inside (graph (fun _ => b j) y) mem
  obtain ⟨f,hf,eq,_⟩ :=
    theorem_1_6_1 u hol ne (of_joint (p041_l37 u hol ne).1 diff) bound
  exact ⟨f,joint u.1 hf,eq⟩

lemma extendProduct (u : Chapter00.Domain U) (g : DifferentiableOn ℂ Δ U)
    (ne : ¬ EqOn Δ 0 U) (ord : orders S (regularSet U Δ) k)
    (bounded : Bornology.IsBounded D) (inside : ∀ z ∈ S, z 0 ∈ D) :
    ∃ c : Space n → Space k, DifferentiableOn ℂ c U ∧
      ∀ x ∈ regularSet U Δ, ∀ a : Space k, Injective a → values S x = range a →
        universal (c x) = rootProduct a := by
  choose f diff eq using extendCoefficient u g ne ord bounded inside
  refine ⟨fun x i => f i x,differentiableOn_pi.mpr diff,?_⟩
  intro x hx a inj e
  have coeffs : (fun i => f i x) = fun i : Fin k => (rootProduct a).coeff i.val := by
    funext i
    exact (eq i hx).trans (by simp only [e,labels inj])
  change universal (fun i => f i x) = _
  rw [coeffs]
  exact universal_of_monic _ (monic_multisetProd_X_sub_C _) (productDegree a)


lemma combine_continuous :
    Continuous (fun q : Space n × ℂ => (Fin.cons q.2 q.1 : Space (n+1))) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp <;> fun_prop

lemma join_base (z : Space (n+1)) : (Fin.cons (z 0) (base z) : Space (n+1)) = z :=
  reconstruct (α := fun _ => z 0) rfl

lemma eval_order {a : Space k} {x : Space n} {t : ℂ}
    (e : values S x = range a) :
    (rootProduct a).eval t = 0 ↔ (Fin.cons t x : Space (n+1)) ∈ S := by
  change _ ↔ t ∈ values S x
  rw [e,productForm]
  simp [eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]
  exact exists_congr fun i => eq_comm


/-- Translate the chosen height to zero. On a small circle avoiding
the remaining roots, the argument principle keeps the positive
central multiplicity constant as the coefficients move. -/
lemma persistent {a : Space k} {t : ℂ} (root : (universal a).eval t = 0)
    {r : ℝ} (rp : 0 < r) :
    ∀ᶠ b in 𝓝 a, ∃ w ∈ ball t r, (universal b).eval w = 0 := by
  let F := fun z : Space k × ℂ => (universal z.1).eval (t + z.2)
  have analytic (z) : AnalyticAt ℂ F z := by
    have coord : AnalyticAt ℂ (fun q : Space k × ℂ => t + q.2) z :=
      analyticAt_const.add ((ContinuousLinearMap.snd ℂ (Space k) ℂ).analyticAt z)
    have coeff (i : Fin k) : AnalyticAt ℂ (fun q : Space k × ℂ => q.1 i) z :=
      ((ContinuousLinearMap.proj i : Space k →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ (Space k) ℂ)).analyticAt z
    have sum := Finset.analyticAt_sum (𝕜 := ℂ)
      (f := fun i : Fin k => fun q : Space k × ℂ => q.1 i * (t + q.2)^i.val)
      Finset.univ (fun i _ => (coeff i).mul (coord.pow _))
    convert! (coord.pow k).add sum using 1
    funext q
    simp [F,universal,low,eval_finsetSum,eval_monomial,Finset.sum_apply]
  let P := (universal a).comp (C t + X)
  have nz : P ≠ 0 := by
    have mon := ((universal_distinguished k).2.2.1 a trivial).1
    simpa only [P,add_comm (C t) X] using (mon.comp_X_add_C t).ne_zero
  have eval (w : ℂ) : P.eval w = F (a,w) := by simp [P,eval_comp,F]
  have simple : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → F (a,w) ≠ 0 := by
    have finite := (P.roots.toFinset.finite_toSet.sdiff (t := {0})).isClosed
    filter_upwards [finite.isOpen_compl.mem_nhds (show (0 : ℂ) ∈
      ((↑P.roots.toFinset : Set ℂ) \ {0})ᶜ by simp)] with w avoid
    intro nw e
    exact avoid ⟨by simpa [mem_roots nz,IsRoot,eval] using e,nw⟩
  obtain ⟨s,sp,sub⟩ := Metric.mem_nhds_iff.mp simple
  obtain ⟨ρ,pos,lt⟩ := exists_between (lt_min rp sp)
  have edge : ∀ᶠ b in 𝓝 a, ∀ w ∈ sphere (0 : ℂ) ρ, F (b,w) ≠ 0 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro w hw
    exact (analytic (a,w)).continuousAt.eventually_ne
      (sub ((mem_sphere.mp hw).trans_lt (lt_min_iff.mp lt).2) (ne_of_mem_sphere hw pos.ne'))
  obtain ⟨δ,dp,face⟩ := Metric.mem_nhds_iff.mp edge
  have central : AppendixB.CountIn (fiber F a) (ball 0 ρ) (P.rootMultiplicity 0) := by
    refine ⟨{0},?_,?_,?_⟩
    · intro w
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨mem_ball_self pos,by simpa [fiber,F] using root⟩
      · exact fun h => Classical.byContradiction fun ne =>
          sub ((mem_ball.mp h.1).trans (lt_min_iff.mp lt).2) ne h.2
    · simp [show fiber F a = (fun w => P.eval w) from (funext eval).symm,p171_l30 _ nz]
    · simp [analyticOrderNatAt,show fiber F a = (fun w => P.eval w) from
        (funext eval).symm,p171_l30 _ nz]
  have positive : 0 < P.rootMultiplicity 0 :=
    (rootMultiplicity_pos nz).mpr (by simpa [IsRoot,eval,F] using root)
  filter_upwards [ball_mem_nhds a dp] with b hb
  have count := (p170_l34 (f := F) pos isPreconnected_ball (fun _ _ _ _ => analytic _)
    (fun _ h => face h) (mem_ball_self dp : a ∈ ball a δ) central b hb).1
  obtain ⟨β,S,zeros,cover,_⟩ := labelZeros count
  obtain ⟨small,zero⟩ := (zeros _).mp (cover ⟨0,positive⟩)
  exact ⟨t + β ⟨0,positive⟩,by simpa [mem_ball,dist_eq_norm_sub] using (mem_ball.mp small).trans (lt_min_iff.mp lt).1,
    show (universal b).eval (t + β ⟨0,positive⟩) = 0 from zero⟩

lemma approach {c : Space n → Space k} (o : IsOpen U) (hc : DifferentiableOn ℂ c U)
    (dense : U ⊆ closure B) (ord : orders S B k)
    (product : ∀ x ∈ B, ∀ a : Space k, Injective a → values S x = range a →
      universal (c x) = rootProduct a) {z : Space (n+1)} (hz : base z ∈ U)
    (zero : (universal (c (base z))).eval (z 0) = 0) : z ∈ closure S := by
  by_contra outside
  let x := base z
  let t := z 0
  have around : (fun q : Space n × ℂ => (Fin.cons q.2 q.1 : Space (n+1))) ⁻¹'
      (closure S)ᶜ ∈ 𝓝 (x,t) :=
    combine_continuous.continuousAt.preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds (by simpa [x,t,join_base] using outside))
  obtain ⟨r,rp,exclude⟩ := Metric.mem_nhds_iff.mp around
  have near := (hc.continuousOn.continuousAt (o.mem_nhds hz)).eventually
    (persistent (t := t) zero rp)
  obtain ⟨y,⟨close,w,inside,root⟩,hy⟩ := mem_closure_iff_nhds.mp (dense hz) _
    (inter_mem (ball_mem_nhds x rp) near)
  obtain ⟨a,inj,e⟩ := orderAt ord hy
  rw [product y hy a inj e] at root
  have inBall : (y,w) ∈ ball (x,t) r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨close,inside⟩
  exact exclude inBall (subset_closure ((eval_order e).mp root))


lemma closedZeros {P : Space n → ℂ[X]}
    (o : IsOpen U)
    (cont : DifferentiableOn ℂ (fun z : Space n × ℂ => (P z.1).eval z.2) (U ×ˢ univ))
    (zero : ∀ w ∈ S, (P (base w)).eval (w 0) = 0)
    {z} (hz : base z ∈ U) (mem : z ∈ closure S) : (P (base z)).eval (z 0) = 0 := by
  have continuous : ContinuousAt (fun w : Space (n+1) => (P (base w)).eval (w 0)) z :=
    (cont.continuousOn.continuousAt ((o.prod isOpen_univ).mem_nhds
      (show (base z,z 0) ∈ U ×ˢ univ from ⟨hz,trivial⟩))).comp (f := fun w : Space (n+1) => (base w,w 0))
        (base.continuous.prodMk (continuous_apply 0)).continuousAt
  by_contra ne
  obtain ⟨w,nz,member⟩ := mem_closure_iff_nhds.mp mem _ (continuous.eventually_ne ne)
  exact nz (zero w member)

lemma distinguished {Q : ℂ[X]} (monic : Q.Monic) (degree : Q.natDegree = k)
    (only : ∀ t : ℂ, Q.eval t = 0 → t = 0) : Q = X ^ k := by
  have splits := IsAlgClosed.splits Q
  have zero : Q.roots = Multiset.replicate k 0 := by
    rw [← degree,splits.natDegree_eq_card_roots]
    exact Multiset.eq_replicate_card.mpr fun t ht => only _ ((mem_roots monic.ne_zero).mp ht)
  exact (splits.eq_prod_roots_of_monic monic).trans (by simp [zero])

end ComponentFactor
open ComponentFactor


/-- The product on one component in Theorem 6.6.1. Its roots are
simple away from the discriminant. Over the discriminant its zero
set is the relative closure of the component. -/
theorem p188_l32 {U : Set (Space n)} {D : Set ℂ}
    {S : Set (Space (n+1))} {Δ : Space n → ℂ} {m : ℕ} {P : Space n → ℂ[X]}
    (u : Chapter00.Domain U) (g : DifferentiableOn ℂ Δ U) (ne : ¬ EqOn Δ 0 U)
    (bounded : Bornology.IsBounded D) (poly : WeierstrassPolynomial U m P)
    (sub : S ⊆ tube (regularSet U Δ) D) (cut : ∀ z ∈ S, (P (base z)).eval (z 0) = 0)
    (ord : orders S (regularSet U Δ) k) :
    ∃ Q : Space n → ℂ[X], WeierstrassPolynomial U k Q ∧
      (∀ x ∈ regularSet U Δ, (Q x).roots.Nodup ∧
        (∀ a : Space k, Injective a → values S x = range a → Q x = ∏ i, (X - C (a i))) ∧
        ∀ t : ℂ, (Q x).eval t = 0 ↔ (Fin.cons t x : Space (n+1)) ∈ S) ∧
      ∀ z ∈ tube U D, (Q (base z)).eval (z 0) = 0 ↔ z ∈ closure S := by
  obtain ⟨c,d,product⟩ := extendProduct u g ne ord bounded (fun z hz => (sub hz).2)
  let Q := fun x => universal (c x)
  have dense := (p041_l37 u (of_joint u.1 g) ne).2
  have limit {z : Space (n+1)} (h : base z ∈ U)
      (root : (Q (base z)).eval (z 0) = 0) : z ∈ closure S :=
    approach u.1 d dense ord product h root
  have center : Q 0 = X ^ k := by
    have mon := (universal_distinguished k).2.2.1 (c 0) trivial
    apply distinguished mon.1 mon.2
    intro t root
    let z := SheetSelection.graph (fun _ : Space n => t) 0
    have hz : base z ∈ U := by simpa [z] using poly.2.1
    have mem : z ∈ closure S := limit hz (by simpa [z,Q] using root)
    have zero := closedZeros u.1 (weier_diff poly univ) cut hz mem
    simp only [z,project,height,poly.2.2.2.1,eval_pow,eval_X] at zero
    exact eq_zero_of_pow_eq_zero zero
  have dist : WeierstrassPolynomial U k Q := by
    refine ⟨u.1,poly.2.1,fun x _ => (universal_distinguished k).2.2.1 (c x) trivial,center,?_⟩
    intro i hi
    exact ((differentiableOn_pi.mp d) ⟨i,hi⟩).congr fun x _ => universal_coeff (c x) ⟨i,hi⟩
  have simple (x) (hx : x ∈ regularSet U Δ) :
      (Q x).roots.Nodup ∧ ∀ t : ℂ, (Q x).eval t = 0 ↔ (Fin.cons t x : Space (n+1)) ∈ S := by
    obtain ⟨a,inj,e⟩ := orderAt ord hx
    change (universal (c x)).roots.Nodup ∧ ∀ t : ℂ,
      (universal (c x)).eval t = 0 ↔ (Fin.cons t x : Space (n+1)) ∈ S
    rw [product x hx a inj e]
    refine ⟨?_,fun _ => eval_order e⟩
    rw [rootProduct,roots_multiset_prod_X_sub_C]
    exact Finset.univ.nodup.map inj
  refine ⟨Q,dist,fun x hx => ⟨(simple x hx).1,?_,(simple x hx).2⟩,?_⟩
  · intro a inj e
    exact (product x hx a inj e).trans (productForm a)
  · intro z hz
    refine ⟨limit hz.1,closedZeros u.1 (weier_diff dist univ) ?_ hz.1⟩
    intro w hw
    exact ((simple _ (sub hw).1).2 _).mpr (by rw [join_base]; exact hw)
abbrev DistinguishedComponentPolynomial := @p188_l32


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

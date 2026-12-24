import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.FiniteProjection
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Function Metric Polynomial
open scoped Topology

namespace AnalyticRadical

section Algebra
variable {R S : Type} [CommRing R] [CommRing S]

/-- If a monic relation holds modulo the prime and the element is
in the larger ideal, its constant term belongs to both. Cancel the
variable and repeat. -/
lemma descend (φ : R →+* S) {J P : Ideal S} (prime : P.IsPrime)
    (le : P ≤ J) (back : ∀ a, φ a ∈ J → φ a ∈ P)
    {x : S} (mem : x ∈ J) (p : R[X]) (mon : p.Monic) (zero : p.eval₂ φ x ∈ P) : x ∈ P := by
  by_contra outside
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_cases small : p.natDegree = 0
    · rw [mon.natDegree_eq_zero.mp small,eval₂_one] at zero
      exact prime.one_notMem zero
    have e := congrArg (eval₂RingHom φ x) (divX_mul_X_add p)
    rw [map_add,map_mul,coe_eval₂RingHom,eval₂_C,eval₂_X] at e
    have sum : p.divX.eval₂ φ x * x + φ (p.coeff 0) ∈ P := e.symm ▸ zero
    have const := back _ ((J.add_mem_iff_right (J.mul_mem_left _ mem)).mp (le sum))
    have root := (prime.mem_or_mem ((P.add_mem_iff_left const).mp sum)).resolve_right outside
    have deg := natDegree_divX_eq_natDegree_tsub_one (p := p)
    have lead : p.divX.Monic := by
      rw [Monic,leadingCoeff,deg,coeff_divX,Nat.sub_add_cancel (by omega)]
      exact mon
    exact ih _ (by omega) p.divX lead root rfl

lemma integralEval (φ : R →+* S) {x : S} (hx : φ.IsIntegralElem x) (p : R[X]) :
    φ.IsIntegralElem (p.eval₂ φ x) := by
  induction p using Polynomial.induction_on with
  | C a => rw [eval₂_C]; exact φ.isIntegralElem_map
  | add p q hp hq => rw [eval₂_add]; exact RingHom.IsIntegralElem.add _ hp hq
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,eval₂_mul,eval₂_X]
    exact RingHom.IsIntegralElem.mul _ h hx

lemma compare (φ : R →+* S) {J P : Ideal S} (prime : P.IsPrime)
    (le : P ≤ J) (back : ∀ a, φ a ∈ J → φ a ∈ P)
    {v : S} {p : R[X]} (mon : p.Monic) (van : p.eval₂ φ v ∈ P)
    {x : S} (mem : x ∈ J) (q : S) (r : R[X])
    (eq : x = q * p.eval₂ φ v + r.eval₂ φ v) : x ∈ P := by
  let ψ := Ideal.Quotient.mk P
  have int : (ψ.comp φ).IsIntegralElem (ψ v) :=
    ⟨p,mon,by rw [← hom_eval₂]; exact Ideal.Quotient.eq_zero_iff_mem.mpr van⟩
  have integral : (ψ.comp φ).IsIntegralElem (ψ x) := by
    rw [eq,map_add,map_mul,show ψ (p.eval₂ φ v) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr van,mul_zero,zero_add,hom_eval₂]
    exact integralEval _ int _
  obtain ⟨s,hs,root⟩ := integral
  apply descend φ prime le back mem s hs
  rw [← hom_eval₂] at root
  exact Ideal.Quotient.eq_zero_iff_mem.mp root
end Algebra

variable {m n k : ℕ}

abbrev raw (n : ℕ) := Space n → ℂ

def terms (c : Space n → Space k) : (raw n)[X] :=
  ∑ i : Fin k, monomial i.val (fun x => c x i)

def specializeAt (n : ℕ) (x : Space n) : raw n →+* ℂ := Pi.evalRingHom _ x

def includeGerms (n : ℕ) : BaseRing n →+* Germ (𝓝 (0:Space n)) ℂ :=
  (definition_6_1_2 0).subtype

lemma at_terms (x : Space n) (c : Space n → Space k) :
    (terms c).map (specializeAt n x) = low (c x) := by
  simp [terms,low,Polynomial.map_sum,specializeAt]

lemma terms_germ (c : Space n → Space k)
    (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) :
    (terms c).map (p167_l09 0) = (lowPoly c d).map (includeGerms n) := by
  simp only [terms,lowPoly,Polynomial.map_sum,Polynomial.map_monomial]
  rfl

def sumPoly {R : Type} [CommRing R] (b : Fin m → R[X]) (a : R) :=
  ∑ i, C (a ^ i.val) * b i

lemma maps {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (b : Fin m → R[X]) (a : R) :
    (sumPoly b a).map φ = sumPoly (fun i => (b i).map φ) (φ a) := by
  simp [sumPoly,Polynomial.map_sum,Polynomial.map_mul]

def scalar (n : ℕ) (a : ℂ) : BaseRing n :=
  germ 0 (fun _ => a) (Eventually.of_forall fun _ => differentiableAt_const _)

def relation (c : Space n → Space k) (b : Fin m → Space n → Space k) (a : ℂ) (x : Space n) :=
  resultant (universal (c x)) (FiniteProjection.combination (fun j => low (b j x)) a) k k

lemma specialize (c : Space n → Space k) (dc : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x)
    (b : Fin m → Space n → Space k) (db : ∀ i, ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ (b i) x)
    (a : ℂ) :
    (resultant (X^k + lowPoly c dc)
      (sumPoly (fun j => lowPoly (b j) (db j)) (scalar n a)) k k).val =
    p167_l09 0 (relation c b a) := by
  let F : (raw n)[X] := X ^ k + terms c
  let G := sumPoly (fun j => terms (b j)) (fun _ : Space n => a)
  have eq : relation c b a = resultant F G k k := by
    funext x
    change _ = specializeAt n x (resultant F G k k)
    rw [← resultant_map_map]
    unfold F G
    rw [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,at_terms,maps]
    rw [show (fun i => (terms (b i)).map (specializeAt n x)) = (fun i => low (b i x))
      from funext fun i => at_terms x (b i)]
    rfl
  rw [eq,← resultant_map_map]
  change includeGerms n _ = _
  rw [← resultant_map_map]
  unfold F G
  rw [Polynomial.map_add,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_X,maps,maps,terms_germ c dc]
  rw [show (fun i => (terms (b i)).map (p167_l09 0)) =
      (fun i => (lowPoly (b i) (db i)).map (includeGerms n))
    from funext fun i => terms_germ (b i) (db i)]
  rfl

/-- Uniformize the exceptional scalar choices along a hypothetical
sequence of bad fibers. There are only countably many forbidden
parameters on the sequence, since each fiber has finitely many roots. -/
lemma commonGerm {X : Set (Space n)} (c : Space n → Space k) (b : Fin m → Space n → Space k)
    (van : ∀ a, ∀ᶠ x in 𝓝 0, x ∈ X → relation c b a x = 0) :
    ∀ᶠ x in 𝓝 0, x ∈ X → ∃ t : ℂ, (universal (c x)).eval t = 0 ∧
      ∀ i, (low (b i x)).eval t = 0 := by
  classical
  by_contra bad
  obtain ⟨u,lim,fail⟩ := exists_seq_forall_of_frequently (not_eventually.mp bad)
  let p := fun j => universal (c (u j))
  let q := fun j i => low (b i (u j))
  let R := fun j t => low (fun i => (q j i).eval t)
  let E (j : ℕ) := ⋃ t ∈ ((p j).roots.toFinset : Set ℂ), ((R j t).roots.toFinset : Set ℂ)
  have fin (j) : (E j).Finite :=
    (Finset.finite_toSet _).biUnion fun _ _ => Finset.finite_toSet _
  have ct : (⋃ j, E j).Countable := Set.countable_iUnion fun j => (fin j).countable
  have ex : ∃ a, a ∉ ⋃ j, E j := by
    by_contra! h
    apply Set.not_countable_univ (α := ℝ)
    refine Set.Countable.mono ?_ (ct.image Complex.re)
    intro x _
    exact ⟨(x : ℂ),h _,Complex.ofReal_re _⟩
  obtain ⟨a,ha⟩ := ex
  obtain ⟨j,h⟩ := (lim.eventually (van a)).exists
  have mem := (Classical.not_imp.mp (fail j)).1
  obtain ⟨monic,degree⟩ := (universal_distinguished k).2.2.1 (c (u j)) trivial
  have small : (FiniteProjection.combination (q j) a).natDegree ≤ k :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans
      (natDegree_le_of_degree_le (low_degree _).le)
  obtain ⟨t,root,zero⟩ := (Elimination.common monic degree small).mp (h mem)
  have eq : (R j t).eval a = 0 := by
    simpa [FiniteProjection.combination,R,low,eval_finsetSum,eval_monomial,mul_comm] using zero
  have ident : R j t = 0 := by
    by_contra ne
    apply ha
    exact mem_iUnion.mpr ⟨j,mem_iUnion₂.mpr ⟨t,
      Multiset.mem_toFinset.mpr ((mem_roots monic.ne_zero).mpr root),
      Multiset.mem_toFinset.mpr ((mem_roots ne).mpr eq)⟩⟩
  have all := low_injective (ident.trans low_zero.symm)
  exact (Classical.not_imp.mp (fail j)).2 ⟨t,root,fun i => congrFun all i⟩

def first (n : ℕ) : BaseRing n →+* CylinderRing n :=
  pull Prod.fst continuous_fst.continuousAt (Eventually.of_forall fun _ => differentiableAt_fst)

lemma resultant_vanishes {P : Ideal (CylinderRing n)} {Y : Set (Space n)}
    (base : VanishingIdeal 0 Y = P.comap (first n))
    (c : Space n → Space k) (dc : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) (z : c 0 = 0)
    (kp : k ≠ 0) (main : evaluate n (X^k + lowPoly c dc) ∈ P)
    (b : Fin m → Space n → Space k) (db : ∀ i, ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ (b i) x)
    (rem : ∀ j, evaluate n (lowPoly (b j) (db j)) ∈ P) (a : ℂ) :
    ∀ᶠ x in 𝓝 0, x ∈ Y → relation c b a x = 0 := by
  let F := X^k + lowPoly c dc
  let G := sumPoly (fun j => lowPoly (b j) (db j)) (scalar n a)
  have degree : G.natDegree ≤ k := by
    unfold G sumPoly
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine (natDegree_C_mul_le _ (lowPoly (b i) (db i))).trans ?_
    apply natDegree_le_of_degree_le
    refine le_of_lt ((degree_lt_iff_coeff_zero _ _).mpr fun j hj => ?_)
    rw [lowPoly,finsetSum_coeff]
    exact Finset.sum_eq_zero fun l _ => by rw [coeff_monomial,if_neg (l.isLt.trans_le hj).ne]
  have mg : evaluate n G ∈ P := by
    unfold G sumPoly
    rw [map_sum]
    exact Ideal.sum_mem _ fun i _ => by rw [map_mul]; exact P.mul_mem_left _ (rem i)
  obtain ⟨p,q,_,_,e⟩ := exists_mul_add_mul_eq_C_resultant F G
    (Preparation.distinguished c dc z).2.1.le degree (.inl kp)
  have mem : resultant F G k k ∈ VanishingIdeal 0 Y := by
    rw [base,Ideal.mem_comap,show first n _ = evaluate n (C (resultant F G k k)) from
      (eval₂_C (f := first n) (x := vertical n)).symm,← e,map_add,map_mul,map_mul]
    exact P.add_mem (P.mul_mem_right _ main) (P.mul_mem_right _ mg)
  obtain ⟨f,d,eq⟩ := represent (resultant F G k k)
  rw [eq] at mem
  have same : f =ᶠ[𝓝 0] relation c b a :=
    Germ.coe_eq.mp ((congrArg Subtype.val eq).symm.trans (specialize c dc b db a))
  exact ((mem_van.mp mem).and same).mono fun _ h hy => h.2.symm.trans (h.1 hy)

lemma contract {P : Ideal (CylinderRing n)} (A : Presentation 0 P (Fin m))
    {Y : Set (Space n)} (base : VanishingIdeal 0 Y = P.comap (first n))
    (c : Space n → Space k) (dc : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) (z : c 0 = 0)
    (kp : k ≠ 0) (main : evaluate n (X^k + lowPoly c dc) ∈ P)
    (a : BaseRing n) (mem : first n a ∈ VanishingIdeal 0 (PresentedZeros A)) :
    first n a ∈ P := by
  choose u b div using fun j => exercise_6_2_11 (A.d j) z dc
  have db := fun j => (div j).1.1
  have rem (j) : evaluate n (lowPoly (b j) (db j)) ∈ P := by
    have eq : germ 0 (A.f j) (A.d j) =
        germ 0 (u j) ((div j).1.2.mono fun _ h => h.1) * evaluate n (X ^ k + lowPoly c dc) +
          evaluate n (lowPoly (b j) (db j)) := by
      apply Subtype.ext
      change _ = ((u j) : Germ (𝓝 (0 : Space n × ℂ)) ℂ) * (evaluate n _).val +
        (evaluate n _).val
      rw [evaluate_monic,evaluate_low]
      exact (show A.f j =ᶠ[𝓝 0] fun y => u j y * (universal (c y.1)).eval y.2 +
        (low (b j y.1)).eval y.2 from (div j).1.2.mono fun _ h => h.2).germ_eq
    have gen : germ 0 (A.f j) (A.d j) ∈ P := by
      exact A.span.le (Ideal.subset_span (mem_range_self j))
    rw [eq] at gen
    exact (P.add_mem_iff_right (P.mul_mem_left _ main)).mp gen
  have common := commonGerm c b (resultant_vanishes base c dc z kp main b db rem)
  obtain ⟨f,d,rfl⟩ := represent a
  change germ 0 f d ∈ P.comap (first n)
  rw [← base,mem_van]
  have van : ∀ᶠ y in 𝓝 (0 : Space n × ℂ), y ∈ PresentedZeros A → f y.1 = 0 := mem
  have near := van.and (eventually_all.mpr fun j => (div j).1.2)
  obtain ⟨δ,pos,ball⟩ := Metric.mem_nhds_iff.mp near
  have lim : Tendsto c (𝓝 0) (𝓝 0) := z ▸ dc.self_of_nhds.continuousAt.tendsto
  filter_upwards [common,lim.eventually (p170_l18 (universal_distinguished k) pos),
    Metric.ball_mem_nhds (0 : Space n) pos] with x hx small inside
  intro hy
  obtain ⟨t,root,zero⟩ := hx hy
  have ht := small t ((mem_roots ((universal_distinguished k).2.2.1 (c x) trivial).1.ne_zero).mpr root)
  have pair := ball (show (x,t) ∈ Metric.ball (0 : Space n × ℂ) δ from
    max_lt (Metric.mem_ball.mp inside) (Metric.mem_ball.mp ht))
  apply pair.1
  intro j
  exact (pair.2 j).2.trans (by simp [root,zero])

section Transport
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {p : E} {q : H}

def Realized (P : Ideal (O p)) := ∃ Y, VanishingIdeal p Y = P

lemma bot (p : E) : Realized (⊥ : Ideal (O p)) := by
  refine ⟨univ,le_antisymm ?_ bot_le⟩
  intro a h
  obtain ⟨f,d,rfl⟩ := represent a
  exact Ideal.mem_bot.mpr (Subtype.ext (show f =ᶠ[𝓝 p] 0 from
    (mem_van.mp h).mono fun _ hx => hx trivial).germ_eq)

lemma transfer (F : H → E) (G : E → H) (h : Tendsto F (𝓝 q) (𝓝 p))
    (l : Tendsto G (𝓝 p) (𝓝 q)) (d : ∀ᶠ x in 𝓝 q, DifferentiableAt ℂ F x)
    (c : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ G x)
    (e : F ∘ G =ᶠ[𝓝 p] id) (r : G ∘ F =ᶠ[𝓝 q] id)
    {P : Ideal (O p)}
    (real : Realized (P.comap (exercise_6_4_3 F G h l d c e r).symm.toRingHom)) :
    Realized P := by
  obtain ⟨Y,eq⟩ := real
  let T := exercise_6_4_3 F G h l d c e r
  refine ⟨G ⁻¹' Y,?_⟩
  ext a
  have iff : T a ∈ VanishingIdeal q Y ↔ a ∈ P := by
    rw [eq,Ideal.mem_comap]
    exact iff_of_eq (congrArg (· ∈ P) (T.symm_apply_apply a))
  rw [← iff]
  obtain ⟨f,df,rfl⟩ := represent a
  change (∀ᶠ x in 𝓝 p, G x ∈ Y → f x = 0) ↔ (∀ᶠ y in 𝓝 q, y ∈ Y → f (F y) = 0)
  exact ⟨fun w => ((h.eventually w).and r).mono fun y z m =>
    z.1 ((show G (F y) = y from z.2).symm ▸ m),
    fun w => ((l.eventually w).and e).mono fun x z m =>
      (congrArg f (show F (G x) = x from z.2)).symm.trans (z.1 m)⟩
end Transport

lemma prepared (ih : ∀ P : Ideal (BaseRing n), P.IsPrime → Realized P)
    {P : Ideal (CylinderRing n)} (prime : P.IsPrime) {g : CylinderRing n}
    (mem : g ∈ P) (good : restriction n g ≠ 0) : Realized P := by
  obtain ⟨k,c,dc,z,e⟩ := prepare_element g good
  have main : evaluate n (X^k + lowPoly c dc) ∈ P :=
    (Ideal.span_singleton_le_iff_mem P).mp (e.symm.le.trans ((Ideal.span_singleton_le_iff_mem P).mpr mem))
  obtain ⟨mon,deg,_⟩ := Preparation.distinguished c dc z
  have kp : k ≠ 0 := by
    intro zero
    rw [mon.natDegree_eq_zero.mp (deg.trans zero),map_one] at main
    exact prime.one_notMem main
  obtain ⟨Y,base⟩ := ih _ (prime.comap (first n))
  letI := theorem_6_4_1 (0 : Space n)
  letI := cylinder_noetherian (n := n)
  obtain ⟨m,a,span⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian P)
  choose f d eq using fun i => represent (a i)
  rw [funext eq] at span
  let A : Presentation 0 P (Fin m) := ⟨f,d,span⟩
  have le := exercise_6_5_3_inclusion A
  refine ⟨PresentedZeros A,le_antisymm ?_ le⟩
  intro x hx
  obtain ⟨u,b,div⟩ := polynomial_reduction c dc z x
  exact compare (first n) prime le (contract A base c dc z kp main) (v := vertical n)
    mon main hx u b div

lemma cylinder (ih : ∀ P : Ideal (BaseRing n), P.IsPrime → Realized P)
    (P : Ideal (CylinderRing n)) (prime : P.IsPrime) : Realized P := by
  by_cases h : P = ⊥
  · rw [h]; exact bot _
  obtain ⟨a,g,mem,good⟩ := good_tilt P h prime.ne_top
  apply transfer (q := (0 : Space n × ℂ)) (tilt a) (tilt a).symm
    (by simpa using (tilt a).continuous.tendsto 0)
    (by simpa using (tilt a).symm.continuous.tendsto 0)
    (Eventually.of_forall (tilt a).differentiable)
    (Eventually.of_forall (tilt a).symm.differentiable)
    (Eventually.of_forall (tilt a).apply_symm_apply)
    (Eventually.of_forall (tilt a).symm_apply_apply)
  exact prepared ih (prime.comap (tiltedPull a).symm.toRingHom) mem good

lemma origin (n : ℕ) (P : Ideal (BaseRing n)) (prime : P.IsPrime) : Realized P := by
  induction n with
  | zero =>
    have h : P = ⊥ := by
      refine le_antisymm ?_ bot_le
      intro x hx
      obtain ⟨f,d,rfl⟩ := represent x
      have zero : f 0 = 0 := by
        by_contra ne
        exact prime.ne_top (P.eq_top_of_isUnit_mem hx ((exercise_6_1_4 _).mpr ne))
      have eq : f = 0 := funext fun y => (congrArg f (Subsingleton.elim y 0)).trans zero
      exact Ideal.mem_bot.mpr (Subtype.ext (congrArg (p167_l09 0) eq))
    rw [h]
    exact bot _
  | succ n ih =>
    let s := @AdaptedCylinder.split n
    have a : s 0 = 0 := Prod.ext (map_zero _) rfl
    have b : s.symm 0 = 0 := s.symm_apply_eq.mpr a.symm
    have ds : Differentiable ℂ s := AdaptedCylinder.split_diff
    have db : Differentiable ℂ s.symm := AdaptedCylinder.join_diff
    apply transfer (q := (0 : Space n × ℂ)) s.symm s
      (by simpa [b] using db.continuous.tendsto 0)
      (by simpa [a] using ds.continuous.tendsto 0)
      (Eventually.of_forall db) (Eventually.of_forall ds)
      (Eventually.of_forall s.symm_apply_apply) (Eventually.of_forall s.apply_symm_apply)
    exact cylinder ih _ (prime.comap _)

lemma realize {p : Space n} (P : Ideal (O p)) (prime : P.IsPrime) : Realized P := by
  apply transfer (q := (0 : Space n)) (fun x => x+p) (fun x => x-p)
    (by simpa using (show Continuous (fun x : Space n => x+p) by fun_prop).tendsto 0)
    (by simpa using (show Continuous (fun x : Space n => x-p) by fun_prop).tendsto p)
    (Eventually.of_forall fun _ => by fun_prop) (Eventually.of_forall fun _ => by fun_prop)
    (Eventually.of_forall fun _ => sub_add_cancel _ _)
    (Eventually.of_forall fun _ => add_sub_cancel_right _ _)
  exact origin n _ (prime.comap _)

end AnalyticRadical

/-- The local analytic Nullstellensatz. Lebl omits the general proof.
Reduce to primes and induct on dimension, using Weierstrass division
to project a finite system and integrality to recover the prime. -/
theorem p184_l32 {n : ℕ} {p : Space n} {J : Ideal (O p)} {ι : Type} [Fintype ι]
    (A : Presentation p J ι) : VanishingIdeal p (PresentedZeros A) = J.radical := by
  refine le_antisymm ?_ (p184_l32_easy A)
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P h => ?_
  obtain ⟨Y,rfl⟩ := AnalyticRadical.realize P h.2
  have sub := (p183_l49 A Y).mp h.1
  intro a van
  obtain ⟨f,d,rfl⟩ := represent a
  exact mem_van.mpr (((mem_van.mp van).and sub).mono fun _ b t => b.1 (b.2 t))
abbrev AnalyticNullstellensatz := @p184_l32

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06

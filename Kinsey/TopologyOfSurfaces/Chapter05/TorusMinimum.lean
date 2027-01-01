import Kinsey.TopologyOfSurfaces.Chapter05.TwistBound
import Kinsey.TopologyOfSurfaces.Chapter05.TorusMeshes
import Mathlib.Analysis.Complex.CoveringMap

/-! Square roots of nonvanishing functions on a triangulated surface give twists of the
triangulation, and two independent ones bound the counts on the torus (Exercise 5.15(2)). -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 TwistBound Function
noncomputable section

namespace Roots

private def sgn (b : Bit) : ℂ := if b = 0 then 1 else -1

private lemma bits : ∀ b : Bit, b = 0 ∨ b = 1 := by decide

private lemma sgn_zero : sgn 0 = 1 := rfl
private lemma sgn_one : sgn 1 = -1 := rfl

private lemma sgn_add (a b : Bit) : sgn (a+b) = sgn a * sgn b := by
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;>
    simp [sgn_zero,sgn_one,twice]

private lemma sgn_sq (a : Bit) : sgn a ^ 2 = 1 := by
  rcases bits a with rfl|rfl <;> simp [sgn_zero,sgn_one]

private lemma sgn_mul (a b : Bit) : sgn (a*b) = sgn b ^ a.val := by
  rcases bits a with rfl|rfl
  · rw [zero_mul]; exact (pow_zero _).symm
  · rw [one_mul,show (1 : Bit).val = 1 from rfl,pow_one]

private lemma sgn_inj : Injective sgn := by
  intro a b eq
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;>
    first | rfl | norm_num [sgn_zero,sgn_one] at eq

private lemma sgn_sum {K : Type*} (s : Finset K) (f : K → Bit) :
    sgn (∑ k ∈ s, f k) = ∏ k ∈ s, sgn (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.prod_insert ha,sgn_add,ih]

private lemma relative {x y : ℂ} (h : x^2 = y^2) : ∃ b, x = sgn b * y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact ⟨0,by simp [sgn_zero,e]⟩
  · exact ⟨1,by simp [sgn_one,e]⟩

variable {I V X : Type*} [DecidableEq V] [TopologicalSpace X] (T : Triangulation I V X)

private lemma liftFace (φ : C(X,ℂ)) (ne : ∀ x, φ x ≠ 0) (i : I) :
    ∃ f : C(Face (T.labels i),ℂ), ∀ p, f p ^ 2 = φ (T.chart i p) := by
  have convex := convex_stdSimplex ℝ ↥(T.labels i)
  letI : ContractibleSpace (Face (T.labels i)) :=
    convex.contractibleSpace ⟨_,(bary T i).property⟩
  letI : LocallyPathConnectedSpace (Face (T.labels i)) := convex.locallyPathConnectedSpace
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (φ (T.chart i (bary T i))) (n := 2) (by decide)
  have rn : r ≠ 0 := fun h => ne _ (by rw [← hr,h]; norm_num)
  have cover := isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)
  obtain ⟨f,⟨_,hf⟩,_⟩ := cover.existsUnique_continuousMap_lifts
    (⟨fun p => ⟨φ (T.chart i p),ne _⟩,
      (φ.continuous.comp (T.continuous i)).subtype_mk _⟩ :
        C(Face (T.labels i),{x : ℂ // x ≠ 0})) (bary T i) ⟨r,rn⟩ (Subtype.ext hr)
  exact ⟨⟨fun p => (f p).val,continuous_subtype_val.comp f.continuous⟩,
    fun p => congrArg Subtype.val (congrFun hf p)⟩

private def segment {s : Finset V} (p q : Face s) (t : unitInterval) : Face s :=
  ⟨(1-t.val) • p.val + t.val • q.val,
    convex_stdSimplex ℝ ↥s p.property q.property (sub_nonneg.mpr t.property.2)
      t.property.1 (sub_add_cancel _ _)⟩

private lemma segment_cont {s : Finset V} (p q : Face s) : Continuous (segment p q) :=
  (show Continuous fun t : unitInterval => (1-t.val) • p.val + t.val • q.val by fun_prop).subtype_mk _

private lemma segment_weight {s : Finset V} (p q : Face s) (t : unitInterval) (v : V) :
    weight (segment p q t) v = (1-t.val) * weight p v + t.val * weight q v := by
  by_cases hv : v ∈ s <;> simp [segment,weight,hv]

-- Two roots agreeing at one point of a common subface agree along
-- every segment in that subface.
private lemma compare {ψ : X → ℂ} (ne : ∀ x, ψ x ≠ 0) {i j : I}
    (f : Face (T.labels i) → ℂ) (g : Face (T.labels j) → ℂ)
    (hf : Continuous f) (hg : Continuous g)
    (pf : ∀ p, f p ^ 2 = ψ (T.chart i p)) (pg : ∀ q, g q ^ 2 = ψ (T.chart j q))
    {p u : Face (T.labels i)} {q v : Face (T.labels j)} (meet : T.chart i p = T.chart j q)
    (start : f p = g q) (stop : T.chart i u = T.chart j v) : f u = g v := by
  have a := (T.fibers i j p q).mp meet
  have b := (T.fibers i j u v).mp stop
  have same (t) : T.chart i (segment p u t) = T.chart j (segment q v t) := by
    rw [T.fibers]
    funext w
    rw [segment_weight,segment_weight,a,b]
  have first {s : Finset V} (x y : Face s) : segment x y 0 = x :=
    Subtype.ext (by simp [segment])
  have last {s : Finset V} (x y : Face s) : segment x y 1 = y :=
    Subtype.ext (by simp [segment])
  have eq := (isPreconnected_univ (α := unitInterval)).eq_of_sq_eq
    (f := f ∘ segment p u) (g := g ∘ segment q v)
    (hf.comp (segment_cont p u)).continuousOn (hg.comp (segment_cont q v)).continuousOn
    (fun t _ => by simp only [Pi.pow_apply,comp_apply,pf,pg,same])
    (fun {t} _ h => ne (T.chart j (segment q v t)) (by
      rw [← pg]; exact (congrArg (· ^ 2) h).trans (by norm_num)))
    (Set.mem_univ 0) (by simp only [comp_apply,first,start])
  simpa only [comp_apply,last] using eq (Set.mem_univ 1)

/-- Nonvanishing functions, no nontrivial product of which has a continuous square root. -/
def Rootless {K : Type*} [Fintype K] (φ : K → C(X,ℂ)) :=
  (∀ k x, φ k x ≠ 0) ∧
  ∀ c : K → Bit, (∃ g : C(X,ℂ), ∀ x, g x ^ 2 = ∏ k, φ k x ^ (c k).val) → c = 0

private lemma glue (ψ : X → ℂ) (f : ∀ i, Face (T.labels i) → ℂ)
    (hc : ∀ i, Continuous (f i)) (root : ∀ i p, f i p ^ 2 = ψ (T.chart i p))
    (agree : ∀ i j p q, T.chart i p = T.chart j q → f i p = f j q) :
    ∃ g : C(X,ℂ), ∀ x, g x ^ 2 = ψ x := by
  have cover (x : X) : ∃ i p, T.chart i p = x := Set.iUnion_eq_univ_iff.mp T.cover x
  choose i p hp using cover
  let s := fun x => f (i x) (p x)
  have chart (j) : s ∘ T.chart j = f j :=
    funext fun q => agree _ _ _ _ (hp (T.chart j q))
  have cont : Continuous s := by
    apply continuous_iff_isClosed.mpr
    intro U hU
    apply T.finalTopology
    intro j
    rw [← Set.preimage_comp,chart]
    exact hU.preimage (hc j)
  exact ⟨⟨s,cont⟩,fun x => (root _ _).trans (congrArg ψ (hp x))⟩

theorem twisted {K : Type*} [Fintype K] {φ : K → C(X,ℂ)} (free : Rootless φ) :
    ∃ s : K → I → V → Bit, TwistedBy T.labels s := by
  classical
  choose f hf using fun k => liftFace T (φ k) (free.1 k)
  have point (i) (v : V) : ∃ p : Face (T.labels i),
      v ∈ T.labels i → ∀ w, weight p w = if w = v then 1 else 0 := by
    by_cases h : v ∈ T.labels i
    · obtain ⟨p,hp⟩ := Face.corner (s := T.labels i) ⟨v,h⟩
      exact ⟨p,fun _ => hp⟩
    · exact ⟨bary T i,fun hv => (h hv).elim⟩
  choose corner hc using point
  let atVertex := fun i v => T.chart i (corner i v)
  have common (i j v) (hi : v ∈ T.labels i) (hj : v ∈ T.labels j) :
      atVertex i v = atVertex j v :=
    (T.fibers _ _ _ _).mpr (funext fun w => (hc i v hi w).trans (hc j v hj w).symm)
  choose reference href using fun k (x : X) =>
    IsAlgClosed.exists_pow_nat_eq (φ k x) (n := 2) (by decide)
  have refne (k x) : reference k x ≠ 0 := fun h =>
    free.1 k x (by rw [← href,h]; norm_num)
  have orient (k i v) : ∃ b, f k i (corner i v) = sgn b * reference k (atVertex i v) :=
    relative ((hf k i (corner i v)).trans (href k (atVertex i v)).symm)
  choose s hs using orient
  refine ⟨s,?_,?_⟩
  · intro k i j
    by_cases h : ∃ a, a ∈ T.labels i ∧ a ∈ T.labels j
    · obtain ⟨a,hi,hj⟩ := h
      obtain ⟨d,hd⟩ := relative ((hf k i (corner i a)).trans
        ((congrArg (φ k) (common i j a hi hj)).trans (hf k j (corner j a)).symm))
      refine ⟨d,fun v hvi hvj => ?_⟩
      have eq := compare T (free.1 k) (i := i) (j := j) (f k i) (fun q => sgn d * f k j q)
        (f k i).continuous (continuous_const.mul (f k j).continuous) (hf k i)
        (fun q => by rw [mul_pow,sgn_sq,one_mul,hf]) (common i j a hi hj) hd
        (common i j v hvi hvj)
      rw [hs,hs,common i j v hvi hvj,← mul_assoc,← sgn_add] at eq
      rw [sgn_inj (mul_right_cancel₀ (refne _ _) eq),add_comm]
    · exact ⟨0,fun v hi hj => (h ⟨v,hi,hj⟩).elim⟩
  · rintro c ⟨x,hx⟩
    choose d hd using hx
    apply free.2 c
    let ψ := fun x => ∏ k, φ k x ^ (c k).val
    have nz (x) : ψ x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (free.1 k x)
    let g := fun i p => sgn (d i) * ∏ k, f k i p ^ (c k).val
    have cont (i) : Continuous (g i) :=
      continuous_const.mul (continuous_finsetProd _ fun k _ => (f k i).continuous.pow _)
    have root (i p) : g i p ^ 2 = ψ (T.chart i p) := by
      unfold g ψ
      rw [mul_pow,sgn_sq,one_mul,← Finset.prod_pow]
      exact Finset.prod_congr rfl fun k _ => by rw [pow_right_comm,hf]
    have val (i v) (hv : v ∈ T.labels i) : g i (corner i v) =
        sgn (x v) * ∏ k, reference k (atVertex i v) ^ (c k).val := by
      have split : ∏ k, f k i (corner i v) ^ (c k).val =
          sgn (∑ k, c k * s k i v) * ∏ k, reference k (atVertex i v) ^ (c k).val := by
        rw [sgn_sum,← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ => by rw [hs,mul_pow,sgn_mul]
      unfold g
      rw [split,hd i v hv,← mul_assoc,← sgn_add,add_comm (x v),← add_assoc,twice,zero_add]
    apply glue T ψ g cont root
    intro i j p q eq
    obtain ⟨v,hi,hj⟩ := (tile_inter T i j).mp ⟨_,⟨p,rfl⟩,⟨q,eq.symm⟩⟩
    exact compare T nz (i := i) (j := j) (g i) (g j) (cont i) (cont j) (root i) (root j)
      (common i j v hi hj) (by rw [val i v hi,val j v hj,common i j v hi hj]) eq

theorem bound {K : Type*} [Fintype K] [Fintype I] [T2Space X] (hc : PreconnectedSpace X)
    (hs : TriangulatedSurface T) {φ : K → C(X,ℂ)} (free : Rootless φ) (root : I) :
    (used T.labels).card + Fintype.card I + Fintype.card K ≤ (sides T.labels).card + 2 := by
  obtain ⟨s,hs'⟩ := twisted T free
  exact count_many T hc hs hs' root

/-- The circle coordinate has no continuous square root. -/
theorem circle (g : Circle → ℂ) (hg : Continuous g) : ¬ ∀ z, g z ^ 2 = z := by
  intro h
  let r := fun t : ℝ => Complex.exp (t/2 * Complex.I)
  have cr : Continuous r := by unfold r; fun_prop
  have sq (t : ℝ) : r t ^ 2 = Circle.exp t := by
    rw [Circle.coe_exp]
    unfold r
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have r0 : r 0 = 1 := by simp [r]
  have r1 : r (2*Real.pi) = -1 := by
    unfold r
    rw [← Complex.exp_pi_mul_I]
    congr 1; push_cast; ring
  have loop : Circle.exp (2*Real.pi) = Circle.exp 0 := by simp
  rcases (isPreconnected_univ (α := ℝ)).eq_or_eq_neg_of_sq_eq
    (f := g ∘ Circle.exp) (g := r) (hg.comp Circle.exp.continuous).continuousOn cr.continuousOn
    (fun t _ => by simp only [Pi.pow_apply,comp_apply,h,sq])
    (fun {t} _ => Complex.exp_ne_zero _) with e|e
  · have a := e (Set.mem_univ 0)
    have b := e (Set.mem_univ (2*Real.pi))
    simp only [comp_apply,loop,r0,r1] at a b
    rw [a] at b; norm_num at b
  · have a := e (Set.mem_univ 0)
    have b := e (Set.mem_univ (2*Real.pi))
    simp only [comp_apply,Pi.neg_apply,loop,r0,r1] at a b
    rw [a] at b; norm_num at b

private def coord (k : Fin 2) : C(Torus,ℂ) :=
  ⟨fun z => if k = 0 then (z.1 : ℂ) else z.2,by
    by_cases h : k = 0
    · simp only [if_pos h]
      exact (continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).comp continuous_fst
    · simp only [if_neg h]
      exact (continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)).comp continuous_snd⟩

theorem torus : Rootless coord := by
  refine ⟨fun k z => ?_,?_⟩
  · change (if k = 0 then (z.1 : ℂ) else z.2) ≠ 0
    split <;> exact Circle.coe_ne_zero _
  rintro c ⟨g,hg⟩
  simp only [Fin.prod_univ_two] at hg
  have h0 : c 0 = 0 := by
    rcases bits (c 0) with h|h
    · exact h
    refine (circle (fun z => g (z,1)) (by fun_prop) fun z => ?_).elim
    rw [hg,h]
    simp [coord,show (1 : Bit).val = 1 from rfl]
  have h1 : c 1 = 0 := by
    rcases bits (c 1) with h|h
    · exact h
    refine (circle (fun z => g (1,z)) (by fun_prop) fun z => ?_).elim
    rw [hg,h]
    simp [coord,show (1 : Bit).val = 1 from rfl]
  funext k
  fin_cases k
  · exact h0
  · exact h1

end Roots

/-- Exercise 5.15(2) for the torus: at least seven vertices, 21 edges and 14 triangles. -/
theorem exercise_5_15_2_torus :
    (∀ {I V : Type*} [Fintype I] [DecidableEq V] (T : Triangulation I V Torus),
      TriangulatedSurface T →
        7 ≤ (used T.labels).card ∧ 21 ≤ (sides T.labels).card ∧ 14 ≤ Fintype.card I) ∧
    (∃ T : Triangulation (Fin 14) (Fin 7) Torus, TriangulatedSurface T ∧
      census T.labels = ⟨7,21,14⟩) := by
  obtain ⟨S,_,hS,counts⟩ := exercise_5_15_3_torus
  refine ⟨?_,S,hS,counts⟩
  intro I V fi dv T h
  obtain ⟨i,_⟩ := Set.iUnion_eq_univ_iff.mp T.cover (1,1)
  letI : Nonempty I := ⟨i⟩
  have bound := Roots.bound T inferInstance h Roots.torus i
  rw [Fintype.card_fin] at bound
  have inc := count_incidence T.labels h
  have lower := four_vertices T.labels h
  have upper := simple_bound T.labels
  have sizes : (used T.labels).card = 4 ∨ (used T.labels).card = 5 ∨
      (used T.labels).card = 6 ∨ 7 ≤ (used T.labels).card := by omega
  rcases sizes with he|he|he|he
  · rw [he] at upper; norm_num [Nat.choose_two_right] at upper; omega
  · rw [he] at upper; norm_num [Nat.choose_two_right] at upper; omega
  · rw [he] at upper; norm_num [Nat.choose_two_right] at upper; omega
  · omega
abbrev SharpTorusTriangulationCounts := exercise_5_15_2_torus

end
end Kinsey.TopologyOfSurfaces.Chapter05

import Lebl.BasicAnalysis2.Chapter11.Ascoli
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Ideals
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Set Filter ContinuousMap
open scoped Topology ComplexConjugate
variable {X K : Type*} [MetricSpace X] [RCLike K]

section
variable {Ω : Type*} {S : Set (Ω → K)}

structure definition_11_7_5 (S : Set (Ω → K)) : Prop where
  add : ∀ {f g}, f ∈ S → g ∈ S → f+g ∈ S
  product : ∀ {f g}, f ∈ S → g ∈ S → f*g ∈ S
  scale : ∀ (c : K) {f}, f ∈ S → c • f ∈ S
abbrev AlgebraLaws := @definition_11_7_5 -- 184:3-17 Families on a bare set closed under addition, multiplication and scalar multiplication, with no unit required.
def definition_11_7_7 (S : Set (Ω → K)) := ∀ x y : Ω, x ≠ y → ∃ f ∈ S, f x ≠ f y
abbrev SeparatesPairs := @definition_11_7_7 -- 184:21-23 A family distinguishes every pair of different points.
def p184_l24 (S : Set (Ω → K)) := ∀ x : Ω, ∃ f ∈ S, f x ≠ 0
abbrev VanishesNowhere := @p184_l24 -- 184:24-24 No point annihilates the entire family.

theorem proposition_11_7_11 (A : AlgebraLaws S) (s : SeparatesPairs S) (v : VanishesNowhere S)
    (x y : Ω) (n : x ≠ y) (c d : K) : ∃ f ∈ S, f x = c ∧ f y = d := by
  have one (a b : Ω) (h : a ≠ b) : ∃ f ∈ S, f a = 1 ∧ f b = 0 := by
    obtain ⟨g,hg,k⟩ := s a b h
    obtain ⟨u,hu,t⟩ := v a
    refine ⟨((g a-g b)*u a)⁻¹ • (g*u+(-g b) • u),A.scale _
      (A.add (A.product hg hu) (A.scale _ hu)),?_,?_⟩
    · simp [← sub_eq_add_neg,← sub_mul,sub_ne_zero.mpr k,t]; field_simp [sub_ne_zero.mpr k,t]
    · simp
  obtain ⟨g,hg,gx,gy⟩ := one x y n
  obtain ⟨u,hu,uy,ux⟩ := one y x n.symm
  exact ⟨c • g + d • u,A.add (A.scale _ hg) (A.scale _ hu),by simp [gx,ux],by simp [gy,uy]⟩
abbrev TwoPointValues := @proposition_11_7_11 -- 185:7-30 Normalize two cardinal functions without adjoining constants.

theorem p185_l05 (A : AlgebraLaws S) (s : SeparatesPairs S) (v : VanishesNowhere S)
    (ne : S.Nonempty) (T : Finset Ω) (w : Ω → K) : ∃ f ∈ S, ∀ x ∈ T, f x = w x := by
  classical
  have card (x : Ω) (T : Finset Ω) (h : x ∉ T) :
      ∃ g ∈ S, g x = 1 ∧ ∀ y ∈ T, g y = 0 := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨u,hu,e⟩ := v x
      exact ⟨(u x)⁻¹ • u,A.scale _ hu,by simp [e],by simp⟩
    | @insert y T _ ih =>
      simp only [Finset.mem_insert,not_or] at h
      obtain ⟨u,hu,a,b⟩ := ih h.2
      obtain ⟨g,hg,c,d⟩ := proposition_11_7_11 A s v x y h.1 1 0
      refine ⟨g*u,A.product hg hu,by simp [a,c],?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|k
      · simp [d]
      simp [b _ k]
  induction T using Finset.induction_on with
  | empty => exact ⟨ne.choose,ne.choose_spec,by simp⟩
  | @insert x T hx ih =>
    obtain ⟨f,hf,e⟩ := ih
    obtain ⟨g,hg,a,b⟩ := card x T hx
    refine ⟨f+(w x-f x) • g,A.add hf (A.scale _ hg),?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|k
    · simp [a]
    simp [b _ k,e _ k]
abbrev FiniteAlgebraInterpolation := @p185_l05 -- 185:3-6 Multiplying pairwise separators constructs a cardinal function at any node without a unit.
end

structure FamilyAlgebra (X K : Type*) [MetricSpace X] [RCLike K] extends Submodule K C(X,K) where
  product : ∀ {f g}, f ∈ carrier → g ∈ carrier → f*g ∈ carrier
variable (A : FamilyAlgebra X K)
def family := (A.toSubmodule : Set C(X,K))
def Distinguishes := ∀ x y : X, x ≠ y → ∃ f ∈ family A, f x ≠ f y
def NoCommonZero := ∀ x : X, ∃ f ∈ family A, f x ≠ 0

theorem p184_l04 (S : Set C(X,K)) :
    (∃ B : FamilyAlgebra X K, family B = S) ↔ S.Nonempty ∧
      (∀ f ∈ S, ∀ g ∈ S, f+g ∈ S ∧ f*g ∈ S) ∧ (∀ c : K, ∀ f ∈ S, c • f ∈ S) := by
  constructor
  · rintro ⟨B,rfl⟩
    exact ⟨⟨0,B.toSubmodule.zero_mem⟩,
      fun _ hf _ hg => ⟨B.toSubmodule.add_mem hf hg,B.product hf hg⟩,
      fun c _ hf => B.toSubmodule.smul_mem c hf⟩
  rintro ⟨⟨f,hf⟩,a,b⟩
  let V : Submodule K C(X,K) :=
    { carrier := S
      zero_mem' := by have z := b 0 f hf; rw [show (0:K) • f = 0 by ext x; simp] at z; exact z
      add_mem' := fun hx hy => (a _ hx _ hy).1
      smul_mem' := fun c _ hx => b c _ hx }
  exact ⟨⟨V,fun hx hy => (a _ hx _ hy).2⟩,rfl⟩
abbrev ContinuousAlgebraPackaging := @p184_l04 -- 184:3-19 A nonempty family satisfying the closure laws gives precisely a multiplicatively closed submodule.

variable [CompactSpace X]
theorem p184_l11 (S : Set C(X,K)) (f : C(X,K)) :
    f ∈ closure S ↔ ∃ u : ℕ → C(X,K), (∀ n, u n ∈ S) ∧ TendstoUniformly (fun n => u n) f atTop := by
  simp_rw [mem_closure_iff_seq_limit,ContinuousMap.tendsto_iff_tendstoUniformly]
abbrev ClosureByUniformLimits := @p184_l11 -- 184:10-13 In the compact case closure means sequential uniform approximation.

theorem closureFamily : ∃ B : FamilyAlgebra X K, family B = closure (family A) := by
  refine ⟨⟨A.toSubmodule.topologicalClosure,?_⟩,rfl⟩
  intro f g hf hg
  obtain ⟨u,hu,t⟩ := mem_closure_iff_seq_limit.mp (show f ∈ closure (family A) from hf)
  obtain ⟨v,hv,l⟩ := mem_closure_iff_seq_limit.mp (show g ∈ closure (family A) from hg)
  exact mem_closure_of_tendsto (t.mul l) (Eventually.of_forall fun n => A.product (hu n) (hv n))

theorem proposition_11_7_6 (S : Set C(X,K))
    (p : ∀ f ∈ S, ∀ g ∈ S, f+g ∈ S ∧ f*g ∈ S)
    (q : ∀ c : K, ∀ f ∈ S, c • f ∈ S) :
    (∀ f ∈ closure S, ∀ g ∈ closure S, f+g ∈ closure S ∧ f*g ∈ closure S) ∧
    (∀ c : K, ∀ f ∈ closure S, c • f ∈ closure S) := by
  rcases S.eq_empty_or_nonempty with rfl|n
  · simp
  obtain ⟨B,rfl⟩ := (p184_l04 S).mpr ⟨n,p,q⟩
  exact ((p184_l04 _).mp (closureFamily B)).2
abbrev ClosedFamilyAlgebra := @proposition_11_7_6 -- 184:18-20 Products pass to the limit in the sup norm, and the closed span retains all linear operations.
abbrev exercise_11_7_1 := @proposition_11_7_6
abbrev AlgebraLimitProof := @exercise_11_7_1 -- 189:22-25 Take simultaneous limits of two approximating sequences.
theorem p189_l23 {f : C(X,K)} {u : ℕ → C(X,K)} (t : Tendsto u atTop (𝓝 f)) :
    ∃ M, (∀ n x, ‖u n x‖ ≤ M) ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M,k⟩ := isBounded_iff_forall_norm_le.mp t.isCompact_insert_range.isBounded
  exact ⟨M,fun n x => ((u n).norm_coe_le_norm x).trans (k _ (mem_insert_of_mem _ (mem_range_self _))),
    fun x => (f.norm_coe_le_norm x).trans (k _ (mem_insert _ _))⟩
abbrev JointSequenceBound := @p189_l23 -- 189:22-25 A uniformly convergent sequence and its limit have a joint bound.

def multipliers : Subalgebra K C(X,K) where
  carrier := {u | ∀ f ∈ family A, u*f ∈ family A}
  zero_mem' := fun f _ => by rw [zero_mul]; exact A.toSubmodule.zero_mem
  one_mem' := fun f hf => by rwa [one_mul]
  add_mem' := fun {u v} hu hv f hf => by rw [add_mul]; exact A.toSubmodule.add_mem (hu f hf) (hv f hf)
  mul_mem' := fun {u v} hu hv f hf => by rw [mul_assoc]; exact hu _ (hv _ hf)
  algebraMap_mem' := fun c f hf => by rw [← Algebra.smul_def]; exact A.toSubmodule.smul_mem c hf

private theorem sepMult (s : Distinguishes A) : (multipliers A).SeparatesPoints := by
  intro x y n
  obtain ⟨g,hg,e⟩ := s x y n
  exact ⟨_,⟨g,fun _ h => A.product hg h,rfl⟩,e⟩

private theorem idealArgument (h : (multipliers A).topologicalClosure = ⊤)
    (g : C(X,K)) (z : ∀ x, (∀ f ∈ family A, f x = 0) → g x = 0) :
    g ∈ closure (family A) := by
  have stable (u f : C(X,K)) (hf : f ∈ closure (family A)) : u*f ∈ closure (family A) := by
    have hu : u ∈ (multipliers A).topologicalClosure := by rw [h]; trivial
    obtain ⟨v,hv,t⟩ := mem_closure_iff_seq_limit.mp
      (show u ∈ closure (multipliers A : Set C(X,K)) from hu)
    obtain ⟨w,hw,l⟩ := mem_closure_iff_seq_limit.mp hf
    exact mem_closure_of_tendsto (t.mul l) (Eventually.of_forall fun n => hv n _ (hw n))
  let J : Ideal C(X,K) :=
    { carrier := closure (family A)
      zero_mem' := subset_closure A.toSubmodule.zero_mem
      add_mem' := fun hf hg => A.toSubmodule.topologicalClosure.add_mem hf hg
      smul_mem' := stable }
  change g ∈ J
  rw [← idealOfSet_ofIdeal_isClosed (I := J) isClosed_closure,mem_idealOfSet]
  intro x hx
  exact z x fun f hf => (notMem_setOfIdeal.mp hx) (subset_closure hf)

theorem exercise_11_7_10_counterexample :
    let S : Set (Unit → ℝ) := ∅
    AlgebraLaws S ∧ SeparatesPairs S ∧ (∀ f ∈ S, f () = 0) ∧
      (∀ y, y ≠ () → ∃ f ∈ S, f y ≠ 0) ∧ (0 : Unit → ℝ) ∉ closure S := by
  refine ⟨⟨by simp,by simp,by simp⟩,fun x y h => (h (Subsingleton.elim x y)).elim,
    by simp,fun y h => (h (Subsingleton.elim y ())).elim,by simp⟩
abbrev EmptySingletonFamily := exercise_11_7_10_counterexample -- 190:50-53 On a singleton the empty algebra has precisely one common zero and cannot approximate even zero.

theorem exercise_11_7_10_corrected (B : FamilyAlgebra X ℝ) (s : Distinguishes B) (x : X)
    (_ : ∀ f ∈ family B, f x = 0) (v : ∀ y, y ≠ x → ∃ f ∈ family B, f y ≠ 0)
    (g : C(X,ℝ)) (h : g x = 0) : g ∈ closure (family B) := by
  apply idealArgument B (subalgebra_topologicalClosure_eq_top_of_separatesPoints _ (sepMult B s))
  intro y hy
  by_cases k : y = x
  · rwa [k]
  obtain ⟨f,hf,r⟩ := v y k
  exact (r (hy f hf)).elim
abbrev SingleCommonZero := @exercise_11_7_10_corrected -- 190:50-53 For a nonempty family every function vanishing at the unique common zero lies in the closure.

theorem theorem_11_7_12_counterexample :
    let S : Set (Empty → ℝ) := ∅
    AlgebraLaws S ∧ SeparatesPairs S ∧ VanishesNowhere S ∧ closure S ≠ univ := by
  refine ⟨⟨by simp,by simp,by simp⟩,(fun x => nomatch x),(fun x => nomatch x),?_⟩
  rw [closure_empty]; exact empty_ne_univ
abbrev VacuousSeparation := theorem_11_7_12_counterexample -- 185:31-33 The empty family on the empty compact space passes both pointwise tests without approximating zero.

theorem theorem_11_7_12_corrected (B : FamilyAlgebra X ℝ) (s : Distinguishes B) (v : NoCommonZero B) :
    closure (family B) = univ := by
  refine eq_univ_iff_forall.mpr fun g => idealArgument B
    (subalgebra_topologicalClosure_eq_top_of_separatesPoints _ (sepMult B s)) g ?_
  intro x hx
  obtain ⟨f,hf,k⟩ := v x
  exact (k (hx _ hf)).elim
abbrev RealStone := @theorem_11_7_12_corrected -- 185:31-187:42 For a nonempty family apply unital approximation to the multipliers, then classify the resulting closed ideal.

section
variable (B : FamilyAlgebra X ℝ) (s : Distinguishes B) (v : NoCommonZero B)
include s v
theorem p185_l35 (f : C(X,ℝ)) (_ : f ∈ closure (family B)) : |f| ∈ closure (family B) := by
  rw [theorem_11_7_12_corrected B s v]; trivial
abbrev AbsoluteClosure := @p185_l35 -- 185:35-97 Absolute values stay in the uniform closure.
theorem p186_l03 (f g : C(X,ℝ)) (_ : f ∈ closure (family B)) (_ : g ∈ closure (family B)) :
    f ⊓ g ∈ closure (family B) ∧ f ⊔ g ∈ closure (family B) := by
  simp [theorem_11_7_12_corrected B s v]
abbrev LatticeClosure := @p186_l03 -- 186:3-32 Combine approximants by minima and maxima.
theorem p186_l33 (f : C(X,ℝ)) (x : X) (ε : ℝ) (e : 0 < ε) :
    ∃ g ∈ closure (family B), g x = f x ∧ ∀ y, f y-ε < g y :=
  ⟨f,by rw [theorem_11_7_12_corrected B s v]; trivial,rfl,fun _ => sub_lt_self _ e⟩
abbrev LowerBarrier := @p186_l33 -- 186:33-187:11 Match one value exactly with a global lower barrier in the closure.
theorem p187_l12 (f : C(X,ℝ)) (ε : ℝ) (e : 0 < ε) : ∃ g ∈ family B, ‖f-g‖ < ε := by
  have k : f ∈ closure (family B) := by rw [theorem_11_7_12_corrected B s v]; trivial
  simpa [dist_eq_norm] using Metric.mem_closure_iff.mp k ε e
abbrev UniformRealApproximation := @p187_l12 -- 187:12-42 The uniform tolerance can be met in the original family.
end

def definition_11_7_15 {Ω : Type*} (S : Set (Ω → ℂ)) := ∀ f ∈ S, star f ∈ S
abbrev SelfConjugate := @definition_11_7_15 -- 188:27-28 Closure under pointwise conjugation.
def StarClosed (B : FamilyAlgebra X ℂ) := ∀ f ∈ family B, star f ∈ family B

theorem theorem_11_7_16_counterexample :
    let S : Set (Empty → ℂ) := ∅
    AlgebraLaws S ∧ SeparatesPairs S ∧ VanishesNowhere S ∧ SelfConjugate S ∧ closure S ≠ univ := by
  refine ⟨⟨by simp,by simp,by simp⟩,(fun x => nomatch x),(fun x => nomatch x),
    by simp [SelfConjugate,definition_11_7_15],by rw [closure_empty]; exact empty_ne_univ⟩
abbrev VacuousStarFamily := theorem_11_7_16_counterexample -- 188:29-31 Even conjugation preserves the empty family on the empty compact space.

set_option maxHeartbeats 1000000 in
theorem theorem_11_7_16_corrected (B : FamilyAlgebra X ℂ) (s : Distinguishes B) (v : NoCommonZero B)
    (j : StarClosed B) : closure (family B) = univ := by
  let S : StarSubalgebra ℂ C(X,ℂ) :=
    { toSubalgebra := multipliers B
      star_mem' := by
        intro f hf g hg
        simpa [mul_comm] using j _ (hf _ (j _ hg)) }
  have h := starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S (sepMult B s)
  have q : (multipliers B).topologicalClosure = ⊤ := congrArg StarSubalgebra.toSubalgebra h
  refine eq_univ_iff_forall.mpr fun g => idealArgument B q g ?_
  intro x hx
  obtain ⟨f,hf,k⟩ := v x
  exact (k (hx _ hf)).elim
abbrev ComplexStone := @theorem_11_7_16_corrected -- 188:29-84 A nonempty self-adjoint family has a conjugation-stable multiplier algebra.

theorem p188_l32 (B : FamilyAlgebra X ℂ) (j : StarClosed B) (f : C(X,ℂ)) (h : f ∈ family B) :
    ∃ u ∈ family B, ∃ v ∈ family B, (∀ x, u x = (f x).re) ∧ (∀ x, v x = (f x).im) ∧ f = u+Complex.I • v := by
  let u := (2:ℂ)⁻¹ • (f+star f)
  let v := (2*Complex.I)⁻¹ • (f-star f)
  have re (x) : u x = (f x).re := by rw [Complex.re_eq_add_conj]; simp [u,div_eq_inv_mul,mul_add]
  have im (x) : v x = (f x).im := by rw [Complex.im_eq_sub_conj]; simp [v,div_eq_inv_mul]
  refine ⟨u,B.toSubmodule.smul_mem _ (B.toSubmodule.add_mem h (j _ h)),
    v,B.toSubmodule.smul_mem _ (B.toSubmodule.sub_mem h (j _ h)),re,im,?_⟩
  ext x; simp [re,im,mul_comm Complex.I,Complex.re_add_im]
abbrev RealComponentsInAlgebra := @p188_l32 -- 188:32-59 The two real components belong to a self-adjoint family.

def distanceFrom (x : X) : C(X,ℝ) := ⟨dist x,by fun_prop⟩
theorem exercise_11_7_11 [Nontrivial X] (B : FamilyAlgebra X ℝ)
    (h : ∀ x, distanceFrom x ∈ closure (family B)) : closure (family B) = univ := by
  obtain ⟨D,e⟩ := closureFamily B
  rw [← e,← (show IsClosed (family D) by rw [e]; exact isClosed_closure).closure_eq]
  apply theorem_11_7_12_corrected
  · exact fun x y k => ⟨distanceFrom x,by rw [e]; exact h x,by simp [distanceFrom,k]⟩
  intro x
  obtain ⟨y,k⟩ := exists_ne x
  exact ⟨distanceFrom y,by rw [e]; exact h y,by simp [distanceFrom,k]⟩
abbrev DistanceGenerators := @exercise_11_7_11 -- 190:54-57 Distances distinguish points and the second point prevents a common zero.

end Lebl.BasicAnalysis2.Chapter11

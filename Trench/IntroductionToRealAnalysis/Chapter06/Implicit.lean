import Trench.IntroductionToRealAnalysis.Chapter06.Invertibility
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Filter Matrix
open scoped Topology
open Chapter05 (E)
open Lebl.BasicAnalysis2.Chapter08 (axis)

abbrev p427_l94 (n m : ℕ) := E n × E m

variable {n m : ℕ} {F : E n × E m → E m} {x : E n} {u : E m}
  {S : Set (E n × E m)} {g : E n → E m}

theorem p427_l99 (A : Mat m n) (B : Mat m m) (h : IsUnit B) (x : E n) (u : E m) :
    act A x + act B u = 0 ↔ u = -(act B⁻¹ (act A x)) := by
  rw [add_comm,add_eq_zero_iff_eq_neg]
  exact ⟨fun e => by rw [← undo h u,e,map_neg],fun e => by
    rw [e,map_neg,((theorem_6_3_1 B).2 h).2.2]⟩

def p429_l42 (F : E n × E m → E m) (z : E n × E m) := D (fun y => F (y,z.2)) z.1
abbrev DX {n m : ℕ} := @p429_l42 n m

def p429_l43 (F : E n × E m → E m) (z : E n × E m) := D (fun v => F (z.1,v)) z.2
abbrev DU {n m : ℕ} := @p429_l43 n m

theorem p429_l107 (A : Mat m n) (B : Mat m m) (z : E n × E m) :
    let H := fun p : E n × E m => act A p.1 + act B p.2
    DX H z = A ∧ DU H z = B :=
  ⟨valueOfDerivative ((act A).hasFDerivAt.add_const (act B z.2)),
    valueOfDerivative ((act B).hasFDerivAt.const_add (act A z.1))⟩

theorem p430_l19 (A : Mat m n) (B : Mat m m) :
    (Matrix.fromBlocks (1 : Mat n n) (0 : Mat n m) A B).det = B.det := by
  rw [det_fromBlocks_zero₁₂,det_one,one_mul]

theorem p431_l37 {V : Set (E n × E m)} {H : E n × E m → E n × E m}
    (h : RightInvOn H (fun p => (p.1,F p)) V) (p : E n × E m) (hp : p ∈ V) :
    H p = (p.1,(H p).2) ∧ F (p.1,(H p).2) = p.2 := by
  have e : ((H p).1,F (H p)) = p := h hp
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  dsimp only at a b
  rw [← a,Prod.mk.eta]; exact ⟨rfl,b⟩

theorem exercise_6_4_2 (h : S ∈ 𝓝 (x,u)) : ∃ N ∈ 𝓝 x, ∀ y ∈ N, (y,u) ∈ S :=
  ⟨_,(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds h,fun _ hy => hy⟩

lemma splitBlocks (d : DifferentiableAt ℝ F (x,u)) (v : E n) (w : E m) :
    fderiv ℝ F (x,u) (v,w) = act (DX F (x,u)) v + act (DU F (x,u)) w := by
  have l := d.hasFDerivAt.comp (f := fun y => (y,u)) x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x u)
  have r := d.hasFDerivAt.comp (f := fun y => (x,y)) u (hasFDerivAt_prodMk_right (𝕜 := ℝ) x u)
  change _ = act (D (fun y => F (y,u)) x) v + act (D (fun y => F (x,y)) u) w
  erw [p392_l03 l.differentiableAt,p392_l03 r.differentiableAt,l.fderiv,r.fderiv]
  change _ = fderiv ℝ F (x,u) (v,0) + fderiv ℝ F (x,u) (0,w)
  rw [← map_add]; simp

theorem p430_l38 (o : IsOpen S) (c : ContDiffOn ℝ 1 F S) (z : F (x,u) = 0) :
    ContDiffOn ℝ 1 (fun p => (p.1,F p)) S ∧ (x,F (x,u)) = (x,0) :=
  ⟨contDiffOn_fst.prodMk c,by rw [z]⟩

theorem p430_l41 (d : DifferentiableAt ℝ F (x,u)) (v : E n) (w : E m) :
    fderiv ℝ (fun p => (p.1,F p)) (x,u) (v,w) =
      (v,act (DX F (x,u)) v + act (DU F (x,u)) w) := by
  erw [← splitBlocks d,((ContinuousLinearMap.fst ℝ (E n) (E m)).hasFDerivAt.prodMk
    d.hasFDerivAt).fderiv]
  rfl

theorem p432_l26 (d : DifferentiableAt ℝ F (x,g x)) (h : DifferentiableAt ℝ g x)
    (e : ∀ᶠ y in 𝓝 x, F (y,g y) = 0) :
    DX F (x,g x) + DU F (x,g x)*D g x = 0 := by
  have q := d.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk h.hasFDerivAt)
  have t : (fun y => F (y,g y)) =ᶠ[𝓝 x] fun _ => 0 := e
  have z := q.unique ((hasFDerivAt_const (𝕜 := ℝ) (0:E m) x).congr_of_eventuallyEq t)
  ext i j
  have a := congrArg (fun L : E n →L[ℝ] E m => L (axis j) i) z
  change fderiv ℝ F (x,g x) (axis j,fderiv ℝ g x (axis j)) i = 0 at a
  rw [splitBlocks d,← p392_l03 h,← ContinuousLinearMap.comp_apply,← theorem_6_1_7_c] at a
  simpa [act_axis] using a

lemma solveBlock {A C : Mat m n} {B : Mat m m} (b : IsUnit B)
    (h : A+B*C = 0) : C = -(B⁻¹*A) := by
  have e : B*C = -A := add_eq_zero_iff_eq_neg.mp ((add_comm _ _).trans h)
  have k := congrArg (fun M : Mat m n => B⁻¹ * M) e
  rwa [← Matrix.mul_assoc,B.nonsing_inv_mul (B.isUnit_iff_isUnit_det.mp b),Matrix.one_mul,Matrix.mul_neg] at k

theorem theorem_6_4_1 (o : IsOpen S) (h : (x,u) ∈ S) (c : ContDiffOn ℝ 1 F S)
    (z : F (x,u) = 0) (b : IsUnit (DU F (x,u))) :
    ∃ (N : Set (E n)) (T : Set (E m)) (g : E n → E m),
      IsOpen N ∧ IsOpen T ∧ x ∈ N ∧ u ∈ T ∧ N ×ˢ T ⊆ S ∧
      (∀ p ∈ N ×ˢ T, IsUnit (DU F p)) ∧ MapsTo g N T ∧ g x = u ∧ ContDiffOn ℝ 1 g N ∧
      (∀ y ∈ N, ∀ v ∈ T, F (y,v) = 0 ↔ g y = v) ∧
      ∀ y ∈ N, D g y = -((DU F (y,g y))⁻¹ * DX F (y,g y)) := by
  let L := fun p => fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ (E n) (E m)
  have eq (p : E n × E m) (hp : p ∈ S) : (L p).det ≠ 0 ↔ IsUnit (DU F p) := by
    rw [← Lebl.BasicAnalysis2.Chapter08.p051_l11,unit_det]
    exact Lebl.BasicAnalysis2.Chapter08.p057_l08
      ((c.contDiffAt (o.mem_nhds hp)).differentiableAt one_ne_zero)
  have ct : ContinuousAt L (x,u) :=
    ((c.contDiffAt (o.mem_nhds h)).continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  have ct' : ContinuousAt (fun p => (L p).det) (x,u) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp ct
  obtain ⟨M,k,w,t⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds h)
    (ct'.eventually_ne ((eq _ h).mpr b)))
  have ms : M ⊆ S := fun _ ha => (k ha).1
  have nz (p) (hp : p ∈ M) := (eq _ (ms hp)).mp (k hp).2
  obtain ⟨N,T,G,op,ot,xn,ut,s,m,g0,cg,q,_⟩ :=
    Lebl.BasicAnalysis2.Chapter08.theorem_8_5_6 w t (c.mono ms) z
      ((Lebl.BasicAnalysis2.Chapter08.p051_l11 (L (x,u))).mpr ((eq _ h).mpr b))
  refine ⟨N,T,G,op,ot,xn,ut,s.trans ms,fun p hp => nz _ (s hp),m,g0,cg,q,fun y hy => ?_⟩
  have p := s (show (y,G y) ∈ N ×ˢ T from ⟨hy,m hy⟩)
  apply solveBlock (nz _ p)
  exact p432_l26 ((c.contDiffAt (o.mem_nhds (ms p))).differentiableAt one_ne_zero)
    ((cg.contDiffAt (op.mem_nhds hy)).differentiableAt one_ne_zero)
    ((op.eventually_mem hy).mono fun y hy => (q y hy _ (m hy)).mpr rfl)

theorem p432_l03 {N : Set (E n)} {T : Set (E m)} {k : E n → E m}
    (q : ∀ y ∈ N, ∀ v ∈ T, F (y,v) = 0 ↔ g y = v)
    (m : MapsTo k N T) (e : ∀ y ∈ N, F (y,k y) = 0) : EqOn g k N :=
  fun y hy => (q y hy _ (m hy)).mp (e y hy)

theorem corollary_6_4_2 {F : E n × E 1 → E 1} {u : E 1} {S : Set (E n × E 1)}
    (o : IsOpen S) (h : (x,u) ∈ S) (c : ContDiffOn ℝ 1 F S)
    (z : F (x,u) = 0) (b : DU F (x,u) 0 0 ≠ 0) :
    ∃ (N : Set (E n)) (T : Set (E 1)) (g : E n → E 1),
      IsOpen N ∧ IsOpen T ∧ x ∈ N ∧ u ∈ T ∧ N ×ˢ T ⊆ S ∧
      MapsTo g N T ∧ g x = u ∧ ContDiffOn ℝ 1 g N ∧
      (∀ y ∈ N, ∀ v ∈ T, F (y,v) = 0 ↔ g y = v) ∧
      ∀ y ∈ N, DU F (y,g y) 0 0 ≠ 0 ∧
        ∀ j, D g y 0 j = -DX F (y,g y) 0 j / DU F (y,g y) 0 0 := by
  obtain ⟨N,T,G,p,q,a,v,s,k,m,e,t,w,_⟩ := theorem_6_4_1 o h c z
    ((unit_det _).mpr (by simpa [det_fin_one] using b))
  refine ⟨N,T,G,p,q,a,v,s,m,e,t,w,fun y hy => ?_⟩
  have z : DU F (y,G y) 0 0 ≠ 0 := by
    simpa [det_fin_one] using (unit_det _).mp (k (y,G y) ⟨hy,m hy⟩)
  refine ⟨z,fun j => (eq_div_iff z).mpr ?_⟩
  have d := p432_l26 ((c.contDiffAt (o.mem_nhds (s (show (y,G y) ∈ N ×ˢ T from
    ⟨hy,m hy⟩)))).differentiableAt one_ne_zero)
    ((t.contDiffAt (p.mem_nhds hy)).differentiableAt one_ne_zero)
    ((p.eventually_mem hy).mono fun y hy => (w y hy _ (m hy)).mpr rfl)
  have r := congrArg (fun A : Mat 1 n => A 0 j) d
  simp [mul_apply] at r; linarith

theorem p437_l67 {A C : Mat m n} {B : Mat m m} (b : B.det ≠ 0) (e : A+B*C = 0)
    (i : Fin m) (j : Fin n) : C i j = -(B.updateCol i (fun k => A k j)).det/B.det := by
  have q : B *ᵥ (fun k => -C k j) = fun k => A k j := by
    funext k
    have h := congrArg (fun M : Mat m n => M k j) e
    simp [Matrix.mul_apply] at h
    simp [Matrix.mulVec,dotProduct,mul_neg]; linarith
  have h := (theorem_6_1_14 B b _ _).mp q i
  rw [neg_div]; linarith

abbrev OrderedPairOfCoordinateBlocks := @p427_l94 -- 427:94-98
abbrev SolveLinearBlockSystem := @p427_l99 -- 427:99-428:76
abbrev ParameterBlock := @p429_l42 -- 429:42-106
abbrev UnknownBlock := @p429_l43 -- 429:42-106
abbrev LinearBlocksAreTheOriginalArrays := @p429_l107 -- 429:107-109
abbrev AugmentedDerivativeDeterminant := @p430_l19 -- 430:19-431:36
abbrev InverseWithFirstBlockFixed := @p431_l37 -- 431:37-63
abbrev FixedUnknownSlice := @exercise_6_4_2 -- 441:38-40
abbrev AugmentedMapAtTheBasePoint := @p430_l38 -- 430:19-40
abbrev AugmentedMapInTwoBlocks := @p430_l41 -- 430:41-136
abbrev DifferentiatedImplicitSystem := @p432_l26 -- 432:26-433:18
abbrev ImplicitGraphOnARegularRectangle := @theorem_6_4_1 -- 430:3-18
abbrev UniquenessInsideTheChosenRectangle := @p432_l03 -- 432:3-15
abbrev ScalarImplicitPartialQuotients := @corollary_6_4_2 -- 433:20-35
abbrev ReplacementDeterminantsForImplicitPartials := @p437_l67 -- 437:67-107

end Trench.IntroductionToRealAnalysis.Chapter06

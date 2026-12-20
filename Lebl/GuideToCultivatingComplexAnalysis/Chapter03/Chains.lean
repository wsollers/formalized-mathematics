import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Changes
import Mathlib.Topology.TietzeExtension

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Set MeasureTheory Chapter01 Chapter02
open scoped ENNReal Topology

variable {a b c : ℝ} {γ α : ℝ → ℂ} {U : Set ℂ} {f g F : ℂ → ℂ}

structure Track (U : Set ℂ) where
  start : ℝ
  stop : ℝ
  curve : ℝ → ℂ
  path : RegularPath curve start stop
  inside : MapsTo curve (Icc start stop) U

def definition_3_1_9 (U : Set ℂ) := List (ℤ × Track U)
abbrev Chain := definition_3_1_9

def Track.trace (p : Track U) := p.curve '' Icc p.start p.stop
def Track.run (p : Track U) := Line p.curve p.start p.stop
def Track.closed (p : Track U) := p.curve p.start = p.curve p.stop

variable {A B : List (ℤ × Track U)}

def p058_l90 (A : List (ℤ × Track U)) (f : ℂ → ℂ) :=
  (A.map fun w => (w.1 : ℂ) * w.2.run f).sum
abbrev Along {U} := @p058_l90 U

def p058_l106 (A B : List (ℤ × Track U)) :=
  ∀ f : ℂ → ℂ, ContinuousOn f U → Along A f = Along B f
abbrev SameChain {U} := @p058_l106 U

theorem p058_l113 (f : ℂ → ℂ) : Along ([] : List (ℤ × Track U)) f = 0 := rfl
abbrev EmptyChain := @p058_l113

def scale (n : ℤ) (A : List (ℤ × Track U)) := A.map fun w => (n*w.1,w.2)

theorem p059_l03 (A B : List (ℤ × Track U)) (n : ℤ) (f : ℂ → ℂ) :
    Along (A ++ B) f = Along A f + Along B f ∧ Along (scale n A) f = n * Along A f := by
  constructor
  · simp [Along,p058_l90]
  · induction A with
    | nil => simp [scale,Along,p058_l90]
    | cons w A ih =>
      simp [scale,Along,p058_l90,mul_add,mul_assoc] at ih ⊢
      exact ih
abbrev ChainArithmetic := @p059_l03

theorem p059_l10 : SameChain A B ↔ SameChain (A ++ scale (-1) B) [] := by
  simp only [SameChain,p058_l106,(p059_l03 _ _ 1 _).1,(p059_l03 B [] (-1) _).2,
    p058_l113, Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg,sub_eq_zero]
abbrev DifferenceChainTest := @p059_l10

def trace (A : List (ℤ × Track U)) := ⋃ w ∈ A, w.2.trace

theorem traceCompact (A : List (ℤ × Track U)) : IsCompact (trace A) :=
  A.finite_toSet.isCompact_biUnion fun w _ =>
    isCompact_Icc.image_of_continuousOn (p052_l28 w.2.path)

theorem p059_l15 (s : Set ℂ) (hs : IsClosed s) (k : ContinuousOn f s) :
    ∃ g : ℂ → ℂ, Continuous g ∧ EqOn g f s := by
  obtain ⟨r,hr⟩ := ContinuousMap.exists_restrict_eq hs
    (⟨_, continuousOn_iff_continuous_restrict.mp (Complex.continuous_re.comp_continuousOn k)⟩ : C(s,ℝ))
  obtain ⟨i,hi⟩ := ContinuousMap.exists_restrict_eq hs
    (⟨_, continuousOn_iff_continuous_restrict.mp (Complex.continuous_im.comp_continuousOn k)⟩ : C(s,ℝ))
  refine ⟨fun z => r z + (i z : ℂ)*I, by fun_prop, fun z hz => ?_⟩
  have er : r z = (f z).re := DFunLike.congr_fun hr ⟨z,hz⟩
  have ei : i z = (f z).im := DFunLike.congr_fun hi ⟨z,hz⟩
  dsimp only
  rw [er,ei,re_add_im]
abbrev ExtendFromTraces := @p059_l15

theorem alongCongr (e : EqOn g f (trace A)) : Along A g = Along A f := by
  unfold Along p058_l90
  congr 1
  apply List.map_congr_left
  intro w hw
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (Pieces.lt w.2.path).le]
  intro t ht
  exact congrArg (· * deriv w.2.curve t)
    (e (mem_iUnion₂.mpr ⟨w,hw,t,ht,rfl⟩))

theorem remark_3_1_10 :
    SameChain A B ↔ ∀ f : ℂ → ℂ, ContinuousOn f (trace A ∪ trace B) → Along A f = Along B f := by
  constructor
  · intro h f k
    obtain ⟨g,cg,e⟩ := p059_l15 _ ((traceCompact A).union (traceCompact B)).isClosed k
    rw [← alongCongr (e.mono subset_union_left),← alongCongr (e.mono subset_union_right)]
    exact h g cg.continuousOn
  · intro h f k
    have m : ∀ C : List (ℤ × Track U), trace C ⊆ U := fun _ =>
      iUnion₂_subset fun w _ => w.2.inside.image_subset
    exact h _ (k.mono (union_subset (m A) (m B)))
abbrev EquivalenceOnTraces := @remark_3_1_10

def splice (γ α : ℝ → ℂ) (b t : ℝ) := if t ≤ b then γ t else α t

private theorem congrLine (e : EqOn γ α (Icc a b)) (lt : a < b) :
    Line γ a b f = Line α a b f := by
  apply intervalIntegral.integral_congr_Ioo_of_le lt.le
  intro t ht
  have k : γ =ᶠ[nhds t] α :=
    (Filter.eventually_mem_set.mpr (Ioo_mem_nhds ht.1 ht.2)).mono fun _ hx => e (Ioo_subset_Icc_self hx)
  dsimp only
  rw [k.eq_of_nhds,k.deriv_eq]

theorem exercise_3_1_11 (h : RegularPath γ a b) (k : RegularPath α b c) (e : γ b = α b) :
    RegularPath (splice γ α b) a c ∧
    ∀ f : ℂ → ℂ, ContinuousOn f (splice γ α b '' Icc a c) →
      Line (splice γ α b) a c f = Line γ a b f + Line α b c f := by
  have l : EqOn (splice γ α b) γ (Icc a b) := fun t ht => if_pos ht.2
  have r : EqOn (splice γ α b) α (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with E|E
    · subst t; simp [splice,e]
    exact if_neg E.not_ge
  have p := (Pieces.congr h l.symm).join (Pieces.congr k r.symm)
  refine ⟨p,fun f hf => ?_⟩
  rw [← congrLine l (Pieces.lt h),← congrLine r (Pieces.lt k)]
  exact (lineSplit p hf (left_mem_Icc.mpr p.lt.le) ⟨(Pieces.lt h).le,(Pieces.lt k).le⟩
    (right_mem_Icc.mpr p.lt.le)).symm
abbrev GlueAdjacentPaths := @exercise_3_1_11

theorem exercise_3_1_13_b :
    ∃ γ : ℝ → ℂ, RegularPath γ 0 2 ∧ ∀ f : ℂ → ℂ, ContinuousOn f (γ '' Icc 0 2) →
      Line γ 0 2 f = 0 := by
  let p := fun t : ℝ => (t : ℂ)
  let q := fun t : ℝ => ((2-t : ℝ) : ℂ)
  have dp : ∀ t, HasDerivAt p 1 t := fun t => by simpa [p] using (hasDerivAt_id' t).ofReal_comp
  have dq : ∀ t, HasDerivAt q (-1) t := fun t => by
    simpa [q] using ((hasDerivAt_id' t).const_sub 2).ofReal_comp
  have k := exercise_3_1_11 (γ := p) (α := q)
    (.arc zero_lt_one _ (by unfold p; fun_prop) continuousOn_const (fun t _ => dp t)
      (fun _ _ _ => one_ne_zero))
    (.arc (by norm_num : (1:ℝ) < 2) _ (by unfold q; fun_prop) continuousOn_const
      (fun t _ => dq t) (fun _ _ _ => neg_ne_zero.mpr one_ne_zero))
    (by norm_num [p,q])
  refine ⟨_,k.1,fun f hf => ?_⟩
  rw [k.2 f hf]
  simp only [Line,definition_3_1_3,(dp _).deriv,(dq _).deriv,mul_one,mul_neg,
    intervalIntegral.integral_neg]
  have e := intervalIntegral.integral_comp_sub_left (fun t => f (p t)) (a := 1) (b := 2) 2
  norm_num [p,q] at e ⊢
  rw [e]; simp
abbrev OutAndBack := exercise_3_1_13_b

def definition_3_1_12 (z w : ℂ) (t : ℝ) := (1-(t:ℂ))*z + t*w
abbrev Edge := definition_3_1_12

theorem edgeD (z w : ℂ) (t : ℝ) : HasDerivAt (Edge z w) (w-z) t := by
  convert! (((hasDerivAt_id' t).ofReal_comp.const_sub 1).mul_const z).add
    ((hasDerivAt_id' t).ofReal_comp.mul_const w) using 1
  simp; ring

theorem p060_l03 {z w : ℂ} (e : z ≠ w) : RegularPath (Edge z w) 0 1 :=
  .arc zero_lt_one _ (by unfold Edge definition_3_1_12; fun_prop) continuousOn_const
    (fun t _ => edgeD _ _ t) (fun _ _ _ => sub_ne_zero.mpr e.symm)
abbrev RegularSegment := @p060_l03

def side (z w : ℂ) (f : ℂ → ℂ) := Line (Edge z w) 0 1 f

theorem p060_l04 (z w : ℂ) : side z w f = - side w z f := by
  simp only [side,Line,definition_3_1_3,(edgeD _ _ _).deriv]
  have e := intervalIntegral.integral_comp_sub_left (fun t => f (Edge w z t) * (z-w))
    (a := 0) (b := 1) 1
  rw [sub_self,sub_zero] at e
  rw [← e,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show Edge w z (1-t) = Edge z w t by
    unfold Edge definition_3_1_12; push_cast; ring]
  ring
abbrev ReverseSegment := @p060_l04

def p060_l05 (p : Track U) :=
  ∃ n : ℕ, ∃ z : ℕ → ℂ, (∀ i < n, z i ≠ z (i+1) ∧ MapsTo (Edge (z i) (z (i+1))) (Icc 0 1) U) ∧
    ∀ f : ℂ → ℂ, ContinuousOn f U → p.run f = ∑ i ∈ Finset.range n, side (z i) (z (i+1)) f
abbrev Polygonal := @p060_l05

def definition_3_1_13 (A : List (ℤ × Track U)) (f : ℂ → ℂ) :=
  (A.map fun w => ((|w.1| : ℤ) : ℂ) * ArcIntegral w.2.curve w.2.start w.2.stop f).sum
abbrev UnsignedChain {U} := @definition_3_1_13 U

theorem p060_l43 (A : List (ℤ × Track U)) :
    UnsignedChain (scale (-1) A) f = UnsignedChain A f := by
  simp [UnsignedChain,definition_3_1_13,scale,Function.comp_def]
abbrev ChainLengthReversal := @p060_l43

def weight (A : List (ℤ × Track U)) (f : ℂ → ℝ) :=
  (A.map fun w => |(w.1 : ℝ)| *
    ∫ t in w.2.start..w.2.stop, f (w.2.curve t) * ‖deriv w.2.curve t‖).sum

theorem proposition_3_1_14 (k : ContinuousOn f (trace A)) :
    ‖Along A f‖ ≤ weight A (fun z => ‖f z‖) ∧
    ∀ M : ℝ, (∀ z ∈ trace A, ‖f z‖ ≤ M) → ‖Along A f‖ ≤ M * weight A (fun _ => 1) := by
  induction A with
  | nil => simp [Along,p058_l90,weight]
  | cons w A ih =>
    have l : w.2.trace ⊆ trace (w::A) := fun _ hx => mem_iUnion₂.mpr ⟨w,by simp,hx⟩
    have r : trace A ⊆ trace (w::A) := by
      intro z hz
      obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨i,List.mem_cons_of_mem _ hi,hz⟩
    have j := proposition_3_1_8 w.2.path (k.mono l)
    specialize ih (k.mono r)
    have eq : Along (w::A) f = (w.1 : ℂ)*w.2.run f + Along A f := rfl
    rw [eq]
    constructor
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_intCast]
      exact add_le_add (mul_le_mul_of_nonneg_left j.1 (abs_nonneg _)) ih.1
    · intro M h
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_intCast]
      have B := add_le_add (mul_le_mul_of_nonneg_left (j.2 M (fun z hz => h z (l hz)))
        (abs_nonneg (w.1 : ℝ))) (ih.2 M (fun z hz => h z (r hz)))
      exact B.trans_eq (by simp [weight,Length,p057_l93]; ring)
abbrev ChainTriangleAndML := @proposition_3_1_14

def definition_3_2_5 (A : List (ℤ × Track U)) :=
  ∃ B : List (ℤ × Track U), SameChain A B ∧ ∀ w ∈ B, w.2.closed
abbrev Cycle {U} := @definition_3_2_5 U

theorem corollary_3_2_6 (h : Cycle A) (k : ContinuousOn f U) (p : Primitive F f U) :
    Along A f = 0 := by
  obtain ⟨B,e,c⟩ := h
  rw [e f k]
  clear e
  induction B with
  | nil => rfl
  | cons w B ih =>
    have r : w.2.curve w.2.start = w.2.curve w.2.stop := c w (by simp)
    change (w.1 : ℂ) * Line w.2.curve w.2.start w.2.stop f + Along B f = 0
    rw [theorem_3_2_3 w.2.path w.2.inside k p,r,sub_self,mul_zero,zero_add]
    exact ih fun i hi => c i (by simp [hi])
abbrev ExactCycleVanishes := @corollary_3_2_6

theorem exactCycle (h : Cycle A) (hu : IsOpen U) (p : IsExactOn f U) : Along A f = 0 := by
  obtain ⟨F,j⟩ := p
  exact corollary_3_2_6 h (remark_3_2_4 hu j).continuousOn j

theorem exercise_3_2_2 {Γ : List (ℤ × Track univ)} (h : Cycle Γ) (P : Polynomial ℂ) :
    Along Γ (fun z => P.eval z) = 0 :=
  exactCycle h isOpen_univ (Differentiable.isExactOn_univ fun z => (P.hasDerivAt z).differentiableAt)
abbrev PolynomialCycleProof := @exercise_3_2_2

theorem corollary_3_2_7 {Γ : List (ℤ × Track univ)} (h : Cycle Γ) (P : Polynomial ℂ) :
    Along Γ (fun z => P.eval z) = 0 := exercise_3_2_2 h P
abbrev PolynomialCycle := @corollary_3_2_7

theorem exercise_3_2_3 {p : ℂ} {R : ℝ≥0∞} {c : ℕ → ℂ}
    {Γ : List (ℤ × Track (Disk p R))} (h : Cycle Γ) (k : Expands f c p R) :
    Along Γ f = 0 := by
  obtain ⟨g,_,_,D⟩ := Chapter02.exercise_2_4_6 k
  exact exactCycle h (diskOpen _ _) ⟨g,D⟩
abbrev SeriesCycle := @exercise_3_2_3

theorem alongSub (A : List (ℤ × Track U)) (k : ContinuousOn f U) (j : ContinuousOn g U) :
    Along A (fun z => f z - g z) = Along A f - Along A g := by
  induction A with
  | nil => simp [Along,p058_l90]
  | cons w A ih =>
    have i := Pieces.int w.2.path (k.mono w.2.inside.image_subset)
    have l := Pieces.int w.2.path (j.mono w.2.inside.image_subset)
    simp only [Along,p058_l90,List.map_cons,List.sum_cons,Track.run,Line,definition_3_1_3,
      sub_mul,intervalIntegral.integral_sub i l] at ih ⊢
    rw [ih]; ring

theorem exercise_3_2_4 (hu : IsOpen U) (h : Cycle A) (k : Holomorphic f U) {p : ℂ} (hp : p ∈ U) :
    ∃ g : ℂ → ℂ, Holomorphic g U ∧ g p = 0 ∧ deriv g p = 0 ∧ Along A g = Along A f := by
  let L := fun z => f p + deriv f p * (z-p)
  have D : ∀ z, HasDerivAt L (deriv f p) z := fun z => by
    simpa [L] using (((hasDerivAt_id' z).sub_const p).const_mul (deriv f p)).const_add (f p)
  have d : Differentiable ℂ L := fun z => (D z).differentiableAt
  have a : Along A L = 0 := by
    obtain ⟨F,j⟩ := d.isExactOn_univ
    exact exactCycle h hu ⟨F,fun z _ => j z trivial⟩
  refine ⟨fun z => f z - L z,fun z hz => (k z hz).sub (d z),by simp [L],?_,?_⟩
  · exact ((k p hp).hasDerivAt.sub (D p)).deriv.trans (sub_self _)
  rw [alongSub A ((p027_l15 hu).mp k).continuousOn d.continuous.continuousOn,a,sub_zero]
abbrev RemoveFirstJet := @exercise_3_2_4

theorem exercise_3_2_5 {Γ : List (ℤ × Track ({0}ᶜ : Set ℂ))} (h : Cycle Γ)
    {n : ℤ} (e : n ≠ -1) : Along Γ (fun z => z^n) = 0 := by
  refine exactCycle h isClosed_singleton.isOpen_compl ⟨fun z => z^(n+1) / ((n+1:ℤ) : ℂ), ?_⟩
  intro z hz
  have v : ((n+1:ℤ) : ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  convert! (hasDerivAt_zpow (n+1) z (.inl hz)).div_const ((n+1 : ℤ) : ℂ) using 1
  rw [add_sub_cancel_right]; field_simp
abbrev AllOtherLaurentPowers := @exercise_3_2_5

theorem exercise_3_2_6 : ¬ IsExactOn (fun z : ℂ => z⁻¹) {0}ᶜ := by
  rintro ⟨F,h⟩
  obtain ⟨⟨⟨p,e⟩,_⟩,s,j⟩ := p056_l47 0 (r := 1) one_pos
  have m : MapsTo (circleMap 0 1) (Icc 0 (2*Real.pi)) {0}ᶜ :=
    fun _ _ => circleMap_ne_center one_ne_zero
  have q := theorem_3_2_3 p m (continuousOn_id.inv₀ (fun _ hx => hx)) h
  rw [e,sub_self,j] at q
  have y := example_3_1_4 (r := 1) one_pos (-1)
  simp at y
  have nz : (2*Real.pi*I : ℂ) ≠ 0 := by exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  exact nz (y.symm.trans q)
abbrev NoGlobalReciprocalPrimitive := exercise_3_2_6

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03

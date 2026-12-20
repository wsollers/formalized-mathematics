import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Lines
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Metric Filter Chapter01
open scoped Topology ENNReal

section Hull
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {K L U V : Set X} {A B : Set (X → EReal)}

def p090_l48 (K U : Set X) := IsCompact (closure K) ∧ closure K ⊆ U
abbrev CompactlyInside := @p090_l48

lemma p090_l48.subset (h : p090_l48 K U) : K ⊆ U := subset_closure.trans h.2

lemma p090_l48.mono (h : p090_l48 K U) (s : L ⊆ K) : p090_l48 L U :=
  ⟨h.1.of_isClosed_subset isClosed_closure (closure_mono s),(closure_mono s).trans h.2⟩

lemma p090_l48.into (h : p090_l48 K U) (s : U ⊆ V) : p090_l48 K V := ⟨h.1,h.2.trans s⟩

lemma p090_l48.image [T2Space Y] {W : Set Y} {F : X → Y} (h : p090_l48 K U)
    (c : ContinuousOn F U) (s : MapsTo F U W) : p090_l48 (F '' K) W := by
  have t := h.1.image_of_continuousOn (c.mono h.2)
  have b := closure_minimal (image_mono (subset_closure (s := K)) (f := F)) t.isClosed
  exact ⟨t.of_isClosed_subset isClosed_closure b,b.trans (image_subset_iff.mpr
    fun _ hx => s (h.2 hx))⟩

lemma p090_l48.component {x : X} (h : p090_l48 K U)
    (s : K ⊆ connectedComponentIn U x) (hx : x ∈ U) :
    p090_l48 K (connectedComponentIn U x) := by
  have i : IsPreconnected (connectedComponentIn U x ∪ closure K) :=
    isPreconnected_connectedComponentIn.subset_closure subset_union_left
      (union_subset subset_closure (closure_mono s))
  exact ⟨h.1,subset_union_right.trans (i.subset_connectedComponentIn
    (Or.inl (mem_connectedComponentIn hx)) (union_subset (connectedComponentIn_subset _ _) h.2))⟩

def definition_2_5_1 (U : Set X) (A : Set (X → EReal)) (K : Set X) :=
  {x ∈ U | ∀ f ∈ A, f x ≤ sSup (f '' K)}
abbrev FunctionalHull := @definition_2_5_1

def p090_l22 (U : Set X) (A : Set (X → EReal)) :=
  IsOpen U ∧ ∀ K, p090_l48 K U → p090_l48 (definition_2_5_1 U A K) U
abbrev FunctionallyConvex := @p090_l22

theorem p090_l25 (s : K ⊆ U) : K ⊆ definition_2_5_1 U A K :=
  fun _ hx => ⟨s hx,fun _ _ => le_sSup (mem_image_of_mem _ hx)⟩
abbrev HullContains := @p090_l25

theorem p090_l26 (s : A ⊆ B) : definition_2_5_1 U B K ⊆ definition_2_5_1 U A K :=
  fun _ hx => ⟨hx.1,fun _ hf => hx.2 _ (s hf)⟩
abbrev HullAntitoneInTests := @p090_l26

lemma hull_bound {x : X} (h : x ∈ definition_2_5_1 U A K)
    {f : X → EReal} (hf : f ∈ A) {a : EReal} (b : ∀ y ∈ K, f y ≤ a) : f x ≤ a := by
  apply (h.2 _ hf).trans (sSup_le ?_)
  rintro _ ⟨y,hy,rfl⟩
  exact b y hy

def definition_2_5_3 (U : Set X) (f : X → ℝ) :=
  ∀ r : ℝ, p090_l48 {x ∈ U | f x < r} U
abbrev Exhaustion := @definition_2_5_3

lemma hull_of_exhaustion (o : IsOpen U) {f : X → ℝ} (c : ContinuousOn f U)
    (h : definition_2_5_3 U f) (m : (fun x => (f x : EReal)) ∈ A) : p090_l22 U A := by
  refine ⟨o,fun K hk => ?_⟩
  obtain ⟨r,hr⟩ := hk.1.bddAbove_image (c.mono hk.2)
  apply (h (r+1)).mono
  intro x hx
  refine ⟨hx.1,lt_of_le_of_lt (EReal.coe_le_coe_iff.mp (hull_bound hx m
    (a := ↑r) (fun y hy => EReal.coe_le_coe (hr ⟨y,subset_closure hy,rfl⟩)))) ?_⟩
  exact lt_add_one _

end Hull

section Exhaustion
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {U V : Set E}

def p092_l09 (U : Set E) := Chapter00.p006_l08 U ∧
  ∃ f : E → ℝ, ContinuousOn f U ∧ p084_l03 U (fun z => f z) ∧ definition_2_5_3 U f
abbrev HartogsPseudoconvex := @p092_l09

theorem theorem_2_5_6_ii_iii (h : p092_l09 U) : p090_l22 U {f | p084_l03 U f} := by
  obtain ⟨d,f,c,s,e⟩ := h
  exact hull_of_exhaustion d.1 c e s
abbrev ExhaustionControlsHull := @theorem_2_5_6_ii_iii

lemma psh_max {f g : E → ℝ} (a : p084_l03 U (fun x => f x))
    (b : p084_l03 U (fun x => g x)) : p084_l03 U (fun x => ↑(max (f x) (g x))) := by
  have eq (x : E) : (↑(max (f x) (g x)) : EReal) = (f x : EReal) ⊔ (g x : EReal) := by
    rcases le_total (f x) (g x) with l|l
    · rw [max_eq_right l,sup_eq_right.mpr (EReal.coe_le_coe l)]
    · rw [max_eq_left l,sup_eq_left.mpr (EReal.coe_le_coe l)]
  simp_rw [eq]
  exact a.sup b

theorem exercise_2_5_6 (hu : p092_l09 U) (hv : p092_l09 V) {x : E} (hx : x ∈ U ∩ V) :
    p092_l09 (connectedComponentIn (U ∩ V) x) := by
  obtain ⟨a,f,cf,sf,ef⟩ := hu
  obtain ⟨b,g,cg,sg,eg⟩ := hv
  have s := connectedComponentIn_subset (U ∩ V) x
  have u := s.trans inter_subset_left
  have v := s.trans inter_subset_right
  refine ⟨⟨(a.1.inter b.1).connectedComponentIn,isConnected_connectedComponentIn_iff.mpr hx⟩,
    fun z => max (f z) (g z),(cf.mono u).sup (cg.mono v),psh_max (sf.mono u) (sg.mono v),
    fun r => ?_⟩
  apply p090_l48.component _ (sep_subset _ _) hx
  have t := (ef r).mono (L := {z ∈ connectedComponentIn (U ∩ V) x | max (f z) (g z) < r})
    (fun _ hz => ⟨u hz.1,(max_lt_iff.mp hz.2).1⟩)
  exact ⟨t.1,subset_inter t.2 ((eg r).mono (fun _ hz =>
    ⟨v hz.1,(max_lt_iff.mp hz.2).2⟩)).2⟩
abbrev HartogsIntersection := @exercise_2_5_6

theorem exercise_2_5_7 {W : Set F} (hu : p092_l09 U) (hw : p092_l09 W) :
    p092_l09 (U ×ˢ W) := by
  obtain ⟨a,f,cf,sf,ef⟩ := hu
  obtain ⟨b,g,cg,sg,eg⟩ := hw
  have u : MapsTo Prod.fst (U ×ˢ W) U := fun _ h => h.1
  have v : MapsTo Prod.snd (U ×ˢ W) W := fun _ h => h.2
  refine ⟨⟨a.1.prod b.1,a.2.prod b.2⟩,fun z => max (f z.1) (g z.2),
    (cf.comp continuous_fst.continuousOn u).sup (cg.comp continuous_snd.continuousOn v),
    psh_max (sf.linear (ContinuousLinearMap.fst ℂ E F) u)
      (sg.linear (ContinuousLinearMap.snd ℂ E F) v),fun r => ?_⟩
  have eq : {z ∈ U ×ˢ W | max (f z.1) (g z.2) < r} =
      {x ∈ U | f x < r} ×ˢ {y ∈ W | g y < r} := by
    ext; simp only [mem_setOf_eq,mem_prod,max_lt_iff]; tauto
  rw [eq,p090_l48,closure_prod_eq]
  exact ⟨(ef r).1.prod (eg r).1,fun _ h => ⟨(ef r).2 h.1,(eg r).2 h.2⟩⟩
abbrev HartogsProduct := @exercise_2_5_7

def p092_l42 (U : Set E) (c z : E) : ℝ≥0∞ :=
  ⨆ r : NNReal, ⨆ (_ : MapsTo (line z c) (ball 0 (r : ℝ)) U), (r : ENNReal)
abbrev DirectionalRadius := @p092_l42

theorem exercise_2_5_11_counterexample (U : Set E) :
    DifferentiableOn ℂ (fun _ : E => (0:ℂ)) U ∧
    ¬ p092_l09 {z ∈ U | (fun _ : E => (0:ℂ)) z ≠ 0} := by
  refine ⟨differentiableOn_const _,fun h => ?_⟩
  obtain ⟨z,_,hn⟩ := h.1.2.nonempty
  exact hn rfl
abbrev HartogsDeletionObstruction := @exercise_2_5_11_counterexample

theorem exercise_2_5_13_b :
    let D := closedBall (0:ℂ) 1
    let T := {x : ℂ × ℂ | ‖x.2‖ < ‖x.1‖}
    let φ := fun z : ℂ => (z,(0:ℂ))
    Differentiable ℂ φ ∧ Function.Injective φ ∧ 0 ∈ φ '' D ∧ (0 : ℂ × ℂ) ∉ T ∧
      φ '' D \ {0} ⊆ T ∧ φ '' sphere 0 1 ⊆ T := by
  dsimp only
  refine ⟨by fun_prop,fun _ _ h => congrArg Prod.fst h,
    ⟨0,mem_closedBall_self zero_le_one,rfl⟩,by simp,?_,?_⟩
  · rintro _ ⟨⟨z,_,rfl⟩,h⟩
    simpa using (norm_pos_iff.mpr (show z ≠ 0 by rintro rfl; exact h rfl))
  · rintro _ ⟨z,hz,rfl⟩
    simp [show ‖z‖ = 1 by simpa using mem_sphere.mp hz]
abbrev PuncturedAxisDisc := exercise_2_5_13_b

end Exhaustion

theorem p098_l03 (M A t x : ℝ) (a : 3^4 * M^2 / 4 ≤ A) :
    0 ≤ t^2 - 3^2 * M * x * t + A * x^2 := by
  nlinarith [sq_nonneg (t - 9 * M * x / 2),mul_le_mul_of_nonneg_right a (sq_nonneg x)]
abbrev BarrierDiscriminant := p098_l03

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02

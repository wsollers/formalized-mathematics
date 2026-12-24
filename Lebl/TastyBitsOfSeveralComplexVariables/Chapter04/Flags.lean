import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Vanishing

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Set Function
open scoped ContDiff
variable {k m n : ℕ} {U : Set (Space n)}

def embedTail (k : ℕ) : (m : ℕ) → Space m → Space k → Space (k+m)
  | 0, _, z => z
  | j+1, a, z => face (a 0) (embedTail k j (drop a) z)

theorem exercise_4_5_7_coordinate (pos : 1 ≤ k) (a : Space m)
    {V : Set (Space (k+m))} (o : IsOpen V)
    (van : ∀ j, 1 ≤ j → j < k+m → Subsingleton (Dolbeault o 0 j)) :
    (∃ w : IsOpen (embedTail k m a ⁻¹' V),
      ∀ j, 1 ≤ j → j < k → Subsingleton (Dolbeault w 0 j)) ∧
    ∀ f : Space k → ℂ, DifferentiableOn ℂ f (embedTail k m a ⁻¹' V) →
      ∃ F, DifferentiableOn ℂ F V ∧ EqOn (F ∘ embedTail k m a) f (embedTail k m a ⁻¹' V) := by
  induction m with
  | zero => exact ⟨⟨o,van⟩,fun f d => ⟨f,d,fun _ _ => rfl⟩⟩
  | succ m ih =>
    obtain ⟨r,t⟩ := ih (drop a) (face_open o (a 0))
      (corollary_4_5_5_coordinate o (a 0) (fun j p h => van j p (by change j ≤ k+m at h; omega)))
    refine ⟨r,fun f d => ?_⟩
    obtain ⟨g,h,e⟩ := t f d
    obtain ⟨F,s,l⟩ := p148_l03 o (a 0) (van 1 le_rfl (by omega)) h
    exact ⟨F,s,fun z hz => (l (show embedTail k m (drop a) z ∈ face (a 0) ⁻¹' V
      from hz)).trans (e hz)⟩
abbrev ExtensionAlongCoordinateFlag := @exercise_4_5_7_coordinate

lemma function_cycle {f : Space n → ℂ} (o : IsOpen U) (h : DifferentiableOn ℂ f U) :
    ∃ a, Cycle U 0 a ∧ a ∅ = f := by
  let a : Column n := fun S => if S = ∅ then f else 0
  have d : degree U 0 a := by
    refine ⟨fun S => ?_,fun S t => ?_⟩
    · unfold a; split
      · exact holo_smooth o h
      exact contDiffOn_const
    simp [a,show S ≠ ∅ by simpa using t,EqOn]
  exact ⟨a,(p139_l13 o d).mpr (by simpa [a] using h),by simp [a]⟩

lemma on_retract (A : AffineChart k n) (o : IsOpen U) {f : Space k → ℂ}
    (d : p146_l07 A U f) :
    ∃ V ⊆ U, IsOpen V ∧ range (place A) ∩ U ⊆ V ∧
      ∃ a, Cycle V 0 a ∧ EqOn (a ∅ ∘ place A) f (place A ⁻¹' U) := by
  let V := U ∩ read A ⁻¹' (place A ⁻¹' U)
  have r : Differentiable ℂ (read A) := by unfold read; fun_prop
  have v : IsOpen V := o.inter ((p149_l03 A o).preimage r.continuous)
  obtain ⟨a,c,e⟩ := function_cycle v ((show DifferentiableOn ℂ f (place A ⁻¹' U) from d).comp
    r.differentiableOn (fun _ h => h.2))
  refine ⟨V,inter_subset_left,v,?_,a,c,fun x _ => by simp [e,read_place A x]⟩
  rintro _ ⟨⟨z,rfl⟩,h⟩
  exact ⟨h,by rw [mem_preimage,read_place A z]; exact h⟩

theorem p148_l03_affine (o : IsOpen U) (van : Subsingleton (Dolbeault o 0 1))
    (A : AffineChart k n) {g : Space n → ℂ} (h : DifferentiableOn ℂ g U)
    (eq : ∀ x ∈ U, g x = 0 ↔ x ∈ range (place A)) : p146_l12 A U := by
  intro f d
  obtain ⟨V,s,v,l,a,c,e⟩ := on_retract A o d
  obtain ⟨b,r,t⟩ := p148_l26 o v s h (fun x hx m => l ⟨(eq x hx).mp m,hx⟩) van c
  exact ⟨b ∅,(p139_l13 o r.1).mp r,fun z hz =>
    (t ∅ _ hz ((eq _ hz).mpr (mem_range_self _))).trans (e hz)⟩
abbrev HolomorphicExtensionFromPrincipalFlat := @p148_l03_affine

theorem exercise_4_5_5_functions (o : IsOpen U) (van : Subsingleton (Dolbeault o 0 1))
    (A B : AffineChart k n) {g h : Space n → ℂ}
    (d : DifferentiableOn ℂ g U) (t : DifferentiableOn ℂ h U)
    (l : ∀ x ∈ U, g x = 0 ↔ x ∈ range (place A))
    (r : ∀ x ∈ U, h x = 0 ↔ x ∈ range (place B))
    (sep : Disjoint (range (place A) ∩ U) (range (place B) ∩ U))
    {f u : Space k → ℂ} (s : p146_l07 A U f) (p : p146_l07 B U u) :
    ∃ F, DifferentiableOn ℂ F U ∧ EqOn (F ∘ place A) f (place A ⁻¹' U) ∧
      EqOn (F ∘ place B) u (place B ⁻¹' U) := by
  obtain ⟨V,sv,v,x,a,ca,ea⟩ := on_retract A o s
  obtain ⟨W,sw,w,y,b,cb,eb⟩ := on_retract B o p
  have ne (z) (hz : z ∈ U) (m : g z = 0) (q : h z = 0) :=
    disjoint_left.mp sep ⟨(l z hz).mp m,hz⟩ ⟨(r z hz).mp q,hz⟩
  obtain ⟨c,cl,i,j⟩ := exercise_4_5_5_neighborhoods o v w sv sw d t
    (fun z hz m => ⟨x ⟨(l _ hz).mp m,hz⟩,ne z hz m⟩)
    (fun z hz m => ⟨y ⟨(r _ hz).mp m,hz⟩,fun q => ne z hz q m⟩) van ca cb
  exact ⟨c ∅,(p139_l13 o cl.1).mp cl,
    fun z hz => (i ∅ _ hz ((l _ hz).mpr (mem_range_self _))).trans (ea hz),
    fun z hz => (j ∅ _ hz ((r _ hz).mpr (mem_range_self _))).trans (eb hz)⟩
abbrev TwoDisjointFlatFunctions := @exercise_4_5_5_functions

theorem exercise_4_5_11_counterexample :
    Chapter00.p006_l08 puncture ∧
    (∀ q : ℕ, 1 ≤ q → q ≤ 2-3 → Subsingleton (Dolbeault puncture_domain.1 0 q)) ∧
    (∀ A : AffineChart 3 2, ∀ x ∈ place A ⁻¹' puncture,
      definition_2_1_1 (connectedComponentIn (place A ⁻¹' puncture) x)) ∧
    ¬ definition_2_1_1 puncture := by
  refine ⟨puncture_domain,fun _ h k => by omega,fun A => ?_,
    fun d => (d.2 _ _ puncture_patch (mem_univ 0)).2 rfl⟩
  have t := LinearMap.finrank_le_finrank_of_injective (f := A.axes.toLinearMap) A.left.injective
  have impossible : (3 : ℕ) ≤ 2 := by
    simpa only [Space,p013_l04,Module.finrank_pi,Fintype.card_fin] using t
  exact absurd impossible (by decide)
abbrev OverlargeSectionDimensionIsVacuous := exercise_4_5_11_counterexample

-- Put k free coordinates after m zero coordinates. This is the linear
-- chart used by the coordinate flag argument with every translation zero.
private def flagAxes (k : ℕ) : (m : ℕ) → Space k →ₗ[ℂ] Space (k+m)
  | 0 => LinearMap.id
  | j+1 => (insertZero (k+j)).comp (flagAxes k j)

private lemma flagAxes_injective (k m : ℕ) : Injective (flagAxes k m) := by
  induction m with
  | zero => exact injective_id
  | succ j ih => exact (insertZero_injective _).comp ih

private lemma flagAxes_eq (k m : ℕ) (z : Space k) :
    embedTail k m 0 z = flagAxes k m z := by
  induction m with
  | zero => rfl
  | succ j ih =>
    change face 0 (embedTail k j 0 z) = face 0 (flagAxes k j z)
    rw [ih]

theorem exercise_4_5_7 (domain : Chapter00.p006_l08 U) (A : AffineChart k n)
    (pos : 1 ≤ k) (small : k ≤ n-1)
    (van : ∀ j, 1 ≤ j → j < n → Subsingleton (Dolbeault domain.1 0 j)) :
    (∀ j, 1 ≤ j → j < k → Subsingleton (Dolbeault (p149_l03 A domain.1) 0 j)) ∧
      p146_l12 A U := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  obtain ⟨L,axes⟩ := adaptedFrame A (flagAxes k m) (flagAxes_injective k m)
  let H := Adapted.forward A.origin L
  let V := H ⁻¹' U
  have frame (z : Space k) : H (embedTail k m 0 z) = place A z := by
    rw [flagAxes_eq]
    unfold H Adapted.forward place
    rw [axes]
  have sectionEq : embedTail k m 0 ⁻¹' V = place A ⁻¹' U := by
    ext z
    change H (embedTail k m 0 z) ∈ U ↔ place A z ∈ U
    rw [frame]
  obtain ⟨⟨_,descend⟩,extend⟩ := exercise_4_5_7_coordinate pos (0 : Space m)
    (Adapted.opened domain.1 A.origin L) (fun j lower upper =>
      Adapted.transfer domain.1 A.origin L (van j lower upper))
  refine ⟨fun j lower upper => Adapted.vanishing_congr sectionEq (descend j lower upper),?_⟩
  intro f d
  have h : DifferentiableOn ℂ f (embedTail k m 0 ⁻¹' V) := by rwa [sectionEq]
  obtain ⟨g,dg,agree⟩ := extend f h
  refine ⟨g ∘ Adapted.backward A.origin L,
    dg.comp (Adapted.backward_diff A.origin L).differentiableOn
      (Adapted.back_mem A.origin L),fun z hz => ?_⟩
  have hit : z ∈ embedTail k m 0 ⁻¹' V := by rwa [sectionEq]
  have inverse : Adapted.backward A.origin L (place A z) = embedTail k m 0 z := by
    rw [← frame]
    exact Adapted.left A.origin L _
  rw [comp_apply,comp_apply,inverse]
  exact agree hit
abbrev ExtensionAlongAffineFlag := @exercise_4_5_7

-- Extending scalar data along a flag of length m only uses
-- cohomology in degrees one through m.
private lemma flagExtension {D : Set (Space (k+m))} (o : IsOpen D)
    (van : ∀ j, 1 ≤ j → j ≤ m → Subsingleton (Dolbeault o 0 j)) :
    ∀ f : Space k → ℂ, DifferentiableOn ℂ f (embedTail k m 0 ⁻¹' D) →
      ∃ F, DifferentiableOn ℂ F D ∧ EqOn (F ∘ embedTail k m 0) f (embedTail k m 0 ⁻¹' D) := by
  induction m with
  | zero => exact fun f d => ⟨f,d,fun _ _ => rfl⟩
  | succ m ih =>
    intro f d
    have next (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ m) :
        Subsingleton (Dolbeault (face_open o 0) 0 j) := by
      obtain _|j := j
      · omega
      exact corollary_4_5_4_coordinate o 0 (van _ lo (by omega)) (van _ (by omega) (by omega))
    obtain ⟨g,h,e⟩ := ih (face_open o 0) next f d
    obtain ⟨F,s,l⟩ := p148_l03 o 0 (van 1 le_rfl (by omega)) h
    exact ⟨F,s,fun z hz => (l (show embedTail k m 0 z ∈ face 0 ⁻¹' D from hz)).trans (e hz)⟩

private lemma extensionThroughCodimension (A : AffineChart k n) (small : k ≤ n) (o : IsOpen U)
    (van : ∀ j, 1 ≤ j → j ≤ n-k → Subsingleton (Dolbeault o 0 j)) : p146_l12 A U := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le small
  obtain ⟨L,axes⟩ := adaptedFrame A (flagAxes k m) (flagAxes_injective k m)
  let H := Adapted.forward A.origin L
  let V := H ⁻¹' U
  have frame (z : Space k) : H (embedTail k m 0 z) = place A z := by
    rw [flagAxes_eq]
    unfold H Adapted.forward place
    rw [axes]
  have sectionEq : embedTail k m 0 ⁻¹' V = place A ⁻¹' U := by
    ext z
    change H (embedTail k m 0 z) ∈ U ↔ place A z ∈ U
    rw [frame]
  intro f d
  have h : DifferentiableOn ℂ f (embedTail k m 0 ⁻¹' V) := by rwa [sectionEq]
  obtain ⟨g,dg,agree⟩ := flagExtension (k := k) (m := m) (Adapted.opened o A.origin L)
    (fun j lower upper => Adapted.transfer o A.origin L (van j lower (by omega))) f h
  refine ⟨g ∘ Adapted.backward A.origin L,
    dg.comp (Adapted.backward_diff A.origin L).differentiableOn
      (Adapted.back_mem A.origin L),fun z hz => ?_⟩
  have hit : z ∈ embedTail k m 0 ⁻¹' V := by rwa [sectionEq]
  have inverse : Adapted.backward A.origin L (place A z) = embedTail k m 0 z := by
    rw [← frame]
    exact Adapted.left A.origin L _
  rw [comp_apply,comp_apply,inverse]
  exact agree hit

private lemma chartThrough (pos : 0 < k) (small : k ≤ n) {y q : Space n} (ne : q ≠ y) :
    ∃ A : AffineChart k n, A.origin = y ∧ q ∈ range (place A) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le small
  let e := flagAxes k m
  let t : Space k := Pi.single (⟨0,pos⟩ : Fin k) 1
  have nt : t ≠ 0 := by
    intro zero
    have := congrFun zero (⟨0,pos⟩ : Fin k)
    simp [t] at this
  have en : e t ≠ 0 := by rw [← map_zero e]; exact (flagAxes_injective k m).ne nt
  have injective (u : Space (k+m)) (hu : u ≠ 0) :
      Injective (LinearMap.toSpanSingleton ℂ _ u) := by
    intro a b eq
    exact smul_left_injective ℂ hu eq
  let source := LinearEquiv.ofInjective _ (injective (e t) en)
  let target := LinearEquiv.ofInjective _ (injective (q-y) (sub_ne_zero.mpr ne))
  obtain ⟨L,h⟩ := Submodule.exists_linearEquiv_restrict_eq (source.symm.trans target)
  have mapped : L (e t) = q-y := by
    have eq := h (source 1)
    rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at eq
    simpa [source,target] using eq.symm
  let T := L.toLinearMap.comp e
  have inj : Injective T := L.injective.comp (flagAxes_injective k m)
  obtain ⟨P,inv⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let A : AffineChart k (k+m) :=
    ⟨y,T.toContinuousLinearMap,P.toContinuousLinearMap,fun z => DFunLike.congr_fun inv z⟩
  refine ⟨A,rfl,t,?_⟩
  change y + L (e t) = q
  rw [mapped,add_sub_cancel]

private lemma extendByZero {D : Set (Space k)} (o : IsOpen D) {f : Space k → ℂ}
    (d : DifferentiableOn ℂ f (connectedComponentIn D 0)) :
    DifferentiableOn ℂ ((connectedComponentIn D 0).indicator f) D := by
  let C := connectedComponentIn D 0
  intro z hz
  by_cases p : z ∈ C
  · have reg := d.differentiableAt (o.connectedComponentIn.mem_nhds p)
    apply DifferentiableAt.differentiableWithinAt
    apply reg.congr_of_eventuallyEq
    filter_upwards [o.connectedComponentIn.mem_nhds p] with w hw
    exact indicator_of_mem hw f
  apply DifferentiableAt.differentiableWithinAt
  apply (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
  filter_upwards [o.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz)] with w hw
  apply indicator_of_notMem
  intro inside
  apply p
  rw [show C = connectedComponentIn D z from
    (connectedComponentIn_eq inside).trans (connectedComponentIn_eq hw).symm]
  exact mem_connectedComponentIn hz

open Metric in
private lemma noEscapingSection (u : Chapter00.p006_l08 U) (pos : 0 < k) (small : k ≤ n)
    (ext : ∀ A : AffineChart k n, p146_l12 A U)
    (sections : ∀ A : AffineChart k n, ∀ z ∈ place A ⁻¹' U,
      definition_2_1_1 (connectedComponentIn (place A ⁻¹' U) z)) :
    definition_2_1_1 U := by
  refine ⟨u,fun W V h => ?_⟩
  by_contra no
  obtain ⟨x,hx⟩ := h.2.1
  obtain ⟨y,q,r,positive,inside,rim,edge,_,outer⟩ := exercise_4_5_8 u.1 h no hx
  have outside : q ∉ U := by simpa [u.1.interior_eq] using edge.2
  let C := connectedComponentIn (U ∩ W) x
  have sub : C ⊆ U ∩ W := connectedComponentIn_subset _ _
  have center := (sub (inside (mem_ball_self positive))).1
  have ne : q ≠ y := fun eq => outside (eq.symm ▸ center)
  obtain ⟨A,origin,t,hit⟩ := chartThrough pos small ne
  let D := place A ⁻¹' U
  have zero : place A 0 = y := by simp [place,origin]
  have member : (0 : Space k) ∈ D := show place A 0 ∈ U by rwa [zero]
  have domain := sections A 0 member
  -- Use the two concentric balls in the agreement component and
  -- continuation domain, now cut by the same affine k-plane.
  let sectionBall (s : ℝ) := place A ⁻¹' ball y s
  have openBall (s) : IsOpen (sectionBall s) := isOpen_ball.preimage (place_diff A).continuous
  have mem (s : ℝ) (hs : 0 < s) : (0 : Space k) ∈ sectionBall s := by
    change place A 0 ∈ ball y s
    rw [zero]
    exact mem_ball_self hs
  have convex (s) : Convex ℝ (sectionBall s) := by
    have e : sectionBall s = A.axes ⁻¹' ball 0 s := by
      ext z
      simp [sectionBall,place,origin,mem_ball,dist_eq_norm]
    rw [e]
    exact (convex_ball _ _).linear_preimage (A.axes.toLinearMap.restrictScalars ℝ)
  have sectionSub : sectionBall r ⊆ connectedComponentIn D 0 :=
    (convex r).isPreconnected.subset_connectedComponentIn (mem r positive)
      (fun _ hz => (sub (inside hz)).1)
  have wider : sectionBall r ⊆ sectionBall (2*r) :=
    preimage_mono (ball_subset_ball (by linarith))
  have p : patch (connectedComponentIn D 0) (sectionBall (2*r)) (sectionBall r) := by
    refine ⟨openBall _,⟨0,mem _ positive⟩,subset_inter sectionSub wider,
      ⟨openBall _,⟨0,mem _ (by positivity)⟩,(convex _).isPreconnected⟩,?_⟩
    intro f d
    obtain ⟨F,dF,eF⟩ := ext A _ (extendByZero (p149_l03 A u.1) d)
    obtain ⟨G,dG,eG⟩ := h.2.2.2.2 F dF
    have op := (u.1.inter h.2.2.2.1.1).connectedComponentIn (x := x)
    have id := p025_l23 ⟨op,isConnected_connectedComponentIn_iff.mpr (h.2.2.1 hx)⟩
      (of_joint op (dG.mono (sub.trans inter_subset_right)))
      (of_joint op (dF.mono (sub.trans inter_subset_left))) (mem_connectedComponentIn (h.2.2.1 hx))
      (eG.eventuallyEq_of_mem (h.1.mem_nhds hx))
    refine ⟨G ∘ place A,dG.comp (place_diff A).differentiableOn (fun _ hz => outer hz),?_⟩
    intro z hz
    exact (id (inside hz)).trans ((eF (sub (inside hz)).1).trans (indicator_of_mem (sectionSub hz) _))
  have insideBig : t ∈ sectionBall (2*r) := by
    rw [frontier_ball _ positive.ne'] at rim
    change place A t ∈ ball y (2*r)
    rw [hit,mem_ball,mem_sphere.mp rim]
    linarith
  have z : place A t ∈ U := connectedComponentIn_subset D 0 (domain.2 _ _ p insideBig)
  exact outside (hit ▸ z)

theorem exercise_4_5_11_corrected (u : Chapter00.p006_l08 U) (small : k ≤ n)
    (van : ∀ j, 1 ≤ j → j ≤ n-k → Subsingleton (Dolbeault u.1 0 j))
    (sections : ∀ A : AffineChart k n, ∀ z ∈ place A ⁻¹' U,
      definition_2_1_1 (connectedComponentIn (place A ⁻¹' U) z)) :
    definition_2_1_1 U := by
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · exact theorem_4_5_6 u (fun j lo hi => van j lo (by omega))
  exact noEscapingSection u pos small
    (fun A => extensionThroughCodimension A small u.1 van) sections
abbrev SectionCriterionWithinDimension := @exercise_4_5_11_corrected

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04

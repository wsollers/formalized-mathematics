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

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04

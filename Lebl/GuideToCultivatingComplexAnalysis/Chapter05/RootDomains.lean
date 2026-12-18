import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Homotopy

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Complex Set Chapter01 Chapter02 Chapter03 Chapter04

private lemma scaleAvoids {x y : ℂ} (u : x ≠ 0) (b : ‖y‖ ≤ ‖x‖)
    (n : x+y ≠ 0) (s : unitInterval) : x + (s:ℝ) • y ≠ 0 := by
  rcases s.property.2.eq_or_lt with e|e
  · simpa only [e,one_smul] using n
  intro h
  have H : x = -((s:ℝ) • y) := eq_neg_of_add_eq_zero_left h
  have k : ‖x‖ = (s:ℝ)*‖y‖ := by
    calc ‖x‖ = ‖-((s:ℝ) • y)‖ := congrArg norm H
         _ = _ := by rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg s.property.1]
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr u) e).not_ge
    (k.le.trans (mul_le_mul_of_nonneg_left b s.property.1))

-- An antipode-free loop contracts off zero. Translate first by its smallest
-- value, slide this offset along the loop to a largest value, then shrink.
private lemma noAntipodes {a b : ℝ} (l : a ≤ b) (g : C(Icc a b,ℂ))
    (e : g (startAt l) = g (stopAt l)) (n : ∀ x y, g x+g y ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ FreeHomotopy Punctured l g (.const _ z) := by
  letI := (convex_Icc a b).contractibleSpace (nonempty_Icc.mpr l)
  have nz (x) : g x ≠ 0 := fun h => n x x (by rw [h,add_zero])
  obtain ⟨x,_,X⟩ := isCompact_univ.exists_isMinOn
    ⟨startAt l,mem_univ _⟩ g.continuous.norm.continuousOn
  obtain ⟨y,_,Y⟩ := isCompact_univ.exists_isMaxOn
    ⟨startAt l,mem_univ _⟩ g.continuous.norm.continuousOn
  let H (z : Icc a b) : C(Icc a b,ℂ) := ⟨fun t => g t+g z,by fun_prop⟩
  have i : FreeHomotopy Punctured l g (H x) := by
    refine ⟨{ toFun := fun u => g u.2 + (u.1:ℝ) • g x
              continuous_toFun := by fun_prop
              map_zero_left := by simp
              map_one_left := by simp [H]
              prop' := ?_ }⟩
    exact fun s => ⟨by simp [e],fun t => scaleAvoids (nz t) (X (mem_univ t)) (n t x) s⟩
  let P := PathConnectedSpace.somePath x y
  have j : FreeHomotopy Punctured l (H x) (H y) := by
    refine ⟨{ toFun := fun u => g u.2 + g (P u.1)
              continuous_toFun := by fun_prop
              map_zero_left := by simp [H,P.source]
              map_one_left := by simp [H,P.target]
              prop' := ?_ }⟩
    exact fun s => ⟨by simp [e],fun t => n t (P s)⟩
  have k : FreeHomotopy Punctured l (.const _ (g y)) (H y) := by
    refine ⟨{ toFun := fun u => g y + (u.1:ℝ) • g u.2
              continuous_toFun := by fun_prop
              map_zero_left := by simp
              map_one_left := by simp [H,add_comm]
              prop' := ?_ }⟩
    exact fun s => ⟨by simp [e],fun t => scaleAvoids (nz y) (Y (mem_univ t)) (n y t) s⟩
  exact ⟨_,nz y,ContinuousMap.HomotopicWith.trans i
    (ContinuousMap.HomotopicWith.trans j (ContinuousMap.HomotopicWith.symm k))⟩

private lemma rootTurns {U : Set ℂ} {p : ℂ} {g : ℂ → ℂ} (m : p ∉ U)
    (d : Holomorphic g U) (v : ∀ z ∈ U, g z^2 = z-p)
    (T : Track U) (e : T.closed) : T.run (poleAt p) = 0 := by
  have l := T.path.lt.le
  have C := (proposition_2_1_3 d).comp (p052_l28 T.path) T.inside
  have N (t) (ht : t ∈ Icc T.start T.stop) : g (T.curve t) ≠ 0 := by
    intro h
    have E := v _ (T.inside ht)
    rw [h,zero_pow (by decide)] at E
    exact m ((sub_eq_zero.mp E.symm) ▸ T.inside ht)
  have A (x y) : onInterval C x + onInterval C y ≠ 0 := by
    intro h
    have w : g (T.curve x) = -g (T.curve y) := eq_neg_of_add_eq_zero_left h
    have b := v _ (T.inside x.property)
    rw [w,neg_sq,v _ (T.inside y.property)] at b
    have q : T.curve y = T.curve x := by simpa using congrArg (· + p) b
    rw [q] at w
    exact N _ x.property (by linear_combination w/2)
  obtain ⟨z,n,H⟩ := noAntipodes l (onInterval C) (congrArg g e) A
  obtain ⟨L,k,_⟩ := p093_l32 l C (p := 0) (by rintro ⟨t,ht,h⟩; exact N _ ht h)
    (exp_log (by rw [sub_zero]; exact N _ (left_mem_Icc.mpr l)))
  have D : L T.stop - L T.start = 0 :=
    transportChange H (p := 0) (by simp [Punctured])
      ⟨onInterval k.1,fun t => k.2 t t.property,rfl⟩
      ⟨.const _ (log z),fun _ => by simpa using exp_log n,sub_self _⟩
  have F : follows T.curve p T.start T.stop (fun t => (↑(2:ℕ):ℂ)*L t) := by
    refine ⟨continuousOn_const.mul k.1,fun t ht => ?_⟩
    have b : exp (L t) = g (T.curve t) := by simpa using k.2 t ht
    rw [exp_nat_mul,b,v _ (T.inside ht)]
  rw [Track.run,p095_l03 T.path (fun i => m (T.inside.image_subset i)) F,← mul_sub,D,mul_zero]

theorem p139_l05 {U : Set ℂ} (o : PlaneDomain U) :
    Simply U ↔ ∀ p ∉ U, ∃ g, Holomorphic g U ∧ ∀ z ∈ U, g z^2 = z-p := by
  constructor
  · exact fun s p m => corollary_4_3_5 s
      (show Holomorphic (fun z => z-p) U from fun _ _ => differentiableAt_fun_id.sub_const _)
      (fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz m)) 2 (by decide)
  intro roots
  refine ⟨o,fun A a p m => ?_⟩
  obtain ⟨g,d,v⟩ := roots p m
  obtain ⟨B,e,j⟩ := a
  rw [Winding,definition_4_1_1,e _ (poleContinuous m)]
  apply mul_eq_zero_of_right
  unfold Along p058_l90
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rw [rootTurns m d v x.2 (j x hx),mul_zero]
abbrev TranslatedRootCriterion := @p139_l05

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05

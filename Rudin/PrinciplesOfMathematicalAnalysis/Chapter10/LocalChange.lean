import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Variables
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Cover

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {a b x : R n} {f g : (R n) → ℝ}
variable {E : Set (R n)} {T P Q : (R n) → R n}

theorem theorem_10_9_translated (c : ContDiffAt ℝ 1 T a) (d : (fderiv ℝ T a).det ≠ 0) :
    ∃ B G : List ((R n) → R n), B.length = n - 1 ∧ G.length = n ∧
      (∀ b ∈ B, ∃ i j : Fin n, b = ⇑(definition_10_6 i j)) ∧
      (∀ g ∈ G, theorem_10_7_regular g ∧ ∃ i u, g = definition_10_5 i u) ∧
      ∀ᶠ x in 𝓝 a, T x = T a + B.foldr (fun b y => b y) (G.foldl (fun y g => g y) (x - a)) := by
  let F := fun x => T (x + a) - T a
  have u : ContDiffAt ℝ 1 T (0 + a) := by simpa using c
  have b : ContDiffAt ℝ 1 F 0 :=
    (u.comp (f := fun x => x + a) 0 (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const
  have w : HasFDerivAt F (fderiv ℝ T a) 0 := by
    have h := ((u.differentiableAt one_ne_zero).hasFDerivAt.comp 0
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : R n)).add_const a)).sub_const (T a)
    simpa [F,Function.comp_def] using h
  have j : LinearMap.ker (fderiv ℝ T a).toLinearMap = ⊥ := by
    by_contra q
    exact d (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr q)
  have v := LinearMap.ker_eq_bot.mp j
  have h : theorem_10_7_regular F := ⟨by simp [F],b,by
    rw [w.fderiv]
    exact ⟨v,LinearMap.injective_iff_surjective.mp v⟩⟩
  by_cases hn : 0 < n
  · obtain ⟨B,G,e,r,s,t,z⟩ := theorem_10_7_induction hn h
      (Eventually.of_forall fun _ _ i => False.elim (Nat.not_lt_zero _ i))
    refine ⟨B,G,by simpa using e,by simpa using r,s,t,?_⟩
    have q : Tendsto (fun x => x - a) (𝓝 a) (𝓝 0) := by
      simpa using (show Tendsto (fun x : R n => x) (𝓝 a) (𝓝 a) from tendsto_id).sub_const a
    filter_upwards [q.eventually z] with x hx
    rw [← hx]
    simp [F]
  obtain rfl : n = 0 := by omega
  exact ⟨[],[],rfl,rfl,by simp,by simp,Eventually.of_forall fun x => Subsingleton.elim _ _⟩
noncomputable abbrev TranslatedFactorization := @theorem_10_9_translated

theorem theorem_10_9_compose
    (o : IsOpen E) (p : ∀ y ∈ Q '' E, DifferentiableAt ℝ P y) (q : ∀ x ∈ E, DifferentiableAt ℝ Q x)
    (u : (∫ z, f z) = ∫ y in Q '' E, f (P y) * |(fderiv ℝ P y).det|)
    (v : (∫ y in Q '' E, f (P y) * |(fderiv ℝ P y).det|) =
      ∫ x in E, f (P (Q x)) * |(fderiv ℝ P (Q x)).det| * |(fderiv ℝ Q x).det|) :
    (∫ z, f z) = ∫ x in E, f ((P ∘ Q) x) * |(fderiv ℝ (P ∘ Q) x).det| := by
  refine (u.trans v).trans (setIntegral_congr_fun o.measurableSet ?_)
  intro x hx
  dsimp only
  rw [theorem_10_9_chain (p _ (mem_image_of_mem _ hx)) (q x hx),abs_mul,mul_assoc]; rfl
noncomputable abbrev CompositionSubstitution := @theorem_10_9_compose

theorem theorem_10_9_basic (o : IsOpen E) (i j : Fin n) (g : (R n) → ℝ)
    (c : ContDiffOn ℝ 1 (definition_10_5 i g) E)
    (h : InjOn (definition_10_5 i g) E) (a : tsupport f ⊆ definition_10_5 i g '' E) :
    (let T := definition_10_5 i g
     (∫ y, f y) = ∫ x in E, f (T x) * |(fderiv ℝ T x).det|) ∧
    (let B := definition_10_6 i j
     (∫ y, f y) = ∫ x, f (B x) * |(fderiv ℝ B x).det|) := by
  let B := definition_10_6 i j
  refine ⟨theorem_10_9_change o c h a,?_⟩
  simpa only [setIntegral_univ] using theorem_10_9_change (f := f) isOpen_univ
    (B.contDiff.contDiffOn) B.injective.injOn (by simp [image_univ,B.surjective.range_eq])
noncomputable abbrev ElementarySubstitutions := @theorem_10_9_basic

theorem theorem_10_9_local (o : IsOpen E) (c : ContDiffOn ℝ 1 T E)
    (h : InjOn T E) (d : ∀ x ∈ E, (fderiv ℝ T x).det ≠ 0) (y : T '' E) :
    ∃ U, IsOpen U ∧ y.val ∈ U ∧ U ⊆ T '' E ∧
      ∀ f : (R n) → ℝ, tsupport f ⊆ U →
        (∫ z, f z) = ∫ x in E, f (T x) * |(fderiv ℝ T x).det| := by
  obtain ⟨r,p,b⟩ := Metric.isOpen_iff.mp (theorem_10_9_inverse o c h d).1 y.val y.property
  exact ⟨_,Metric.isOpen_ball,Metric.mem_ball_self p,b,fun _ t => theorem_10_9_change o c h (t.trans b)⟩
noncomputable abbrev LocalSubstitution := @theorem_10_9_local

theorem theorem_10_9_pieces (o : IsOpen E) (c : ContDiffOn ℝ 1 T E)
    (h : InjOn T E) (d : ∀ x ∈ E, (fderiv ℝ T x).det ≠ 0)
    (cf : Continuous f) (k : HasCompactSupport f) (a : tsupport f ⊆ T '' E) :
    ∃ (s : ℕ) (g : ℕ → (R n) → ℝ),
      (∀ y, f y = ∑ i ∈ Finset.range s, g i y) ∧
      ∀ i < s, Continuous (g i) ∧ tsupport (g i) ⊆ T '' E ∧
        (∫ z, g i z) = ∫ x in E, g i (T x) * |(fderiv ℝ T x).det| := by
  choose V op m u b using theorem_10_9_local o c h d
  obtain ⟨s,ψ,t,l⟩ := theorem_10_8 k.isCompact op
    (fun y hy => mem_iUnion.mpr ⟨⟨y,a hy⟩,m _⟩)
  obtain ⟨z,w⟩ := theorem_10_8_corollary t l cf Subset.rfl
  refine ⟨s,fun i x => ψ i x * f x,z,?_⟩
  intro i hi
  obtain ⟨C,j,q⟩ := w i hi
  exact ⟨C,q.trans (u j),b j _ q⟩
noncomputable abbrev SubstitutionPieces := @theorem_10_9_pieces

def definition_10_10_extension {k : ℕ} (r : WithTop (WithTop ℕ)) (D : Set (R k)) (Φ : (R k) → R n) : Prop :=
  ∃ (W : Set (R k)) (g : (R k) → R n), IsOpen W ∧ D ⊆ W ∧ ContDiffOn ℝ r g W ∧ EqOn g Φ D
noncomputable abbrev SmoothOnCompactDomain := @definition_10_10_extension

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10

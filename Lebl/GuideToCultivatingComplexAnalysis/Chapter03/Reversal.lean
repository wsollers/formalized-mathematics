import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Chains
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Set
variable {a b : ℝ} {γ : ℝ → ℂ} {U : Set ℂ}

theorem p055_l25 {c d : ℝ} {v : ℝ → ℂ} {u w : ℝ → ℝ} (l : c < d)
    (cu : ContinuousOn u (Icc c d)) (cw : ContinuousOn w (Icc c d))
    (du : ∀ t ∈ Ioo c d, HasDerivAt u (w t) t) (nw : ∀ t ∈ Icc c d, w t ≠ 0)
    (m : MapsTo u (Icc c d) (Icc a b)) (i : MapsTo u (Ioo c d) (Ioo a b))
    (cg : ContinuousOn γ (Icc a b)) (cv : ContinuousOn v (Icc a b))
    (dg : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t) (nv : ∀ t ∈ Icc a b, v t ≠ 0) :
    RegularPath (γ ∘ u) c d := by
  exact .arc l (fun t => w t • v (u t)) (cg.comp cu m) (cw.smul (cv.comp cu m))
    (fun t ht => (dg _ (i ht)).scomp t (du t ht))
    (fun _ t ht => smul_ne_zero (nw t ht) (nv _ (m ht)))
abbrev RegularSmoothSubstitution := @p055_l25

private lemma translatePieces (s : ℝ) (h : Pieces true γ a b) :
    Pieces true (fun t => γ (t+s)) (a-s) (b-s) := by
  induction h with
  | @arc a b l v c k d nz =>
    have m : MapsTo (fun t => t+s) (Icc (a-s) (b-s)) (Icc a b) :=
      fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact .arc (by linarith) (fun t => v (t+s))
      (c.comp (continuous_id.add continuous_const).continuousOn m)
      (k.comp (continuous_id.add continuous_const).continuousOn m)
      (fun t ht => HasDerivAt.comp_add_const t s (d _ ⟨by linarith [ht.1],by linarith [ht.2]⟩))
      (fun e _ ht => nz e _ (m ht))
  | join _ _ i j => exact .join i j

inductive Linked (U : Set ℂ) : ℂ → ℂ → List (ℤ × Track U) → Prop
  | single (p : Track U) : Linked U (p.curve p.start) (p.curve p.stop) [(1,p)]
  | append {x y z : ℂ} {A B : List (ℤ × Track U)} :
      Linked U x y A → Linked U y z B → Linked U x z (A ++ B)

theorem p059_l45 {x z : ℂ} {A : List (ℤ × Track U)} (h : Linked U x z A) :
    ∃ p : Track U, p.curve p.start = x ∧ p.curve p.stop = z ∧ SameChain A [(1,p)] := by
  induction h with
  | single p => exact ⟨p,rfl,rfl,fun _ _ => rfl⟩
  | @append x y z A B _ _ i j =>
    obtain ⟨p,l,r,u⟩ := i
    obtain ⟨q,l',r',v⟩ := j
    let s := q.start-p.stop
    let g := fun t => q.curve (t+s)
    have a : p.stop+s = q.start := by unfold s; ring
    have b : q.stop-s+s = q.stop := sub_add_cancel _ _
    have d : RegularPath g p.stop (q.stop-s) := by
      simpa only [show q.start-s = p.stop by unfold s; ring] using! translatePieces s q.path
    have e : p.curve p.stop = g p.stop := by unfold g; rw [a,l',r]
    obtain ⟨k,K⟩ := exercise_3_1_11 p.path d e
    have m : MapsTo (splice p.curve g p.stop) (Icc p.start (q.stop-s)) U := by
      intro t ht
      unfold splice
      split
      · next w => exact p.inside ⟨ht.1,w⟩
      · next w => exact q.inside ⟨by linarith,by linarith [ht.2]⟩
    let P : Track U := ⟨_,_,_,k,m⟩
    refine ⟨P,by simp [P,splice,(Pieces.lt p.path).le,l],
      by simp [P,splice,(Pieces.lt d).not_ge,g,b,r'],fun f hf => ?_⟩
    have qg : Line g p.stop (q.stop-s) f = q.run f := by
      simp only [g,Line,definition_3_1_3,deriv_comp_add_const]
      simpa only [a,b] using! intervalIntegral.integral_comp_add_right
        (a := p.stop) (b := q.stop-s) (fun t => f (q.curve t)*deriv q.curve t) s
    have H : P.run f = p.run f + q.run f := (K _ (hf.mono m.image_subset)).trans
      (congrArg (_ + ·) qg)
    rw [(p059_l03 A B 1 f).1,u f hf,v f hf]
    simp [Along,p058_l90,H]
abbrev ConcatenateTracks := @p059_l45

private lemma reverseMem {t : ℝ} (h : t ∈ Icc (-b) (-a)) : -t ∈ Icc a b :=
  ⟨le_neg.mpr h.2,neg_le.mpr h.1⟩

private lemma reversePieces (h : Pieces true γ a b) :
    Pieces true (fun t => γ (-t)) (-b) (-a) := by
  induction h with
  | arc l v c k d nz =>
    refine .arc (neg_lt_neg l) (fun t => -v (-t))
      (c.comp continuous_neg.continuousOn (fun _ => reverseMem))
      (k.comp continuous_neg.continuousOn (fun _ => reverseMem)).neg ?_
      (fun e _ ht => neg_ne_zero.mpr (nz e _ (reverseMem ht)))
    intro t ht
    have D := d (-t) ⟨lt_neg.mpr ht.2,neg_lt.mpr ht.1⟩
    simpa [Function.comp_def] using D.scomp t (hasDerivAt_id' t).neg
  | join _ _ i j => exact .join j i

def Track.back (p : Track U) : Track U :=
  ⟨-p.stop,-p.start,fun t => p.curve (-t),reversePieces p.path,
    fun _ ht => p.inside (reverseMem ht)⟩

theorem p060_l44 (p : Track U) (f : ℂ → ℂ) :
    p.back.run f = -p.run f ∧
    ArcIntegral p.back.curve p.back.start p.back.stop f =
      ArcIntegral p.curve p.start p.stop f := by
  have e (g : ℝ → ℂ) : (∫ t in -p.stop..-p.start, g (-t)) = ∫ t in p.start..p.stop, g t := by
    rw [intervalIntegral.integral_comp_neg,neg_neg,neg_neg]
  constructor
  · simp only [Track.back,Track.run,Line,definition_3_1_3,deriv_comp_neg,mul_neg,
      intervalIntegral.integral_neg]
    exact congrArg Neg.neg (e (fun t => f (p.curve t) * deriv p.curve t))
  simp only [Track.back,ArcIntegral,p057_l62,deriv_comp_neg,norm_neg]
  exact e (fun t => f (p.curve t) * ‖deriv p.curve t‖)
abbrev ReverseTrackIntegrals := @p060_l44

theorem p060_l77 (A : List (ℤ × Track U)) :
    ∃ B : List (ℤ × Track U), (∀ w ∈ B, 0 < w.1) ∧ SameChain A B ∧
      ∀ f, UnsignedChain A f = UnsignedChain B f := by
  induction A with
  | nil => exact ⟨[],by simp,fun _ _ => rfl,fun _ => rfl⟩
  | cons w A ih =>
    obtain ⟨B,h,e,g⟩ := ih
    obtain ⟨n,p⟩ := w
    rcases lt_trichotomy n 0 with l|l|l
    · refine ⟨(-n,p.back)::B,by simp only [List.forall_mem_cons]; exact ⟨by simpa using l,h⟩,fun f k => ?_,fun f => ?_⟩
      · have j := e f k
        simp only [Along,p058_l90,List.map_cons,List.sum_cons,Int.cast_neg,
          (p060_l44 p f).1,neg_mul_neg] at j ⊢
        rw [j]
      have j := g f
      simp only [UnsignedChain,definition_3_1_13,List.map_cons,List.sum_cons,
        abs_neg,(p060_l44 p f).2] at j ⊢
      rw [j]
    · subst n
      refine ⟨B,h,fun f k => ?_,fun f => ?_⟩
      · simpa [Along,p058_l90] using e f k
      simpa [UnsignedChain,definition_3_1_13] using g f
    refine ⟨(n,p)::B,by simp only [List.forall_mem_cons]; exact ⟨by simpa using l,h⟩,fun f k => ?_,fun f => ?_⟩
    · exact congrArg ((n:ℂ)*p.run f + ·) (e f k)
    exact congrArg ((↑|n| : ℂ)*ArcIntegral p.curve p.start p.stop f + ·) (g f)
abbrev PositiveRepresentative := @p060_l77

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03

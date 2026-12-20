import Lebl.BasicAnalysis2.Chapter09.Reparametrization
import Lebl.BasicAnalysis2.Chapter08.Charts

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Filter Chapter08 Lebl.BasicAnalysis1.Chapter05
open scoped Topology
variable {n : ℕ} {a b c d : ℝ} {γ v : ℝ → E n}

def chord (p q : E n) (t : ℝ) := (1-t) • p+t • q

theorem chordD (p q : E n) (t : ℝ) : HasDerivAt (chord p q) (q-p) t := by
  convert! (((hasDerivAt_id' t).const_sub 1).smul_const p).add
    ((hasDerivAt_id' t).smul_const q) using 1
  simp; abel

theorem chordRegular {p q : E n} (e : p ≠ q) : Regular (chord p q) 0 1 :=
  ⟨zero_lt_one,fun _ => q-p,⟨fun t _ => (chordD p q t).hasDerivWithinAt,
    continuousOn_const⟩,fun _ _ => sub_ne_zero.mpr e.symm⟩

theorem example_9_2_18 (p q : E n) : Trace (chord p q) 0 1 = segment ℝ p q ∧
    (∀ t, HasDerivAt (chord p q) (q-p) t) ∧ length (chord p q) 0 1 = dist q p := by
  refine ⟨(segment_eq_image ..).symm,chordD p q,?_⟩
  rw [p079_l99 (v := fun _ => q-p) zero_le_one
    ⟨fun t _ => (chordD p q t).hasDerivWithinAt,continuousOn_const⟩,
    (example_5_1_11 zero_le_one _).2,dist_eq_norm]
  ring
abbrev SegmentLength := @example_9_2_18 -- 80:20-39 A straight segment has constant displacement velocity and Euclidean length, also when stationary.

def clock (a b t : ℝ) := (1-t)*a+t*b
theorem clockChange (p : a < b) : SmoothChange (clock a b) 0 1 a b ∧
    Preserves (clock a b) 0 1 ∧ Velocity (clock a b) (fun _ => b-a) 0 1 := by
  have v : Velocity (clock a b) (fun _ => b-a) 0 1 := by
    refine ⟨fun t _ => ?_,continuousOn_const⟩
    apply HasDerivAt.hasDerivWithinAt
    convert! (((hasDerivAt_id' t).const_sub 1).mul_const a).add
      ((hasDerivAt_id' t).mul_const b) using 1; ring
  have i : Preserves (clock a b) 0 1 := by
    intro x _ y _ h
    unfold clock; nlinarith [mul_pos (sub_pos.mpr p) (sub_pos.mpr h)]
  have e : clock a b '' Icc 0 1 = Icc a b := by
    rw [ContinuousOn.image_Icc_of_monotoneOn zero_le_one
      (show ContinuousOn (clock a b) (Icc 0 1) by unfold clock; fun_prop) i.monotoneOn]
    simp [clock]
  exact ⟨⟨⟨zero_lt_one,_,v,fun _ _ => sub_ne_zero.mpr p.ne'⟩,
    ⟨fun _ h => e ▸ mem_image_of_mem _ h,i.injOn,e.symm.subset⟩⟩,i,v⟩

theorem example_9_2_4 {f g : ℝ → ℝ} (p : a < b) (j : COne f g a b) :
    let G := fun t => plane t (f t)
    Regular G a b ∧ Velocity G (fun t => plane 1 (g t)) a b ∧
    Regular (G ∘ clock a b) 0 1 ∧
    Velocity (G ∘ clock a b) (fun t => (b-a) • plane 1 (g (clock a b t))) 0 1 ∧
    Trace (G ∘ clock a b) 0 1 = Trace G a b ∧
    Trace G a b = {z : E 2 | z 0 ∈ Icc a b ∧ f (z 0) = z 1} := by
  intro G
  have u : Velocity G (fun t => plane 1 (g t)) a b := by
    rw [p071_l19]
    intro i; fin_cases i
    · exact ⟨fun t _ => (hasDerivAt_id' t).hasDerivWithinAt,continuousOn_const⟩
    exact j
  have z (t : ℝ) : plane 1 (g t) ≠ 0 := fun e => by
    have := congrArg (fun w : E 2 => w 0) e; norm_num [plane] at this
  obtain ⟨⟨r,m⟩,_,d⟩ := clockChange p
  have k := velocityComp u d m.mapsTo
  refine ⟨⟨p,_,u,fun t _ => z t⟩,u,⟨zero_lt_one,_,k,fun t _ =>
    smul_ne_zero (sub_ne_zero.mpr p.ne') (z _)⟩,k,
    p073_l35 ⟨r.pieces,m⟩ G,?_⟩
  ext w
  constructor
  · rintro ⟨t,ht,rfl⟩; exact ⟨ht,rfl⟩
  rintro ⟨i,e⟩
  exact ⟨w 0,i,by unfold G; rw [e,planeEta]⟩
abbrev GraphAndAffineClock := @example_9_2_4 -- 73:6-25 A graph and its unit-interval traversal are regular, with explicitly rescaled velocities and identical traces.

theorem exercise_9_2_9 (p : Regular γ a b) :
    ∃ ε > 0, ∃ β w : ℝ → E n, EqOn β γ (Icc a b) ∧ Continuous w ∧
      (∀ t, HasDerivAt β (w t) t) ∧ ∀ t ∈ Ioo (a-ε) (b+ε), w t ≠ 0 := by
  obtain ⟨e,v,⟨j,c⟩,z⟩ := p
  let L := fun (r t : ℝ) => γ r + (t-r) • v r
  let β := fun t => if t < a then L a t else if b < t then L b t else γ t
  let w := fun t => v (projIcc a b e.le t)
  have C : Continuous w := c.restrict.comp continuous_projIcc
  have D (r t) : HasDerivAt (L r) (v r) t := by
    simpa [L] using (((hasDerivAt_id' t).sub_const r).smul_const (v r)).const_add (γ r)
  have l : EqOn β (L a) (Iic a) := by
    intro t ht; rcases (show t ≤ a from ht).eq_or_lt with h|h
    · subst t; simp [β,L,e.not_gt]
    simp [β,h]
  have r : EqOn β (L b) (Ici b) := by
    intro t ht; rcases (show b ≤ t from ht).eq_or_lt with h|h
    · subst t; simp [β,L,e.not_gt]
    simp [β,h,(e.trans h).not_gt]
  have m : EqOn β γ (Icc a b) := fun t ht => by simp [β,ht.1.not_gt,ht.2.not_gt]
  refine ⟨1,zero_lt_one,β,w,m,C,fun t => ?_,fun _ _ => z _ (Subtype.property _)⟩
  have M (s) (hs : s ∈ Icc a b) := (j s hs).congr_of_mem (fun _ u => m u) hs
  rcases lt_trichotomy t a with i|ha'|i
  · have f : w t = v a := by simp [w,projIcc_of_le_left _ i.le]
    rw [f]
    exact (D a t).congr_of_eventuallyEq (eventually_of_mem (ge_mem_nhds i) fun _ h => l h)
  · subst t
    have ha := left_mem_Icc.mpr e.le
    have H := ((D a a).hasDerivWithinAt.congr_of_mem (fun _ u => l u)
      (self_mem_Iic)).union (M a ha)
    simpa [w,projIcc_of_mem _ ha] using H.hasDerivAt
      (mem_of_superset (ge_mem_nhds e) (by intro t ht; exact (le_total t a).imp id fun h => ⟨h,ht⟩))
  rcases lt_trichotomy t b with u|hb'|u
  · have ht := show t ∈ Icc a b from ⟨i.le,u.le⟩
    simpa [w,projIcc_of_mem _ ht] using (M _ ht).hasDerivAt (Icc_mem_nhds i u)
  · subst t
    have hb := right_mem_Icc.mpr e.le
    have H := (M b hb).union ((D b b).hasDerivWithinAt.congr_of_mem
      (fun _ u => r u) self_mem_Ici)
    simpa [w,projIcc_of_mem _ hb] using H.hasDerivAt
      (mem_of_superset (le_mem_nhds e) (by intro t ht; exact (le_total t b).imp (fun h => ⟨ht,h⟩) id))
  · have f : w t = v b := by simp [w,projIcc_of_right_le _ u.le]
    rw [f]
    exact (D b t).congr_of_eventuallyEq (eventually_of_mem (le_mem_nhds u) fun _ h => r h)
abbrev ExtendByEndpointTangents := @exercise_9_2_9 -- 81:32-34 Continue by tangent rays; the projected velocity is continuous and remains nonzero.

def p080_l40 (γ : ℝ → E n) (r : ℝ) :=
  Pieces γ 0 r ∧ SimplePath γ 0 r ∧ ∀ t ∈ Icc 0 r, length γ 0 t = t
abbrev ArcClock := @p080_l40 -- 80:40-43 A simple piecewise path is timed by arc length when every initial length equals elapsed time.

theorem p080_l44 {r : ℝ} (k : ArcClock γ r) (l : 0 ≤ a) (p : a < b) (u : b ≤ r)
    (j : Velocity γ v a b) : ∀ t ∈ Icc a b, ‖v t‖ = 1 := by
  have e : EqOn (area (fun t => ‖v t‖) a) (fun x => x-a) (Icc a b) := by
    intro x hx
    have s := Icc_subset_Icc (le_refl a) hx.2
    have q := p079_l99 hx.1 (show Velocity γ v a x from
      ⟨fun _ h => (j.1 _ (s h)).mono s,j.2.mono s⟩)
    have i := p074_l73 k.1 (alongOn (continuousOn_const (s := (univ : Set (E n))) (c := (1:ℝ))))
      (fun _ _ => mem_univ _)
    have A := show a ∈ Icc 0 r from ⟨l,p.le.trans u⟩
    have X := show x ∈ Icc 0 r from ⟨l.trans hx.1,hx.2.trans u⟩
    have h : length γ 0 x = length γ 0 a+length γ a x :=
      exercise_5_2_8 i (left_mem_Icc.mpr k.1.1.le) A X
    rw [k.2.2 x X,k.2.2 a A,q] at h; linarith
  intro t ht
  have d := exercise_5_3_4 j.2.norm (left_mem_Icc.mpr p.le) t ht
  have b := ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt.congr_of_mem
    (fun _ h => e h) ht
  exact (d.derivWithin (uniqueDiffOn_Icc p t ht)).symm.trans
    (b.derivWithin (uniqueDiffOn_Icc p t ht))
abbrev UnitSpeedOnEachPiece := @p080_l44 -- 80:44-72 Subtract accumulated lengths on each regular piece and differentiate relatively, including both endpoint velocities.

theorem p080_l74 {r : ℝ} (k : ArcClock γ r) {f : E n → ℝ}
    (w : ContinuousOn f (Trace γ 0 r)) : Along f γ 0 r = area (f ∘ γ) 0 r := by
  have c := w.comp (exercise_9_2_1 k.1) (mapsTo_image _ _)
  refine k.1.induct (P := fun x y => Along f γ x y = area (f ∘ γ) x y) ?_ ?_
  · intro x y z l i j u h g
    have s := Icc_subset_Icc l u
    have p := k.1.restrict l (i.trans j) u
    have e := p075_l06 p (alongOn w) (fun t ht => ⟨t,s ht,rfl⟩) ⟨i.le,j.le⟩
    exact e.trans ((congrArg₂ (· + ·) h g).trans
      ((proposition_5_2_2 i.le j.le).2 (lemma_5_2_7 (i.trans j).le (c.mono s))).symm)
  rintro x y l u ⟨p,v,j,_⟩
  have s := Icc_subset_Icc l u
  have q := alongOn w γ v x y (fun t ht => ⟨t,s ht,rfl⟩) j
  exact (p077_l53 p.le j q).2.trans (p188_l43 (lemma_5_2_7 p.le (c.mono s))
    (fun t ht => by simp [density,p080_l44 k l p u j t ht])).2
abbrev IntegrateAtUnitSpeed := @p080_l74 -- 80:73-79 At unit speed the speed factor disappears even with finitely many breaks.

end Lebl.BasicAnalysis2.Chapter09

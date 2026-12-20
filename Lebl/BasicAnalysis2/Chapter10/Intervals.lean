import Lebl.BasicAnalysis2.Chapter10.StripEnvelopes
import Lebl.BasicAnalysis1.Chapter05.Continuity

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set MeasureTheory Lebl.BasicAnalysis1
open Lebl.BasicAnalysis1.Chapter05 (Part RI area)
open scoped Classical

variable {a b u v : ℝ} {P : Grid (Fin 1)}

private def knot (P : Grid (Fin 1)) (a b t : ℝ) :=
  t = a ∨ t = b ∨ (0,t) ∈ P

private lemma lineCell (l : a ≤ u) (h : v ≤ b) (m : knot P a b u) (n : knot P a b v)
    (w : ∀ i : ↥P, ¬(u < i.val.2 ∧ i.val.2 < v)) {x : Line} (hx : x 0 ∈ Ioo u v) :
    cell (segmentBox a b) P x = segmentBox u v := by
  ext y
  rw [segmentMem]
  constructor
  · rintro ⟨k,q⟩
    obtain ⟨s,t⟩ := segmentMem.mp k
    constructor
    · rcases m with rfl|rfl|r
      · exact s
      · linarith [hx.1,hx.2]
      simpa [half,code,left,hx.1.not_ge] using q ⟨(0,u),r⟩
    rcases n with rfl|rfl|r
    · linarith [hx.1,hx.2]
    · exact t
    simpa [half,code,left,hx.2.le] using q ⟨(0,v),r⟩
  intro k
  refine ⟨segmentMem.mpr ⟨l.trans k.1,k.2.trans h⟩,fun i => ?_⟩
  have e : i.val.1 = 0 := Subsingleton.elim _ _
  have z := w i
  simp only [half,code,left,decide_eq_true_eq,e]
  split <;> grind [mem_Ioo,mem_Icc]

private lemma scalarSum (f : ℝ → ℝ) (A : Set ℝ → ℝ) (p : Part u v)
    (l : a ≤ u) (h : v ≤ b) (m : ∀ t ∈ p.knots, knot P a b t)
    (w : ∀ i : ↥P, p.avoids i.val.2) :
    (∫ x in segmentBox u v, step (segmentBox a b) P (fun z => f (z 0)) A x) =
      p.sum (fun s t => A (f '' Icc s t)) := by
  let F := step (segmentBox a b) P (fun z => f (z 0)) A
  have J := (sumStep (s := segmentBox a b) isCompact_Icc P (fun z => f (z 0)) A).1
  induction p with
  | point x => simp [segmentBox,Part.sum]
  | @cell x y e =>
    have left := m x (by rw [Part.cell_knots]; simp)
    have right := m y (by rw [Part.cell_knots]; simp)
    have im : (fun z : Line => f (z 0)) '' segmentBox x y = f '' Icc x y := by
      ext r
      exact ⟨fun ⟨z,hz,q⟩ => ⟨z 0,segmentMem.mp hz,q⟩,
        fun ⟨z,hz,q⟩ => ⟨fun _ => z,segmentMem.mpr hz,q⟩⟩
    have z : (∫ t in segmentBox x y, F t) = ∫ _t in segmentBox x y, A (f '' Icc x y) := by
      apply setIntegral_congr_ae measurableSet_Icc
      filter_upwards [Measure.ae_eval_ne (fun _ : Fin 1 => volume) 0 x,
        Measure.ae_eval_ne (fun _ : Fin 1 => volume) 0 y] with t a₁ a₂ ht
      obtain ⟨r,s⟩ := segmentMem.mp ht
      have u := lineCell l h left right (fun i => w i) (x := t)
        ⟨lt_of_le_of_ne r a₁.symm,lt_of_le_of_ne s a₂⟩
      unfold F step
      rw [u,im]
    rw [z,setIntegral_const,smul_eq_mul,volumeLine e.le,mul_comm]
    rfl
  | @join x y z p q ih jh =>
    have l₁ : segmentBox x y ⊆ segmentBox a b := fun _ ht =>
      segmentMem.mpr (Icc_subset_Icc l (q.le.trans h) (segmentMem.mp ht))
    have l₂ : segmentBox y z ⊆ segmentBox a b := fun _ ht =>
      segmentMem.mpr (Icc_subset_Icc (l.trans p.le) h (segmentMem.mp ht))
    have s : segmentBox x z = segmentBox x y ∪ segmentBox y z := by
      ext1 t
      rw [mem_union,segmentMem,segmentMem,segmentMem]; simp only [mem_Icc]
      constructor
      · rintro ⟨a,b⟩; rcases le_total (t 0) y with c|c
        · exact Or.inl ⟨a,c⟩
        exact Or.inr ⟨c,b⟩
      rintro (⟨a,b⟩|⟨a,b⟩)
      · exact ⟨a,b.trans q.le⟩
      exact ⟨p.le.trans a,b⟩
    have u : AEDisjoint volume (segmentBox x y) (segmentBox y z) :=
      measure_mono_null (fun _ ht => le_antisymm (segmentMem.mp ht.1).2 (segmentMem.mp ht.2).1)
        (Measure.pi_hyperplane (fun _ : Fin 1 => (volume : Measure ℝ)) 0 y)
    rw [s,setIntegral_union₀ u measurableSet_Icc.nullMeasurableSet (J.mono_set l₁) (J.mono_set l₂)]
    rw [Part.join_knots] at m
    exact congrArg₂ (· + ·) (ih l (q.le.trans h) (fun _ k => m _ (.inl k)) (fun i => (w i).1))
      (jh (l.trans p.le) h (fun _ k => m _ (.inr k)) (fun i => (w i).2))
where
  volumeLine {x y : ℝ} (e : x ≤ y) : volume.real (segmentBox x y) = y-x := by
    rw [(volumes (show (fun _ : Fin 1 => x) ≤ (fun _ => y) from fun _ => e)).1]
    simp [BoxVolume,p091_l17]

private lemma scalarRange (h : a ≤ b) (f : ℝ → ℝ) (A : Set ℝ → ℝ) :
    range (fun P => DarbouxSum (segmentBox a b) P (fun z => f (z 0)) A) =
    range (fun p : Part a b => p.sum (fun s t => A (f '' Icc s t))) := by
  have eq (p : Part a b) (P : Grid (Fin 1)) (m : ∀ t ∈ p.knots, knot P a b t)
      (w : ∀ i : ↥P, p.avoids i.val.2) :
      DarbouxSum (segmentBox a b) P (fun z => f (z 0)) A =
        p.sum (fun s t => A (f '' Icc s t)) :=
    (sumStep isCompact_Icc _ _ _).2.symm.trans (scalarSum f A p le_rfl le_rfl m w)
  ext r
  constructor
  · rintro ⟨P,rfl⟩
    let S := Prod.snd '' (P : Set (Fin 1 × ℝ)) ∩ Icc a b
    obtain ⟨p,z⟩ := (Chapter05.single h).addKnots S
      (((P.finite_toSet).image Prod.snd).inter_of_left _) inter_subset_right
    refine ⟨p,(eq p P ?_ ?_).symm⟩
    · intro t ht
      rw [z] at ht
      rcases ht with k|⟨⟨⟨i,t⟩,v,rfl⟩,_⟩
      · unfold Chapter05.single at k
        split at k
        · rename_i e; subst b; exact Or.inl (le_antisymm k.1.2 k.1.1)
        rw [Part.cell_knots] at k
        exact k.imp_right Or.inl
      fin_cases i; exact Or.inr (Or.inr v)
    intro i
    by_cases e : i.val.2 ∈ Icc a b
    · have k : i.val.2 ∈ p.knots := by rw [z]; exact .inr ⟨mem_image_of_mem _ i.property,e⟩
      exact k.2
    exact p.outside _ (by simp only [mem_Icc] at e; grind)
  rintro ⟨p,rfl⟩
  let P := p.finite.toFinset.image (fun t => ((0:Fin 1),t))
  refine ⟨P,eq p P (fun t ht => Or.inr (Or.inr (by simp [P,ht]))) ?_⟩
  intro i
  obtain ⟨t,k,w⟩ := Finset.mem_image.mp i.property
  rw [← w]
  exact (show t ∈ p.knots by simpa using k).2

theorem p091_l07 (h : a ≤ b) (f : ℝ → ℝ) :
    lower (segmentBox a b) (fun z => f (z 0)) = Chapter05.lower f a b ∧
    upper (segmentBox a b) (fun z => f (z 0)) = Chapter05.upper f a b ∧
    (Riemann (segmentBox a b) (fun z => f (z 0)) ↔ RI f a b) ∧
    RInt (segmentBox a b) (fun z => f (z 0)) = area f a b := by
  have l := congrArg sSup (scalarRange h f sInf)
  have u := congrArg sInf (scalarRange h f sSup)
  refine ⟨l,u,⟨fun r => ?_,fun r => ?_⟩,l.trans (Chapter05.area_of_le h).symm⟩
  · obtain ⟨C,_,v⟩ := r.2.1
    exact ⟨h,⟨-C,C,fun x hx => abs_le.mp (v (fun _ => x) (segmentMem.mpr hx))⟩,
      l.symm.trans (r.2.2.trans u)⟩
  obtain ⟨m,M,v⟩ := r.2.1
  exact ⟨isCompact_Icc,boundedRange (m := m) (M := M) (fun _ hx => v _ (segmentMem.mp hx)),
    l.trans (r.2.2.trans u.symm)⟩
abbrev OneAxisDarboux := @p091_l07 -- 91:6-10 On one axis both ranges of grid sums equal the corresponding Volume I partition ranges, including the point interval. Hence both envelopes, integrability and the ordered integral agree.

end Lebl.BasicAnalysis2.Chapter10

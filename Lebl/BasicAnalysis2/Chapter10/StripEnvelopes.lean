import Lebl.BasicAnalysis2.Chapter10.ProductGrid
import Lebl.BasicAnalysis2.Chapter10.OpenChange

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set MeasureTheory Filter Function
open scoped Classical

abbrev segmentBox (a b : ℝ) := Icc (fun _ : Fin 1 => a) (fun _ => b)
lemma segmentMem {a b : ℝ} {x : Line} : x ∈ segmentBox a b ↔ x 0 ∈ Icc a b :=
  ⟨fun h => ⟨h.1 0,h.2 0⟩,fun h =>
    ⟨fun i => by fin_cases i; exact h.1,fun i => by fin_cases i; exact h.2⟩⟩

lemma trimSums {a b : ℝ} {s : Set Line} (c : IsCompact s) (k : segmentBox a b ⊆ s)
    {f : Line → ℝ} (z : ∀ x, x 0 ∉ Ioo a b → f x = 0)
    (P : Grid (Fin 1)) (A : Set ℝ → ℝ) (h : A {0} = 0) :
    let Q := insert (0,a) (insert (0,b) P)
    DarbouxSum s Q f A = DarbouxSum (segmentBox a b) Q f A := by
  intro Q
  let l : ↥Q := ⟨(0,a),by simp [Q]⟩
  let r : ↥Q := ⟨(0,b),by simp [Q]⟩
  rw [← (sumStep c Q f A).2,← (sumStep isCompact_Icc Q f A).2]
  have outsideCell (x) (hx : x ∈ s \ segmentBox a b) : step s Q f A x = 0 := by
    have u : f '' cell s Q x = {0} := by
      have zero (y) (hy : y ∈ cell s Q x) : f y = 0 := by
        apply z
        intro w
        have v := hy.2 l
        have p := hy.2 r
        have t := hx.2
        rw [segmentMem,mem_Icc] at t
        simp [half,code,left,l,r] at v p
        split_ifs at v p <;> exfalso <;> exact t ⟨by linarith [w.1,w.2],by linarith [w.1,w.2]⟩
      exact Subset.antisymm (by rintro _ ⟨y,hy,rfl⟩; exact zero y hy)
        (singleton_subset_iff.mpr ⟨x,inCell Q hx.1,zero _ (inCell Q hx.1)⟩)
    exact (congrArg A u).trans h
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero c.measurableSet k outsideCell]
  apply setIntegral_congr_ae measurableSet_Icc
  filter_upwards [walls Q] with x hx u
  have v := segmentMem.mp u
  have ne : x 0 ≠ a := hx l
  have w : cell s Q x = cell (segmentBox a b) Q x := by
    refine Subset.antisymm (fun y hy => ⟨segmentMem.mpr ?_,hy.2⟩) (fun _ hy => ⟨k hy.1,hy.2⟩)
    have l' : a < x 0 := lt_of_le_of_ne v.1 ne.symm
    exact ⟨by simpa [half,code,left,l,l'.not_ge] using hy.2 l,
      by simpa [half,code,left,r,v.2] using hy.2 r⟩
  exact congrArg (fun t => A (f '' t)) w

lemma trimEnvelopes {a b : ℝ} {s : Set Line} (c : IsCompact s) (k : segmentBox a b ⊆ s)
    {f : Line → ℝ} (u : Limited s f) (z : ∀ x, x 0 ∉ Ioo a b → f x = 0) :
    lower s f = lower (segmentBox a b) f ∧ upper s f = upper (segmentBox a b) f := by
  let Q := fun P : Grid (Fin 1) => insert (0,a) (insert (0,b) P)
  have v (P) : Refines P (Q P) := fun i hi => by simp [Q,hi]
  have w (P) := proposition_10_1_5 c u (v P)
  have m (P) := proposition_10_1_5 isCompact_Icc (u.mono k) (v P)
  have l (P) : L s f (Q P) = L (segmentBox a b) f (Q P) := trimSums c k z P sInf (by simp)
  have r (P) : U s f (Q P) = U (segmentBox a b) f (Q P) := trimSums c k z P sSup (by simp)
  have hs (P) := bracket c u (Q P)
  have ht (P) := bracket isCompact_Icc (u.mono k) (Q P)
  refine ⟨le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
  · exact csSup_le (range_nonempty _) (forall_mem_range.mpr fun P =>
      (w P).1.trans ((l P).le.trans (ht P).1))
  · exact csSup_le (range_nonempty _) (forall_mem_range.mpr fun P =>
      (m P).1.trans ((l P).ge.trans (hs P).1))
  · exact le_csInf (range_nonempty _) (forall_mem_range.mpr fun P =>
      (hs P).2.2.trans ((r P).le.trans (m P).2))
  exact le_csInf (range_nonempty _) (forall_mem_range.mpr fun P =>
    (ht P).2.2.trans ((r P).ge.trans (w P).2))

def slab {ι : Type} (D : Set (X ι)) (f g : X ι → ℝ) :=
  {z : X (ι ⊕ Fin 1) |
    let x := fun i => z (.inl i)
    x ∈ D ∧ z (.inr 0) ∈ Ioo (f x) (g x)}

theorem p126_l05 {ι : Type} [Fintype ι] {a b : X ι} {D : Set (X ι)}
    (sub : D ⊆ Icc a b) {f g : X ι → ℝ} (c : ContinuousOn f (Icc a b))
    (d : ContinuousOn g (Icc a b)) {φ : X (ι ⊕ Fin 1) → ℝ} (h : OnRegion (slab D f g) φ) :
    let F := fun (x : X ι) (y : Line) => (slab D f g).indicator φ (Sum.elim x y)
    let T := fun x => segmentBox (f x) (g x)
    let L₁ := fun x => lower (T x) (F x)
    let U₁ := fun x => upper (T x) (F x)
    Riemann (Icc a b) L₁ ∧ Riemann (Icc a b) U₁ ∧
      RInt (Icc a b) L₁ = RegionInt (slab D f g) φ ∧
      RInt (Icc a b) U₁ = RegionInt (slab D f g) φ := by
  intro F T L₁ U₁
  obtain ⟨C,p⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  obtain ⟨M,q⟩ := isCompact_Icc.exists_bound_of_continuousOn d
  let R := Icc a b
  let V := segmentBox (-C) M
  let l : X (ι ⊕ Fin 1) := Sum.elim a (fun _ => -C)
  let r : X (ι ⊕ Fin 1) := Sum.elim b (fun _ => M)
  have eq : crossBox R V = Icc l r := by
    ext z; constructor
    · rintro ⟨⟨u,v⟩,w,k⟩
      exact ⟨fun i => Sum.rec u w i,fun i => Sum.rec v k i⟩
    intro u
    exact ⟨⟨fun i => u.1 (.inl i),fun i => u.2 (.inl i)⟩,
      fun i => u.1 (.inr i),fun i => u.2 (.inr i)⟩
  have bound (x) (hx : x ∈ R) : T x ⊆ V := by
    intro y hy
    obtain ⟨w,t⟩ := segmentMem.mp hy
    exact segmentMem.mpr ⟨(abs_le.mp (show |f x| ≤ C by simpa using p _ hx)).1.trans w,
      t.trans (abs_le.mp (show |g x| ≤ M by simpa using q _ hx)).2⟩
  have enclosure : slab D f g ⊆ Icc l r := by
    rw [← eq]
    intro y hy
    have z : (axes _ _ y).1 ∈ R := sub hy.1
    exact ⟨z,bound _ z (segmentMem.mpr (Ioo_subset_Icc_self hy.2))⟩
  have w : flatten F = (slab D f g).indicator φ := by
    funext y
    exact congrArg ((slab D f g).indicator φ)
      (show Sum.elim (axes _ _ y).1 (axes _ _ y).2 = y by ext i; cases i <;> rfl)
  have v : Joint R V F (RegionInt (slab D f g) φ) := by
    apply (p104_l29 isCompact_Icc isCompact_Icc).mpr
    rw [w,eq]
    exact ⟨(p125_l10 h enclosure).1,(p125_l10 h enclosure).2.symm⟩
  have trim (x) (hx : x ∈ R) : lower V (F x) = L₁ x ∧ upper V (F x) = U₁ x :=
    trimEnvelopes isCompact_Icc (bound x hx) (sliceBd v.2.2.1 hx)
      (fun _ hy => indicator_of_notMem (fun u => hy u.2) _)
  have le (x) (hx : x ∈ R) := (bracket v.2.1 (sliceBd v.2.2.1 hx) ∅).2.1
  have a₁ := iterate (g := L₁) v fun x hx => ⟨(trim x hx).1.le,(trim x hx).1.ge.trans (le x hx)⟩
  have a₂ := iterate (g := U₁) v fun x hx => ⟨(le x hx).trans (trim x hx).2.le,(trim x hx).2.ge⟩
  exact ⟨a₁.1,a₂.1,a₁.2,a₂.2⟩
abbrev SlabDarbouxEnvelopes := @p126_l05 -- 126:3-6 In arbitrary base dimension the two inner envelopes of a properly integrable slab have equal Riemann integrals on the enclosing base box.

abbrev splitPlane := X (Fin 1 ⊕ Fin 1)
def splitStrip (a b : ℝ) (f g : ℝ → ℝ) :=
  slab {x : Line | x 0 ∈ Ioo a b} (fun x => f (x 0)) (fun x => g (x 0))

theorem p126_l26 {a b : ℝ} {f g : ℝ → ℝ} (c : ContinuousOn f (Icc a b))
    (d : ContinuousOn g (Icc a b)) {φ : splitPlane → ℝ} (h : OnRegion (splitStrip a b f g) φ) :
    let F := fun x y : Line => (splitStrip a b f g).indicator φ (Sum.elim x y)
    let T := fun x : Line => segmentBox (f (x 0)) (g (x 0))
    let L₁ := fun x => lower (T x) (F x)
    let U₁ := fun x => upper (T x) (F x)
    Riemann (segmentBox a b) L₁ ∧ Riemann (segmentBox a b) U₁ ∧
      RInt (segmentBox a b) L₁ = RegionInt (splitStrip a b f g) φ ∧
      RInt (segmentBox a b) U₁ = RegionInt (splitStrip a b f g) φ := by
  have sub : {x : Line | x 0 ∈ Ioo a b} ⊆ segmentBox a b :=
    fun _ hx => segmentMem.mpr (Ioo_subset_Icc_self hx)
  have m : MapsTo (fun x : Line => x 0) (segmentBox a b) (Icc a b) :=
    fun _ hx => segmentMem.mp hx
  exact p126_l05 sub (c.comp (continuous_apply 0).continuousOn m)
    (d.comp (continuous_apply 0).continuousOn m) h
abbrev StripDarbouxEnvelopes := @p126_l26 -- 126:26-27 For a Riemann integrable strip integrand both variable-limit Darboux envelopes give the proper outer value. Cutting at both graph heights justifies trimming the zero extension.

end Lebl.BasicAnalysis2.Chapter10

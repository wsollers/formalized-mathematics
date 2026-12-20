import Lebl.BasicAnalysis2.Chapter10.Calculations

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set Function MeasureTheory
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s : Set (X ι)} {t : Set (X κ)}
  {f : X ι → X κ → ℝ} {v : ℝ}

def lCut (w : ι × ℝ) : (ι ⊕ κ) × ℝ := (.inl w.1,w.2)
def rCut (w : κ × ℝ) : (ι ⊕ κ) × ℝ := (.inr w.1,w.2)
def lg (P : Grid (ι ⊕ κ)) := P.preimage lCut (by
  rintro ⟨i,x⟩ _ ⟨j,y⟩ _ h; simpa [lCut] using h)
def rg (P : Grid (ι ⊕ κ)) := P.preimage rCut (by
  rintro ⟨i,x⟩ _ ⟨j,y⟩ _ h; simpa [rCut] using h)

lemma combineGrids (P : Grid ι) (Q : Grid κ) :
    ∃ R : Grid (ι ⊕ κ), lg R = P ∧ rg R = Q := by
  refine ⟨P.image lCut ∪ Q.image rCut,?_,?_⟩
  · ext ⟨i,x⟩
    simp [lg,Finset.mem_preimage,lCut,rCut,Finset.mem_image,Prod.exists]
  ext ⟨i,x⟩
  simp [rg,Finset.mem_preimage,lCut,rCut,Finset.mem_image,Prod.exists]

def splitCode (P : Grid (ι ⊕ κ)) : Code P ≃ Code (lg P) × Code (rg P) where
  toFun d := (fun w => d ⟨lCut w,Finset.mem_preimage.mp w.property⟩,
    fun w => d ⟨rCut w,Finset.mem_preimage.mp w.property⟩)
  invFun p := fun w => match w with
    | ⟨(.inl i,x),h⟩ => p.1 ⟨(i,x),Finset.mem_preimage.mpr h⟩
    | ⟨(.inr j,x),h⟩ => p.2 ⟨(j,x),Finset.mem_preimage.mpr h⟩
  left_inv d := by funext w; rcases w with ⟨⟨_|_,_⟩,_⟩ <;> rfl
  right_inv p := by ext w <;> rfl

lemma splitBlock (s : Set (X ι)) (t : Set (X κ)) (P : Grid (ι ⊕ κ)) (d : Code P) :
    Block (crossBox s t) P d = axes ι κ ⁻¹'
      (Block s (lg P) (splitCode P d).1 ×ˢ Block t (rg P) (splitCode P d).2) := by
  ext x; constructor
  · rintro ⟨⟨hs,ht⟩,h⟩
    exact ⟨⟨hs,fun w => h ⟨lCut w,Finset.mem_preimage.mp w.property⟩⟩,
      ⟨ht,fun w => h ⟨rCut w,Finset.mem_preimage.mp w.property⟩⟩⟩
  rintro ⟨⟨hs,u⟩,⟨ht,w⟩⟩
  refine ⟨⟨hs,ht⟩,?_⟩
  rintro ⟨⟨i|j,x⟩,h⟩
  · exact u ⟨(i,x),Finset.mem_preimage.mpr h⟩
  exact w ⟨(j,x),Finset.mem_preimage.mpr h⟩

abbrev flatten (f : X ι → X κ → ℝ) := uncurry f ∘ axes ι κ

theorem p105_l14 (s : Set (X ι)) (ht : IsCompact t) (f : X ι → X κ → ℝ)
    (A : Set ℝ → ℝ) (P : Grid (ι ⊕ κ)) :
    DarbouxSum (crossBox s t) P (flatten f) A = ProductSum s t f A (lg P) (rg P) := by
  unfold DarbouxSum p092_l22 ProductSum p105_l03
  rw [← Fintype.sum_prod_type']
  letI : DecidableEq (ι ⊕ κ) := Classical.typeDecidableEq _
  refine Fintype.sum_equiv (splitCode P)
    (fun d => A (flatten f '' Block (crossBox s t) P d) * volume.real (Block (crossBox s t) P d))
    (fun x => A (uncurry f '' (Block s (lg P) x.1 ×ˢ Block t (rg P) x.2)) *
      volume.real (Block t (rg P) x.2) * volume.real (Block s (lg P) x.1)) ?_
  intro d
  rw [splitBlock,flatten,image_comp, image_preimage_eq _ (axes ι κ).surjective]
  have m : MeasurePreserving (axes ι κ) := volume_measurePreserving_sumPiEquivProdPi _
  have e (S : Set (X ι × X κ)) : volume.real (axes ι κ ⁻¹' S) = volume.real S :=
    congrArg ENNReal.toReal (m.measure_preimage_equiv S)
  rw [e,p105_l23 _ _ (blockClosed ht.isClosed _ _).measurableSet]
  ring
abbrev FactorGridSum := @p105_l14 -- 105:3-47 Restrict cuts to the two coordinate groups. The resulting bijection of codes preserves cells, extrema and weights.

theorem p104_l29 (hs : IsCompact s) (ht : IsCompact t) :
    Joint s t f v ↔ Riemann (crossBox s t) (flatten f) ∧ RInt (crossBox s t) (flatten f) = v := by
  let R := crossBox s t
  let F := flatten f
  have c : IsCompact R :=
    (Homeomorph.sumPiEquivProdPi ι κ (fun _ => ℝ)).isCompact_preimage.mpr (hs.prod ht)
  constructor
  · rintro ⟨_,_,⟨C,d,w⟩,h⟩
    have b : Limited R F := ⟨C,d,fun x hx => w (axes ι κ x) hx⟩
    have squeeze (ε : ℝ) (e : 0 < ε) : ∃ P, v-ε < L R F P ∧ U R F P < v+ε := by
      obtain ⟨p,q,k⟩ := h ε e
      obtain ⟨P,l,r⟩ := combineGrids p q
      refine ⟨P,?_⟩
      simpa only [L,U,R,F,p105_l14 s ht,l,r] using k
    have z : v ≤ lower R F := by
      by_contra! a
      obtain ⟨P,p,_⟩ := squeeze _ (sub_pos.mpr a)
      linarith [(bracket c b P).1]
    have y : upper R F ≤ v := by
      by_contra! a
      obtain ⟨P,_,p⟩ := squeeze _ (sub_pos.mpr a)
      linarith [(bracket c b P).2.2]
    have x := (bracket c b ∅).2.1
    exact ⟨⟨c,b,x.antisymm (y.trans z)⟩,(x.trans y).antisymm z⟩
  rintro ⟨r,rfl⟩
  obtain ⟨C,d,w⟩ := r.2.1
  refine ⟨hs,ht,⟨C,d,fun x hx => ?_⟩,fun ε e => ?_⟩
  · have h : (axes ι κ).symm x ∈ crossBox s t := by simpa [crossBox] using hx
    simpa [flatten] using w _ h
  obtain ⟨P,p⟩ := (proposition_10_1_12 c r.2.1).mp r ε e
  obtain ⟨u,_,v⟩ := bracket c r.2.1 P
  refine ⟨lg P,rg P,?_⟩
  rw [← p105_l14 s ht,← p105_l14 s ht]
  change lower R F - ε < L R F P ∧ U R F P < lower R F + ε
  constructor <;> linarith [r.2.2]
abbrev JointDarboux := @p104_l29 -- 104:29-105:47 The joint approximation predicate is equivalent to ordinary Darboux integrability with the specified value on the combined coordinate space.

end Lebl.BasicAnalysis2.Chapter10

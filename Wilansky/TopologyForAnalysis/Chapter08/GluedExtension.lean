import Wilansky.TopologyForAnalysis.Chapter08.Retracts

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology
universe u v
-- Extend a real function from a closed set while fixing its values on two closed sets.
theorem extendBetween {Y : Type*} [TopologicalSpace Y] [NormalSpace Y] {D A B : Set Y}
    (closed : IsClosed D) (left : IsClosed A) (right : IsClosed B) (apart : Disjoint A B)
    (g : Y → ℝ) (regular : ContinuousOn g D) (zero : ∀ x ∈ A ∩ D, g x = 0)
    (one : ∀ x ∈ B ∩ D, g x = 1) :
    ∃ F : C(Y,ℝ), (∀ x ∈ D, F x = g x) ∧ (∀ x ∈ A, F x = 0) ∧ ∀ x ∈ B, F x = 1 := by
  classical
  let h : Y → ℝ := fun x => if x ∈ A then 0 else if x ∈ B then 1 else g x
  have onA : ∀ x ∈ A, h x = 0 := fun x hx => if_pos hx
  have onB : ∀ x ∈ B, h x = 1 := fun x hx => by
    simp only [h,if_neg (disjoint_right.mp apart hx),if_pos hx]
  have onD : ∀ x ∈ D, h x = g x := by
    intro x hx
    by_cases ha : x ∈ A
    · rw [onA x ha,zero x ⟨ha,hx⟩]
    by_cases hb : x ∈ B
    · rw [onB x hb,one x ⟨hb,hx⟩]
    simp only [h,if_neg ha,if_neg hb]
  have glued : ContinuousOn h (D ∪ (A ∪ B)) :=
    (regular.congr onD).union_of_isClosed
      ((continuousOn_const.congr onA).union_of_isClosed (continuousOn_const.congr onB) left right)
      closed (left.union right)
  obtain ⟨F,hF⟩ := ContinuousMap.exists_restrict_eq (closed.union (left.union right))
    ⟨_,continuousOn_iff_continuous_restrict.mp glued⟩
  have values (x : Y) (hx : x ∈ D ∪ (A ∪ B)) : F x = h x := congrArg (fun k => k ⟨x,hx⟩) hF
  exact ⟨F,fun x hx => (values x (.inl hx)).trans (onD x hx),
    fun x hx => (values x (.inr (.inl hx))).trans (onA x hx),
    fun x hx => (values x (.inr (.inr hx))).trans (onB x hx)⟩

section Glue
variable {Y : Type v} {A : Type u} [TopologicalSpace Y] [TopologicalSpace A]
  {D : Set Y} (f : C(D,A))

private def Respects {T : Type*} (G : Y ⊕ A → T) := ∀ d : D, G (.inl d) = G (.inr (f d))

private theorem separateGlued [NormalSpace Y] [NormalSpace A] (closed : IsClosed D)
    {P Q : Set (Y ⊕ A)} (left : IsClosed P) (right : IsClosed Q) (apart : Disjoint P Q) (stableP : Respects f (· ∈ P))
    (stableQ : Respects f (· ∈ Q)) :
    ∃ G : C(Y ⊕ A,ℝ), Respects f G ∧ (∀ x ∈ P, G x = 0) ∧ ∀ x ∈ Q, G x = 1 := by
  classical
  obtain ⟨φ,zero,one,_⟩ := exists_continuous_zero_one_of_isClosed
    (left.preimage continuous_inr) (right.preimage continuous_inr)
    (apart.preimage (Sum.inr : A → Y ⊕ A))
  let g : Y → ℝ := fun y => if h : y ∈ D then φ (f ⟨y,h⟩) else 0
  have value (d : D) : g d = φ (f d) := dif_pos d.property
  obtain ⟨F,agree,low,high⟩ := extendBetween closed (left.preimage continuous_inl)
    (right.preimage continuous_inl) (apart.preimage (Sum.inl : Y → Y ⊕ A)) g
    (continuousOn_iff_continuous_restrict.mpr (by
      rw [show D.restrict g = φ ∘ f from funext value]
      exact φ.continuous.comp f.continuous))
    (fun y hy => (value ⟨y,hy.2⟩).trans (zero ((stableP ⟨y,hy.2⟩).mp hy.1)))
    (fun y hy => (value ⟨y,hy.2⟩).trans (one ((stableQ ⟨y,hy.2⟩).mp hy.1)))
  refine ⟨⟨Sum.elim F φ,F.continuous.sumElim φ.continuous⟩,
    fun d => (agree d d.property).trans (value d),?_,?_⟩
  · rintro (y | a) h
    · exact low y h
    · exact zero h
  · rintro (y | a) h
    · exact high y h
    · exact one h

-- Points are identified when no real function that respects the gluing separates them.
-- This also makes points closed when Y itself is not T1.
private def glueSetoid : Setoid (Y ⊕ A) where
  r p q := ∀ G : C(Y ⊕ A,ℝ), Respects f G → G p = G q
  iseqv := ⟨fun _ _ _ => rfl,fun h G r => (h G r).symm,fun h k G r => (h G r).trans (k G r)⟩

private abbrev Glued := Quotient (glueSetoid f)
private def toGlued : Y ⊕ A → Glued f := Quotient.mk (glueSetoid f)

private theorem toGluedContinuous : Continuous (toGlued f) := continuous_quot_mk

private theorem toGluedRespects : Respects f (toGlued f) := fun d =>
  Quotient.sound fun _ respects => respects d

private theorem gluedFunction (G : C(Y ⊕ A,ℝ)) (respects : Respects f G) :
    ∃ H : C(Glued f,ℝ), ∀ p, H (toGlued f p) = G p :=
  ⟨⟨Quotient.lift G fun _ _ same => same G respects,G.continuous.quotient_lift _⟩,fun _ => rfl⟩

private theorem gluedT4 [NormalSpace Y] [NormalSpace A] (closed : IsClosed D) : T4Space (Glued f) := by
  haveI : T1Space (Glued f) := by
    constructor
    intro z
    obtain ⟨p,rfl⟩ := Quotient.exists_rep z
    have : ({Quotient.mk (glueSetoid f) p} : Set (Glued f)) =
        ⋂ (H : C(Glued f,ℝ)), {w | H w = H (toGlued f p)} := by
      ext w
      obtain ⟨q,rfl⟩ := Quotient.exists_rep w
      simp only [mem_singleton_iff,mem_iInter,mem_setOf_eq]
      constructor
      · intro same H; exact congrArg H same
      · intro same
        apply Quotient.sound
        intro G respects
        obtain ⟨H,hH⟩ := gluedFunction f G respects
        rw [← hH q,← hH p]; exact same H
    rw [this]
    exact isClosed_iInter fun H => isClosed_eq H.continuous continuous_const
  haveI : NormalSpace (Glued f) := by
    constructor
    intro P Q left right apart
    obtain ⟨G,respects,low,high⟩ := separateGlued f closed (left.preimage (toGluedContinuous f))
      (right.preimage (toGluedContinuous f)) (apart.preimage _)
      (fun d => congrArg (· ∈ P) (toGluedRespects f d))
      (fun d => congrArg (· ∈ Q) (toGluedRespects f d))
    obtain ⟨H,hH⟩ := gluedFunction f G respects
    refine ⟨H ⁻¹' Iio (1/2),H ⁻¹' Ioi (1/2),isOpen_Iio.preimage H.continuous,
      isOpen_Ioi.preimage H.continuous,?_,?_,?_⟩
    · intro z hz
      obtain ⟨p,rfl⟩ := Quotient.exists_rep z
      change H (toGlued f p) < 1/2
      rw [hH,low p hz]; norm_num
    · intro z hz
      obtain ⟨p,rfl⟩ := Quotient.exists_rep z
      change 1/2 < H (toGlued f p)
      rw [hH,high p hz]; norm_num
    · exact disjoint_left.mpr fun z (h : H z < 1/2) (k : 1/2 < H z) => lt_asymm h k
  exact {}

private def hull (C : Set A) : Set (Y ⊕ A) := Sum.elim (Subtype.val '' (f ⁻¹' C)) C

private theorem hullInl (C : Set A) (y : Y) : Sum.inl y ∈ hull f C ↔ ∃ h : y ∈ D, f ⟨y,h⟩ ∈ C := by
  change y ∈ Subtype.val '' (f ⁻¹' C) ↔ _
  constructor
  · rintro ⟨d,hd,rfl⟩; exact ⟨d.property,hd⟩
  · rintro ⟨h,hit⟩; exact ⟨⟨y,h⟩,hit,rfl⟩

private theorem hullClosed (closed : IsClosed D) {C : Set A} (hC : IsClosed C) :
    IsClosed (hull f C) :=
  isClosed_sum_iff.mpr ⟨closed.isClosedMap_subtype_val _ (hC.preimage f.continuous),hC⟩

private theorem hullStable (C : Set A) : Respects f (· ∈ hull f C) := by
  intro d
  apply propext
  change Sum.inl (d : Y) ∈ hull f C ↔ f d ∈ C
  rw [hullInl]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨d.property,h⟩⟩

private theorem gluedEmbedding [NormalSpace Y] [NormalSpace A] [T1Space A] (closed : IsClosed D) :
    IsClosedEmbedding (fun a : A => toGlued f (.inr a)) := by
  have away {C : Set A} (hC : IsClosed C) {b : A} (hb : b ∉ C) :
      ∃ G : C(Y ⊕ A,ℝ), Respects f G ∧ G (.inr b) = 0 ∧ ∀ c ∈ C, G (.inr c) = 1 := by
    obtain ⟨G,respects,low,high⟩ := separateGlued f closed
      (hullClosed f closed (isClosed_singleton (x := b))) (hullClosed f closed hC) (by
        rw [disjoint_left]
        rintro (y | a) h k
        · obtain ⟨hy,same⟩ := (hullInl f _ y).mp h
          obtain ⟨_,hit⟩ := (hullInl f _ y).mp k
          rw [mem_singleton_iff.mp same] at hit
          exact hb hit
        · exact hb (show b ∈ C by rw [← show a = b from h]; exact k))
      (hullStable f _) (hullStable f _)
    exact ⟨G,respects,low _ rfl,fun c hc => high _ hc⟩
  refine .of_continuous_injective_isClosedMap ((toGluedContinuous f).comp continuous_inr) ?_ ?_
  · intro a b same
    by_contra different
    obtain ⟨G,respects,zero,one⟩ := away (isClosed_singleton (x := a)) (b := b) (Ne.symm different)
    have := Quotient.exact same G respects
    rw [zero,one a rfl] at this
    exact one_ne_zero this
  · intro C hC
    have : IsClosed (toGlued f ⁻¹' ((fun a : A => toGlued f (.inr a)) '' C)) := by
      rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
      intro p missing
      have test : ∃ G : C(Y ⊕ A,ℝ), Respects f G ∧ G p = 0 ∧ ∀ c ∈ C, G (.inr c) = 1 := by
        rcases p with y | b
        · by_cases meet : ∃ d : D, (d : Y) ∈ closure {y}
          · obtain ⟨d,hd⟩ := meet
            have same (G : C(Y ⊕ A,ℝ)) : G (.inl y) = G (.inl d) := by
              have spec : y ⤳ (d : Y) := specializes_iff_mem_closure.mpr hd
              exact (spec.map (G.continuous.comp continuous_inl)).eq
            have notC : f d ∉ C := by
              intro hit
              exact missing ⟨f d,hit,Quotient.sound fun G respects =>
                ((same G).trans (respects d)).symm⟩
            obtain ⟨G,respects,zero,one⟩ := away hC notC
            exact ⟨G,respects,(same G).trans ((respects d).trans zero),one⟩
          · have off : ∀ d : D, (Sum.inl (d : Y) : Y ⊕ A) ∉ Sum.inl '' closure {y} := by
              rintro d ⟨x,hx,same⟩
              exact meet ⟨d,Sum.inl_injective same ▸ hx⟩
            obtain ⟨G,respects,low,high⟩ := separateGlued f closed
              (P := Sum.inl '' closure {y}) (IsClosedEmbedding.inl.isClosedMap _ isClosed_closure)
              (hullClosed f closed hC) (by
                rw [disjoint_left]
                rintro _ ⟨x,hx,rfl⟩ k
                obtain ⟨h,_⟩ := (hullInl f _ x).mp k
                exact off ⟨x,h⟩ ⟨x,hx,rfl⟩)
              (fun d => propext ⟨fun h => (off d h).elim,by rintro ⟨_,_,bad⟩; cases bad⟩)
              (hullStable f _)
            exact ⟨G,respects,low _ ⟨y,subset_closure rfl,rfl⟩,fun c hc => high _ hc⟩
        · have notC : b ∉ C := fun hit => missing ⟨b,hit,rfl⟩
          exact away hC notC
      obtain ⟨G,respects,zero,one⟩ := test
      filter_upwards [(isOpen_Iio.preimage G.continuous).mem_nhds
        (show G p < 1 by rw [zero]; exact one_pos)] with q hq
      rintro ⟨c,hc,same⟩
      have := Quotient.exact same G respects
      rw [one c hc] at this
      exact (show G q < 1 from hq).ne this.symm
    exact isQuotientMap_quot_mk.isClosed_preimage.mp this
end Glue

theorem absoluteRetractExtends {A : Type u} [TopologicalSpace A] [T4Space A]
    (absolute : AbsoluteRetract.{u,max u v} A) (Y : Type v) [TopologicalSpace Y] [NormalSpace Y]
    (D : Set Y) (closed : IsClosed D) (f : C(D,A)) : ∃ F : C(Y,A), F ∘ Subtype.val = f := by
  haveI := gluedT4 f closed
  obtain ⟨r,fixes⟩ := absolute (Glued f) _ (gluedEmbedding f closed)
  exact ⟨⟨fun y => r (toGlued f (.inl y)),
      r.continuous.comp ((toGluedContinuous f).comp continuous_inl)⟩,
    funext fun d => (congrArg r (toGluedRespects f d)).trans (fixes _)⟩

theorem problem_8_5_201_corrected {A : Type u} [TopologicalSpace A]
    -- T4Space A, not only NormalSpace A: added because of Errata Wilansky-046.
    [T4Space A] : AbsoluteRetract.{u,u} A ↔ ∀ (Y : Type u) [TopologicalSpace Y] [NormalSpace Y]
      (D : Set Y), IsClosed D → ∀ f : C(D,A), ∃ F : C(Y,A), F ∘ Subtype.val = f :=
  ⟨fun absolute => absoluteRetractExtends absolute,problem_8_5_114⟩
abbrev TFourAbsoluteRetractsAreExtensionTargets := @problem_8_5_201_corrected

end Wilansky.TopologyForAnalysis.Chapter08

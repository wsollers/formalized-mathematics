import Laures.ABasicCourseInTopology.Chapter07.RimWords
import Laures.ABasicCourseInTopology.Chapter07.Homogeneous
import Laures.ABasicCourseInTopology.Chapter07.Based
import Laures.ABasicCourseInTopology.Chapter07.Cells
import Laures.ABasicCourseInTopology.Chapter07.Spheres
import Laures.ABasicCourseInTopology.Chapter07.WordSum

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set Subgroup
open scoped unitInterval

section Words
variable {F G : Type*} [Group F] [Group G]

/-- Some automorphism inverts the word. -/
def Turnable (w : F) : Prop := ∃ ψ : F ≃* F, ψ w = w⁻¹

theorem Turnable.along {w : F} (T : Turnable w) (E : F ≃* G) : Turnable (E w) := by
  obtain ⟨ψ,h⟩ := T
  exact ⟨E.symm.trans (ψ.trans E),by simp [h]⟩

theorem Turnable.product {w : F} {v : G} (T : Turnable w) (S : Turnable v) :
    Turnable (Monoid.Coprod.inl w * Monoid.Coprod.inr v : Monoid.Coprod F G) := by
  obtain ⟨ψ,h⟩ := T
  obtain ⟨χ,k⟩ := S
  refine ⟨(ψ.coprodCongr χ).trans (MulAut.conj (Monoid.Coprod.inl w)),?_⟩
  have l : ψ.coprodCongr χ (Monoid.Coprod.inl w) = Monoid.Coprod.inl w⁻¹ :=
    congrArg Monoid.Coprod.inl h
  have r : ψ.coprodCongr χ (Monoid.Coprod.inr v) = Monoid.Coprod.inr v⁻¹ :=
    congrArg Monoid.Coprod.inr k
  rw [MulEquiv.trans_apply,map_mul,l,r,MulAut.conj_apply,map_inv,map_inv]
  group

/-- Straightening the word produced by joining two punctured surfaces. -/
theorem straighten (w : F) {v : G} (S : Turnable v) :
    ∃ E : Monoid.Coprod F G ≃* Monoid.Coprod F G,
      E (Monoid.Coprod.inr v⁻¹ * Monoid.Coprod.inl w) = Monoid.Coprod.inl w * Monoid.Coprod.inr v := by
  obtain ⟨χ,k⟩ := S
  refine ⟨((MulEquiv.refl F).coprodCongr χ).trans (MulAut.conj (Monoid.Coprod.inl w)),?_⟩
  have l : (MulEquiv.refl F).coprodCongr χ (Monoid.Coprod.inl w) = Monoid.Coprod.inl w := rfl
  have r : (MulEquiv.refl F).coprodCongr χ (Monoid.Coprod.inr v⁻¹) = Monoid.Coprod.inr v :=
    congrArg Monoid.Coprod.inr ((map_inv χ v).trans ((congrArg (·⁻¹) k).trans (inv_inv v)))
  rw [MulEquiv.trans_apply,map_mul,l,r,MulAut.conj_apply]
  group

theorem commutatorTurnable :
    Turnable (BoundaryWord (FreeGroup.of false) (FreeGroup.of true)) := by
  refine ⟨FreeGroup.freeGroupCongr (Equiv.swap false true),?_⟩
  simp [BoundaryWord,p155_l25]
  group

theorem squareTurnable : Turnable (FreeGroup.of () ^ 2) := by
  let f : FreeGroup Unit →* FreeGroup Unit := FreeGroup.lift fun _ => (FreeGroup.of ())⁻¹
  have h : f.comp f = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun _ => by simp [f]
  have k : f (FreeGroup.of ()) = (FreeGroup.of ())⁻¹ := by simp [f]
  exact ⟨f.toMulEquiv f h h,(map_pow f _ 2).trans (by rw [k,inv_pow])⟩
end Words

/-- A surface whose puncture at the centre of any embedded disk has a fundamental group
in which the rim reads the given word. -/
structure Shape (X : Type) [TopologicalSpace X] {F : Type} [Group F] (w : F) : Prop where
  t2 : T2Space X
  charts : Charted X
  punctured : ∀ p : X, PathConnectedSpace (Without p)
  rims : ∀ (e : C(PlaneDisk,X)) (i : Function.Injective e), Reads (rimAt e i rfl) w

section
variable {X F G : Type} [TopologicalSpace X] [Group F] [Group G]

theorem Shape.trans {w : F} (S : Shape X w) (E : F ≃* G) : Shape X (E w) :=
  ⟨S.t2,S.charts,S.punctured,fun e i => Spells.trans (S.rims e i) E⟩

lemma boundaryNotMiddle (z : Circle) : boundaryIn z ≠ middle :=
  fun h => z.coe_ne_zero (congrArg Subtype.val h)

theorem closePuncture (e : C(PlaneDisk,X)) (i : Function.Injective e)
    [PathConnectedSpace (Without (e middle))] : PathConnectedSpace X := by
  let q : Without (e middle) := ⟨e (boundaryIn 1),fun h => boundaryNotMiddle 1 (i h)⟩
  have all (x : X) : Joined q.val x := by
    by_cases h : x = e middle
    · subst h
      letI : PathConnectedSpace PlaneDisk := isPathConnected_iff_pathConnectedSpace.mp
        ((convex_closedBall (0:ℂ) 1).isPathConnected ⟨0,by simp⟩)
      exact ⟨(PathConnectedSpace.somePath (boundaryIn 1) middle).map e.continuous⟩
    · exact ⟨(PathConnectedSpace.somePath q ⟨x,h⟩).map continuous_subtype_val⟩
  exact ⟨⟨q.val⟩,fun x y => (all x).symm.trans (all y)⟩

/-- One disk determines all rim words, provided the word can be inverted. -/
theorem Shape.ofDisk [T2Space X] (s : Charted X) (D : C(PlaneDisk,X))
    (i : Function.Injective D) [PathConnectedSpace (Without (D middle))] {w : F}
    (R : Reads (rimAt D i rfl : C(Circle,Without (D middle))) w) (T : Turnable w) :
    Shape X w := by
  letI := closePuncture D i
  have move (p : X) : ∃ h : X ≃ₜ X, h (D middle) = p := homogeneous s _ _
  let A (h : X ≃ₜ X) {p : X} (k : h (D middle) = p) : Without (D middle) ≃ₜ Without p :=
    h.subtype fun x => by
      rw [← k]; exact h.injective.ne_iff.symm
  refine ⟨inferInstance,s,fun p => ?_,fun e j => ?_⟩
  · obtain ⟨h,k⟩ := move p
    exact (A h k).surjective.pathConnectedSpace (A h k).continuous
  obtain ⟨h,k⟩ := move (e middle)
  let d : C(PlaneDisk,X) := (toContinuousMap h).comp D
  have hd : Function.Injective d := h.injective.comp i
  have Q : Reads (rimAt d hd k) w :=
    Reads.comp R (toContinuousMap (A h k))
      (corollary_7_1_17 (A h k).toHomotopyEquiv _).bijective
  rcases twoRims s e d j hd rfl k with H|H
  · exact Q.homotopic H.symm
  · obtain ⟨ψ,hψ⟩ := T
    have := Spells.trans (Q.flip.homotopic H.symm) ψ
    rwa [map_inv,hψ,inv_inv] at this

/-- The standard disk inside a plane chart. -/
def chartDisk (c : C(ℂ,X)) : C(PlaneDisk,X) := ⟨fun z => c z.val,by fun_prop⟩

lemma chartDisk_injective {c : C(ℂ,X)} (h : IsOpenEmbedding c) :
    Function.Injective (chartDisk c) := fun _ _ q => Subtype.ext (h.injective q)

theorem Shape.connected {w : F} (S : Shape X w) [Nonempty X] : PathConnectedSpace X := by
  obtain ⟨c,hc,h0⟩ := S.charts (Classical.arbitrary X)
  letI := S.punctured (chartDisk c middle)
  exact closePuncture (chartDisk c) (chartDisk_injective hc)

def killEquiv {A : Type} [Group A] (φ : A ≃* F) {r : A} {w : F} (h : φ r = w) :
    A ⧸ normalClosure ({r} : Set A) ≃* F ⧸ normalClosure ({w} : Set F) :=
  QuotientGroup.congr _ _ φ (by
    change (normalClosure {r}).map φ.toMonoidHom = _
    rw [map_normalClosure _ φ.toMonoidHom φ.surjective,image_singleton]
    exact congrArg (fun q => normalClosure ({q} : Set F)) h)

/-- Filling the puncture kills exactly the rim word. -/
theorem Shape.closing {w : F} (S : Shape X w) (x : X) :
    Nonempty (FundamentalGroup X x ≃* F ⧸ normalClosure ({w} : Set F)) := by
  letI := S.t2
  letI : Nonempty X := ⟨x⟩
  letI := S.connected
  obtain ⟨c,hc,h0⟩ := S.charts x
  let e := chartDisk c
  have i : Function.Injective e := chartDisk_injective hc
  let p := e middle
  have pc : p = c 0 := rfl
  let U : Set X := {y | y ≠ p}
  let V : Set X := range c
  have o : TwoOpen U V := ⟨isOpen_ne,hc.isOpen_range,eq_univ_of_forall fun y => by
    by_cases h : y = p
    · exact .inr ⟨0,h.symm⟩
    · exact .inl h⟩
  let B : ℂ ≃ₜ ↥V := hc.isEmbedding.toHomeomorph
  letI : ContractibleSpace ↥V := B.symm.contractibleSpace
  have offZero {z : ℂ} : z ≠ 0 ↔ c z ∈ U := (hc.injective.ne_iff (x := z) (y := 0)).symm
  let A : {z : ℂ // z ≠ 0} ≃ₜ ↥(U ∩ V) :=
    { toFun := fun z => ⟨c z.val,offZero.mp z.property,mem_range_self _⟩
      invFun := fun y => ⟨B.symm ⟨y.val,y.property.2⟩,offZero.mpr (by
        have := congrArg Subtype.val (B.apply_symm_apply ⟨y.val,y.property.2⟩)
        change c (B.symm ⟨y.val,y.property.2⟩) = y.val at this
        rw [this]; exact y.property.1)⟩
      left_inv := fun z => Subtype.ext (B.symm_apply_apply z.val)
      right_inv := fun y => Subtype.ext (show c (B.symm ⟨y.val,y.property.2⟩) = y.val from
        congrArg Subtype.val (B.apply_symm_apply ⟨y.val,y.property.2⟩))
      continuous_toFun := (c.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (B.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  let k : Circle ≃ₕ ↥(U ∩ V) := planeRetract.symm.trans A.toHomotopyEquiv
  have kv (z : Circle) : (k z).val = c z := rfl
  letI : PathConnectedSpace ↥(U ∩ V) := joinedAcross k.symm
  let y := k 1
  have P := corollary_7_2_7 o y PathConnectedSpace.joined
  letI : SimplyConnectedSpace ↥V := inferInstance
  letI : Subsingleton (FundamentalGroup ↥V (inc inter_subset_right y)) := inferInstance
  let a := FundamentalGroup.map (inc (inter_subset_left (s := U) (t := V))) y
  obtain ⟨E,_⟩ := P.agree (p153_l15 a _)
  let rim : FundamentalGroup ↥U (inc inter_subset_left y) := ⟦rope (rimAt e i rfl)⟧
  have gen : a (corollary_7_1_17 k 1 ⟦turnAt 1⟧) = rim := by
    change (⟦_⟧ : FundamentalGroup ↥U _) = ⟦_⟧
    congr 1
    refine Path.ext (funext fun t => Subtype.ext ?_)
    change c (turn t * (1:Circle) : Circle) = c (turn t)
    rw [mul_one]
  have all (q : FundamentalGroup ↥(U ∩ V) y) : a q ∈ zpowers rim := by
    obtain ⟨m,rfl⟩ := (corollary_7_1_17 k 1).surjective q
    obtain ⟨n,rfl⟩ := (exercise_7_1_111 1).surjective m
    have : n = Multiplicative.ofAdd 1 ^ n.toAdd := by
      rw [← ofAdd_zsmul]; simp
    rw [this,map_zpow,map_zpow,map_zpow,exercise_7_1_111_generator,gen]
    exact zpow_mem_zpowers _ _
  have same : normalClosure (a.range : Set (FundamentalGroup ↥U _)) = normalClosure {rim} := by
    refine le_antisymm (normalClosure_le_normal ?_) (normalClosure_mono ?_)
    · rintro _ ⟨q,rfl⟩
      exact (zpowers_le.mpr (subset_normalClosure (mem_singleton rim))) (all q)
    · exact singleton_subset_iff.mpr ⟨_,gen⟩
  obtain ⟨φ,hφ⟩ := S.rims e i
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y.val).trans
    (E.trans ((QuotientGroup.quotientMulEquivOfEq same).trans
      (killEquiv φ hφ)))⟩
end
end Laures.ABasicCourseInTopology.Chapter07

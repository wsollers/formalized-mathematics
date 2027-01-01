import Laures.ABasicCourseInTopology.Chapter07.DiskRims
import Laures.ABasicCourseInTopology.Chapter07.Torus

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set CategoryTheory
open scoped unitInterval

section Paths
variable {E Z : Type*} [TopologicalSpace E] [TopologicalSpace Z]

/-- Two paths that factor through a simply connected space with common ends are homotopic. -/
theorem sameThrough [SimplyConnectedSpace E] (K : C(E,Z)) {u v : E} (P Q : Path u v)
    {a b : Z} (p q : Path a b) (hp : ∀ t, p t = K (P t)) (hq : ∀ t, q t = K (Q t)) :
    p.Homotopic q := by
  obtain rfl : a = K u := by rw [← p.source,hp,P.source]
  obtain rfl : b = K v := by rw [← p.target,hp,P.target]
  rw [show p = P.map K.continuous from Path.ext (funext hp),
    show q = Q.map K.continuous from Path.ext (funext hq)]
  exact (SimplyConnectedSpace.paths_homotopic P Q).map K

lemma transAlong (K : C(E,Z)) {u v w : E} {P : Path u v} {Q : Path v w} {a b c : Z}
    {p : Path a b} {q : Path b c} (hp : ∀ t, p t = K (P t)) (hq : ∀ t, q t = K (Q t)) (t : I) :
    p.trans q t = K (P.trans Q t) := by
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

lemma symmAlong (K : C(E,Z)) {u v : E} {P : Path u v} {a b : Z}
    {p : Path a b} (hp : ∀ t, p t = K (P t)) (t : I) : p.symm t = K (P.symm t) := hp _

end Paths

instance intervalSquare : ContractibleSpace (I × I) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨(0,0),⟨⟨⟨fun w => (unitInterval.symm w.1 * w.2.1,unitInterval.symm w.1 * w.2.2),
    by fun_prop⟩,fun w => ?_,fun w => ?_⟩⟩⟩
  · simp
  · simp

section
variable {Z T : Type} [TopologicalSpace Z] [TopologicalSpace T]
  {F G : Type} [Group F] [Group G]

/-- A based loop reads `w` when some identification of the fundamental group with `F`
carries its class to `w`. -/
def Spells {x : Z} (p : Path x x) (w : F) : Prop :=
  ∃ φ : FundamentalGroup Z x ≃* F, φ ⟦p⟧ = w

theorem Spells.trans {x : Z} {p : Path x x} {w : F} (R : Spells p w) (ψ : F ≃* G) :
    Spells p (ψ w) := by
  obtain ⟨φ,h⟩ := R
  exact ⟨φ.trans ψ,congrArg ψ h⟩

theorem Spells.symm {x : Z} {p : Path x x} {w : F} (R : Spells p w) : Spells p.symm w⁻¹ := by
  obtain ⟨φ,h⟩ := R
  refine ⟨φ,?_⟩
  change φ (⟦p⟧ : FundamentalGroup Z x)⁻¹ = _
  rw [map_inv,h]

/-- A homotopy of closed loops moves the basepoint along a track. -/
theorem trackSquare {x y : Z} {p : Path x x} {q : Path y y} (H : C(I × I,Z))
    (zero : ∀ t, H (0,t) = p t) (one : ∀ t, H (1,t) = q t) (closed : ∀ s, H (s,0) = H (s,1)) :
    ∃ r : Path x y, (p.trans r).Homotopic (r.trans q) := by
  let r : Path x y := ⟨⟨fun t => H (t,0),by fun_prop⟩,
    (zero 0).trans p.source,(one 0).trans q.source⟩
  let along (s : I) : Path (s,(0:I)) (s,1) := (Path.refl s).prod ⟨⟨id,continuous_id⟩,rfl,rfl⟩
  let up (s : I) : Path ((0:I),s) (1,s) := Path.prod ⟨⟨id,continuous_id⟩,rfl,rfl⟩ (Path.refl s)
  letI : ContractibleSpace (I × I) := intervalSquare
  exact ⟨r,sameThrough H ((along 0).trans (up 1)) ((up 0).trans (along 1)) _ _
    (transAlong H (fun t => (zero t).symm) closed)
    (transAlong H (fun t => rfl) fun t => (one t).symm)⟩

theorem Spells.slide {x y : Z} {p : Path x x} {q : Path y y} {w : F} (R : Spells p w)
    (H : C(I × I,Z)) (zero : ∀ t, H (0,t) = p t) (one : ∀ t, H (1,t) = q t)
    (closed : ∀ s, H (s,0) = H (s,1)) : Spells q w := by
  obtain ⟨r,hr⟩ := trackSquare H zero one closed
  obtain ⟨φ,h⟩ := R
  refine ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm.trans φ,?_⟩
  refine Eq.trans (congrArg φ ((MulEquiv.symm_apply_eq _).mpr ?_)) h
  let a : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x := ⟦p⟧
  let b : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y := ⟦q⟧
  let c : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦r⟧
  have e : a ≫ c = c ≫ b := Quotient.sound hr
  change b = Groupoid.inv c ≫ a ≫ c
  rw [e,← Category.assoc,Groupoid.inv_comp,Category.id_comp]

theorem Spells.map {x : Z} {p : Path x x} {w : F} (R : Spells p w) (f : C(Z,T))
    (b : Function.Bijective (FundamentalGroup.map f x)) :
    Spells (p.map f.continuous) w := by
  obtain ⟨φ,h⟩ := R
  let ψ := MulEquiv.ofBijective _ b
  exact ⟨ψ.symm.trans φ,Eq.trans (congrArg φ ((MulEquiv.symm_apply_eq _).mpr rfl)) h⟩

theorem Spells.back {x : Z} {p : Path x x} {w : F} (f : C(Z,T))
    (R : Spells (p.map f.continuous) w)
    (b : Function.Bijective (FundamentalGroup.map f x)) : Spells p w := by
  obtain ⟨φ,h⟩ := R
  exact ⟨(MulEquiv.ofBijective _ b).trans φ,h⟩

/-- The based loop of a free loop, starting at the image of one. -/
def rope (γ : C(Circle,Z)) : Path (γ 1) (γ 1) :=
  ⟨γ.comp around,congrArg γ p041_l30.1,congrArg γ p041_l30.2⟩

lemma rope_apply (γ : C(Circle,Z)) (t : I) : rope γ t = γ (turn t) := rfl

abbrev Reads (γ : C(Circle,Z)) (w : F) : Prop := Spells (rope γ) w

theorem Reads.homotopic {γ δ : C(Circle,Z)} {w : F} (R : Reads γ w) (H : γ.Homotopic δ) :
    Reads δ w := by
  obtain ⟨H⟩ := H
  exact Spells.slide R ⟨fun w => H (w.1,turn w.2),
    H.continuous.comp (continuous_fst.prodMk (around.continuous.comp continuous_snd))⟩
    (fun t => H.apply_zero _) (fun t => H.apply_one _)
    fun s => congrArg (fun z => H (s,z)) turn_ends

theorem Reads.comp {γ : C(Circle,Z)} {w : F} (R : Reads γ w) (f : C(Z,T))
    (b : Function.Bijective (FundamentalGroup.map f (γ 1))) : Reads (f.comp γ) w :=
  Spells.map R f b

theorem Reads.flip {γ : C(Circle,Z)} {w : F} (R : Reads γ w) :
    Reads (γ.comp Chapter07.flip) w⁻¹ := by
  let K : C(I × I,Z) := ⟨fun w => γ (turn (unitInterval.symm w.2)),by
    exact γ.continuous.comp (around.continuous.comp (by fun_prop))⟩
  refine Spells.slide (Spells.symm R) K (fun t => rfl) (fun t => congrArg γ ?_) fun s => ?_
  · change Wrap (unitInterval.symm t).val = (Wrap t.val)^(-1:ℤ)
    rw [zpow_neg_one,eq_inv_iff_mul_eq_one,← wrap_add,← wrap_zero]
    exact (p125_l36 _ _).mpr ⟨1,by simp⟩
  · change γ (turn _) = γ (turn _)
    rw [unitInterval.symm_zero,unitInterval.symm_one,turn_ends]

end
end Laures.ABasicCourseInTopology.Chapter07

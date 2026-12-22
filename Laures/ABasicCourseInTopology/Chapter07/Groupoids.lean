import Laures.ABasicCourseInTopology.Chapter06.Homotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Core
import Mathlib.Topology.Homotopy.HomotopyGroup

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter06 CategoryTheory
open scoped unitInterval
variable {X : Type*} [TopologicalSpace X] {x y z w : X}

abbrev definition_7_1_1 (X : Type*) [TopologicalSpace X] := FundamentalGroupoid X
abbrev PathGroupoid := definition_7_1_1

theorem figure_7_1 (p q : Path x y) : p.Homotopic q ↔ Joined p q := by
  constructor
  · rintro ⟨H⟩
    exact ⟨⟨⟨H.eval,Path.continuous_uncurry_iff.mp H.toHomotopy.continuous⟩,
      H.eval_zero,H.eval_one⟩⟩
  · rintro ⟨a⟩
    exact ⟨{
      toFun := fun t => a t.1 t.2
      continuous_toFun := Path.continuous_uncurry_iff.mpr a.continuous
      map_zero_left := by simp
      map_one_left := by simp
      prop' := by
        intro t s hs
        rcases hs with h|h
        · rw [h]; simp
        · rw [Set.mem_singleton_iff.mp h]; simp }⟩
abbrev FixedEndsExactlyJoined := @figure_7_1

def p134_l20 (x y : X) :
    (FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) ≃ Components (Path x y) :=
  Quotient.congr (Equiv.refl (Path x y)) (figure_7_1 · ·)
abbrev ArrowsAsComponents := @p134_l20

theorem p135_l13 (p : Path x y) (q : Path y z) :
    CategoryStruct.comp (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk y)
      (Z := FundamentalGroupoid.mk z) ⟦p⟧ ⟦q⟧ = ⟦p.trans q⟧ := rfl
abbrev ComposeRepresentatives := @p135_l13

theorem p135_l14 :
    let p := Path.id
    let q := Path.refl (1 : I)
    (p.trans q).trans q ≠ p.trans (q.trans q) ∧ p.trans q ≠ p ∧
      p.trans p.symm ≠ Path.refl 0 := by
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals
    have e := congrArg (fun p : Path (0 : I) _ => (p ⟨1/4, by norm_num, by norm_num⟩ : ℝ)) h
    norm_num [Path.trans_apply, Path.id, Path.symm] at e
abbrev RawPathLawsFail := p135_l14

theorem theorem_7_1_2 : ContractibleSpace (Path (0 : I) 1) := by
  let P := Path (0 : I) 1
  let H (s : I) (p : P) : Path (0 : I) 1 :=
    (Path.Homotopy.reparam Path.id p p.continuous p.source p.target).eval s
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨Path.id, ContinuousMap.Homotopic.symm
    ⟨{ toFun := fun z => H z.1 z.2
       continuous_toFun := Path.continuous_uncurry_iff.mp ?_
       map_zero_left := fun p => Path.Homotopy.eval_zero _
       map_one_left := fun p => (Path.Homotopy.eval_one _).trans (Path.ext rfl) }⟩⟩
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun z : (I × P) × I =>
    (1 - z.1.1.val) * z.2.val + z.1.1.val * (z.1.2 z.2).val)
  fun_prop
abbrev IntervalClocksContractible := theorem_7_1_2

theorem p135_l25 (p : Path x y) (f : I → I) (hc : Continuous f)
    (h₀ : f 0 = 0) (h₁ : f 1 = 1) : p.Homotopic (p.reparam f hc h₀ h₁) :=
  ⟨Path.Homotopy.reparam p f hc h₀ h₁⟩
abbrev ChangeClock := @p135_l25

theorem figure_7_2 (p : Path x y) (q : Path y z) (r : Path z w) :
    ((p.trans q).trans r).Homotopic (p.trans (q.trans r)) ∧
    ((Path.refl x).trans p).Homotopic p ∧ (p.trans (Path.refl y)).Homotopic p :=
  ⟨Path.Homotopic.trans_assoc p q r,Path.Homotopic.refl_trans p,Path.Homotopic.trans_refl p⟩
abbrev AssociativityAndUnits := @figure_7_2

abbrev definition_7_1_3 (C : Type*) [Category C] := IsGroupoid C
abbrev AllArrowsInvertible := definition_7_1_3
abbrev definition_7_1_3_small := Grpd
abbrev SmallGroupoids := definition_7_1_3_small

abbrev example_7_1_4_core (C : Type*) [Category C] := Core C
abbrev InvertiblePart := example_7_1_4_core
def example_7_1_4_group (G : Type*) [Group G] : Groupoid (SingleObj G) := inferInstance
abbrev GroupAsGroupoid := example_7_1_4_group

structure Related {A : Type*} (r : Setoid A) where
  pt : A

instance example_7_1_4_relation {A : Type*} (r : Setoid A) : Groupoid (Related r) where
  Hom a b := PLift (r.r a.pt b.pt)
  id a := ⟨r.iseqv.refl a.pt⟩
  comp f g := ⟨r.iseqv.trans f.down g.down⟩
  inv f := ⟨r.iseqv.symm f.down⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _
abbrev RelationGroupoid := @example_7_1_4_relation

theorem p136_l22 {A : Type*} {r : Setoid A} (a b : Related r) :
    Subsingleton (a ⟶ b) ∧ (Nonempty (a ⟶ b) ↔ r.r a.pt b.pt) := by
  change Subsingleton (PLift (r.r a.pt b.pt)) ∧ (Nonempty (PLift (r.r a.pt b.pt)) ↔ _)
  exact ⟨inferInstance,fun ⟨f⟩ => f.down,fun h => ⟨⟨h⟩⟩⟩
abbrev ThinArrowTest := @p136_l22

abbrev example_7_1_4_action (G A : Type*) [Group G] [MulAction G A] := ActionCategory G A
abbrev TransportGroupoid := example_7_1_4_action

theorem p136_l26 {G A : Type*} [Group G] [MulAction G A]
    {a b c : ActionCategory G A} (f : a ⟶ b) (g : b ⟶ c) :
    f.val • a.back = b.back ∧ (f ≫ g).val = g.val * f.val ∧
    Subtype.val (𝟙 a) = 1 ∧ Subtype.val (Groupoid.inv f) = f.val⁻¹ :=
  ⟨f.property,rfl,rfl,rfl⟩
abbrev TransportRules := @p136_l26

def theorem_7_1_5 (X : Type*) [TopologicalSpace X] : Groupoid (PathGroupoid X) := inferInstance
abbrev PathGroupoidStructure := theorem_7_1_5

theorem figure_7_3 (p : Path x y) :
    (p.trans p.symm).Homotopic (Path.refl x) ∧ (p.symm.trans p).Homotopic (Path.refl y) :=
  ⟨Path.Homotopic.trans_symm p,Path.Homotopic.symm_trans p⟩
abbrev BacktrackingCancels := @figure_7_3

theorem remark_7_1_6 (x y : X) :
    Nonempty (FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y) ↔
      ZerothHomotopy.mk x = ZerothHomotopy.mk y := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨p,_⟩ := Path.Homotopic.Quotient.mk_surjective e.hom
    exact ZerothHomotopy.sound p
  · intro h
    obtain ⟨p⟩ : Joined x y := Quotient.exact h
    exact ⟨(Groupoid.isoEquivHom ..).symm ⟦p⟧⟩
abbrev IsoClassesAreComponents := @remark_7_1_6

abbrev definition_7_1_7 (x : X) := FundamentalGroup X x
abbrev BasedGroup := @definition_7_1_7

def p137_l21 (x : X) : FundamentalGroup X x ≃ Components (Path x x) := p134_l20 x x
abbrev BasedLoopComponents := @p137_l21

def p137_l22 (x : X) : Group (Components (Path x x)) := (p137_l21 x).symm.group
abbrev LoopComponentGroup := @p137_l22

abbrev p137_l25 (x : X) := Path (Path.refl x) (Path.refl x)
abbrev DoubleLoop := @p137_l25

def p137_l26 (x : X) : DoubleLoop x ≃
    {f : C(I × I,X) // ∀ s t, s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 → f (s,t) = x} where
  toFun p := ⟨⟨fun z => p z.1 z.2,Path.continuous_uncurry_iff.mpr p.continuous⟩,by
    rintro s t (rfl|rfl|rfl|rfl) <;> simp⟩
  invFun f := {
    toFun := fun s => ⟨f.val.curry s,f.property s 0 (by simp),f.property s 1 (by simp)⟩
    continuous_toFun := continuous_induced_rng.mpr f.val.curry.continuous
    source' := Path.ext (funext fun t => f.property 0 t (by simp))
    target' := Path.ext (funext fun t => f.property 1 t (by simp)) }
  left_inv _ := Path.ext (funext fun _ => Path.ext rfl)
  right_inv _ := Subtype.ext (ContinuousMap.ext fun _ => rfl)
abbrev SquareBoundaryLoops := @p137_l26

abbrev definition_7_1_8 (n : ℕ) (x : X) := HomotopyGroup.Pi n X x
abbrev HigherGroup := @definition_7_1_8

def p137_l28 (n : ℕ) (x : X) : HigherGroup (n+1) x ≃
    Components (↥(GenLoop (Fin (n+1)) X x)) :=
  (homotopyGroupEquivFundamentalGroup (0 : Fin (n+1))).trans
    ((p137_l21 _).trans (ComponentsHomotopyInvariant
      (GenLoop.loopHomeo (x := x) (0 : Fin (n+1))).symm.toHomotopyEquiv))
abbrev HigherLoopComponents := @p137_l28

def p137_l29 (n : ℕ) (x : X) : Group (HigherGroup (n+1) x) := inferInstance
abbrev HigherGroupStructure := @p137_l29

def p138_l04 (x : X) : Components X := ZerothHomotopy.mk x
abbrev DistinguishedComponent := @p138_l04

theorem p142_l29 (n : ℕ) (x : X) (a b : HigherGroup (n+2) x) : a * b = b * a := mul_comm _ _
abbrev HigherGroupsAbelian := @p142_l29

theorem p142_l33 (n : ℕ) (x : X) (a b : ↥(GenLoop (Fin (n+1)) X x)) :
    ((· * ·) : _ → _ → HomotopyGroup (Fin (n+1)) X x) ⟦a⟧ ⟦b⟧ = ⟦GenLoop.transAt 0 b a⟧ :=
  HomotopyGroup.mul_spec (i := (0 : Fin (n+1))) (p := a) (q := b)
abbrev FirstCoordinateProduct := @p142_l33

theorem figure_7_5 (x : X) (a b : ↥(GenLoop (Fin 2) X x)) :
    GenLoop.Homotopic (GenLoop.transAt 0 a b) (GenLoop.transAt 0 b a) :=
  Quotient.exact ((p142_l33 1 x b a).symm.trans ((mul_comm _ _).trans (p142_l33 1 x a b)))
abbrev SwapTwoSquares := @figure_7_5

end Laures.ABasicCourseInTopology.Chapter07

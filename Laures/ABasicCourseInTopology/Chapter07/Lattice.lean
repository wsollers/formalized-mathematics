import Laures.ABasicCourseInTopology.Chapter07.Symmetries

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter05 Chapter06 ContinuousMap Multiplicative

local instance : TopologicalSpace (Torus ≃ₜ Torus) := Chapter05.autTopology

namespace Lattice
abbrev LatticeAutomorphism := Z × Z ≃* Z × Z
local instance : TopologicalSpace LatticeAutomorphism := ⊥
local instance : DiscreteTopology LatticeAutomorphism := ⟨rfl⟩
abbrev Fix := PointStabilizer

def compose (f g : Fix) : Fix :=
  ⟨f.val.trans g.val,(congrArg g.val f.property).trans g.property⟩

lemma continuousCompose : Continuous (fun z : Fix × Fix => compose z.1 z.2) := by
  apply Continuous.subtype_mk
  apply autContinuous.mpr
  exact continuous_of_continuous_uncurry _
    (evalContinuous.comp ((continuous_subtype_val.comp continuous_fst.snd).prodMk
      (evalContinuous.comp ((continuous_subtype_val.comp continuous_fst.fst).prodMk continuous_snd))))

lemma comp (f g : Fix) : p158_l39 (compose f g) = (p158_l39 f).trans (p158_l39 g) := by
  have h (z : Torus) : windAt (f.val.trans g.val) z =
      (windAt f.val z).trans (windAt g.val (f.val z)) := by
    apply MulEquiv.ext
    intro a
    obtain ⟨p,rfl⟩ := (p154_l36 z).surjective a
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    let firstImage : FundamentalGroup Torus (f.val z) :=
      corollary_7_1_17 f.val.toHomotopyEquiv z ⟦p⟧
    let secondAction := (corollary_7_1_17 g.val.toHomotopyEquiv (f.val z)).trans
      (p154_l36 (g.val (f.val z)))
    simp only [windAt,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
    exact congrArg secondAction ((p154_l36 (f.val z)).symm_apply_apply firstImage).symm
  have based := h 1
  rw [f.property] at based
  exact based

def pair (m n : ℤ) : Z × Z := (ofAdd m,ofAdd n)
def a (g : LatticeAutomorphism) := (g (pair 1 0)).1.toAdd
def b (g : LatticeAutomorphism) := (g (pair 0 1)).1.toAdd
def c (g : LatticeAutomorphism) := (g (pair 1 0)).2.toAdd
def d (g : LatticeAutomorphism) := (g (pair 0 1)).2.toAdd

private lemma coord (u v : Z × Z) (m n : ℤ) :
    u ^ m * v ^ n = pair (u.1.toAdd*m+v.1.toAdd*n) (u.2.toAdd*m+v.2.toAdd*n) := by
  apply Prod.ext
  · change u.1 ^ m * v.1 ^ n = ofAdd _
    rw [ofAdd_add,Int.ofAdd_mul,Int.ofAdd_mul]
    rfl
  change u.2 ^ m * v.2 ^ n = ofAdd _
  rw [ofAdd_add,Int.ofAdd_mul,Int.ofAdd_mul]
  rfl

lemma columns (g : LatticeAutomorphism) (m n : ℤ) :
    g (pair m n) = pair (a g*m+b g*n) (c g*m+d g*n) := by
  have e : pair m n = pair 1 0 ^ m * pair 0 1 ^ n := by
    rw [coord]
    simp [pair]
  rw [e,map_mul,map_zpow,map_zpow]
  exact coord _ _ _ _

def readout (g : LatticeAutomorphism) := ((a g,c g),(b g,d g))

lemma faithful : Function.Injective readout := by
  intro g k h
  unfold readout at h
  obtain ⟨l,r⟩ := Prod.mk.inj h
  obtain ⟨ha,hc⟩ := Prod.mk.inj l
  obtain ⟨hb,hd⟩ := Prod.mk.inj r
  apply MulEquiv.ext
  rintro ⟨m,n⟩
  change g (pair m.toAdd n.toAdd) = k (pair m.toAdd n.toAdd)
  rw [columns,columns k,ha,hb,hc,hd]

lemma entries (m n : ℤ) :
    Continuous fun f : Fix =>
      (((p158_l39 f) (pair m n)).1.toAdd,((p158_l39 f) (pair m n)).2.toAdd) := by
  let curve : C(Circle,Torus) := ⟨fun z => (z^m,z^n),by fun_prop⟩
  let path := (wind m).prod (wind n)
  have h : Continuous (fun z : Fix × Circle => z.1.val (curve z.2)) :=
    evalContinuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (curve.continuous.comp continuous_snd))
  let A (f : Fix) : CircleMaps := ⟨fun z => (f.val (curve z)).1,by fun_prop⟩
  let B (f : Fix) : CircleMaps := ⟨fun z => (f.val (curve z)).2,by fun_prop⟩
  have ha : Continuous A := continuous_of_continuous_uncurry _ h.fst
  have hb : Continuous B := continuous_of_continuous_uncurry _ h.snd
  refine ((theorem_6_4_10.comp ha).prodMk (theorem_6_4_10.comp hb)).congr fun f => ?_
  have e : (p154_l36 1).symm (pair m n) = ⟦path⟧ :=
    (p154_l36 1).symm_apply_eq.mpr (p155_l12 m n).symm
  unfold p158_l39 windAt
  simp only [MulEquiv.trans_apply,e]
  exact Prod.ext (congrArg Degree (close_unique ((path.map f.val.continuous).map continuous_fst)
    (A f) (fun _ => rfl)).symm) (congrArg Degree
      (close_unique ((path.map f.val.continuous).map continuous_snd) (B f) (fun _ => rfl)).symm)

theorem p158_l40 : Continuous p158_l39 ∧
    ∀ f g : Fix, p158_l39 (compose f g) = (p158_l39 f).trans (p158_l39 g) := by
  letI : Nonempty LatticeAutomorphism := ⟨MulEquiv.refl _⟩
  have h : Continuous (readout ∘ p158_l39) := (entries 1 0).prodMk (entries 0 1)
  have k : Continuous (Function.invFun readout) := continuous_of_discreteTopology
  exact ⟨(k.comp h).congr (fun f => Function.leftInverse_invFun faithful (p158_l39 f)),comp⟩

def realize (g : LatticeAutomorphism) := matrixMap (a g) (b g) (c g) (d g)

lemma undo (g : LatticeAutomorphism) (z : Torus) : realize g.symm (realize g z) = z := by
  have u := (columns g.symm (a g) (c g)).symm.trans (g.symm_apply_apply (pair 1 0))
  have v := (columns g.symm (b g) (d g)).symm.trans (g.symm_apply_apply (pair 0 1))
  have l := congrArg (fun t : Z × Z => t.1.toAdd) u
  have r := congrArg (fun t : Z × Z => t.2.toAdd) u
  have s := congrArg (fun t : Z × Z => t.1.toAdd) v
  have t := congrArg (fun t : Z × Z => t.2.toAdd) v
  dsimp [pair] at l r s t
  unfold realize
  rw [matrix_comp,
    show a g * a g.symm + c g * b g.symm = 1 by linear_combination l,
    show b g * a g.symm + d g * b g.symm = 0 by linear_combination s,
    show a g * c g.symm + c g * d g.symm = 0 by linear_combination r,
    show b g * c g.symm + d g * d g.symm = 1 by linear_combination t]
  simp [matrixMap]

def lift (g : LatticeAutomorphism) : Fix :=
  ⟨{ toFun := realize g
     invFun := realize g.symm
     left_inv := undo g
     right_inv := undo g.symm
     continuous_toFun := (realize g).continuous
     continuous_invFun := (realize g.symm).continuous },
    by change realize g 1 = 1; simp [realize,matrixMap]⟩

lemma section_law (g : LatticeAutomorphism) : p158_l39 (lift g) = g := by
  apply MulEquiv.ext
  rintro ⟨m,n⟩
  change p158_l39 (lift g) (pair m.toAdd n.toAdd) = g (pair m.toAdd n.toAdd)
  rw [columns g]
  unfold p158_l39 windAt
  simp only [MulEquiv.trans_apply,show (p154_l36 1).symm (pair m.toAdd n.toAdd) =
    ⟦(wind m.toAdd).prod (wind n.toAdd)⟧ from
      (p154_l36 1).symm_apply_eq.mpr (p155_l12 _ _).symm]
  exact p159_l07 (a g) (b g) (c g) (d g) m.toAdd n.toAdd

abbrev Kernel := {f : Fix // p158_l39 f = MulEquiv.refl _}
def split : Fix ≃ₜ LatticeAutomorphism × Kernel where
  toFun f := (p158_l39 f,⟨compose f (lift (p158_l39 f).symm),by rw [comp,section_law]; simp⟩)
  invFun z := compose z.2.val (lift z.1)
  left_inv f := Subtype.ext (Homeomorph.ext fun z => undo (p158_l39 f).symm (f.val z))
  right_inv z := by
    have h : p158_l39 (compose z.2.val (lift z.1)) = z.1 := by
      rw [comp,z.2.property,section_law]; rfl
    apply Prod.ext h
    apply Subtype.ext
    change compose (compose z.2.val (lift z.1)) (lift (p158_l39 _).symm) = z.2.val
    rw [h]
    exact Subtype.ext (Homeomorph.ext fun t => undo z.1 (z.2.val.val t))
  continuous_toFun := by
    have inv : Continuous (fun g : LatticeAutomorphism => lift g.symm) := continuous_of_discreteTopology
    exact p158_l40.1.prodMk ((continuousCompose.comp
      (continuous_id.prodMk (inv.comp p158_l40.1))).subtype_mk _)
  continuous_invFun := continuousCompose.comp ((continuous_subtype_val.comp continuous_snd).prodMk
    ((show Continuous lift from continuous_of_discreteTopology).comp continuous_fst))

def p159_l09 : (Torus ≃ₜ Torus) ≃ₜ Torus × LatticeAutomorphism × Kernel :=
  p158_l36.trans ((Homeomorph.refl Torus).prodCongr split)
end Lattice

abbrev ContinuousLatticeAction := Lattice.p158_l40
abbrev TorusHomeomorphismFactors := Lattice.p159_l09

end Laures.ABasicCourseInTopology.Chapter07

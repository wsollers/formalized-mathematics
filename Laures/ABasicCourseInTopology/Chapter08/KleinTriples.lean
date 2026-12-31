import Laures.ABasicCourseInTopology.Chapter08.KleinMotions
import Laures.ABasicCourseInTopology.Chapter08.ThreeSheets

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Chapter02 Chapter05 Chapter06 KleinMotions

namespace KleinTriples
attribute [local instance] KleinMotions.paths KleinMotions.localPaths

abbrev Plane := ℝ × ℝ
abbrev base := planeProjection (0,0)
abbrev mark : Fiber planeProjection base := ⟨(0,0),rfl⟩
abbrev Loop := FundamentalGroup Klein base
abbrev motion := p187_l09 example_8_5_12_klein mark
def a : Loop := motion.symm across
def b : Loop := motion.symm up

lemma loopWord (g : Loop) : ∃ n m : ℤ, g = b ^ n * a ^ m := by
  obtain ⟨n,m,h⟩ := KleinMotions.generate (motion g)
  refine ⟨n,m,motion.injective ?_⟩
  rw [h,map_mul,map_zpow,map_zpow,b,a,motion.apply_symm_apply,motion.apply_symm_apply]

lemma generators (H : Subgroup Loop) (ha : a ∈ H) (hb : b ∈ H) (g : Loop) : g ∈ H := by
  obtain ⟨n,m,word⟩ := loopWord g
  rw [word]
  exact H.mul_mem (H.zpow_mem hb n) (H.zpow_mem ha m)

lemma relation : b * (a * b) = a := by
  apply motion.injective
  rw [map_mul,map_mul,a,b,motion.apply_symm_apply,motion.apply_symm_apply,slide,mul_inv_cancel_left]

def stretchA : Plane ≃ₜ Plane where
  toFun z := (3*z.1,z.2)
  invFun z := (z.1/3,z.2)
  left_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> ring
  right_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def stretchB : Plane ≃ₜ Plane where
  toFun z := (z.1,3*z.2)
  invFun z := (z.1,z.2/3)
  left_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> ring
  right_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

-- Both stretches send each old deck move to a deck move. Factor the
-- stretched plane cover by the old moves, recovering the original Klein
-- bottle as the intermediate space, not just an abstract set of labels.
structure Model (s : Plane ≃ₜ Plane) where
  p : Klein → Klein
  cover : Covering p
  formula : ∀ x, p (planeProjection x) = planeProjection (s x)

def descend (s : Plane ≃ₜ Plane)
    (ha : ∀ x, planeProjection (s (across.val x)) = planeProjection (s x))
    (hb : ∀ x, planeProjection (s (up.val x)) = planeProjection (s x)) : Model s := by
  let q := planeProjection ∘ s
  have cov : Covering q := example_8_5_12_klein.1.comp_homeomorph s
  have included (g : Deck planeProjection) : g.val ∈ Deck q := by
    obtain ⟨n,m,rfl⟩ := KleinMotions.generate g
    exact (Deck q).mul_mem ((Deck q).zpow_mem (show up.val ∈ Deck q from hb) n)
      ((Deck q).zpow_mem (show across.val ∈ Deck q from ha) m)
  let H := (Deck planeProjection).comap (Deck q).subtype
  have same (x y : Plane) : project H x = project H y ↔ planeProjection x = planeProjection y := by
    constructor
    · intro eq
      obtain ⟨g,rfl⟩ := Quotient.exact eq
      have h : g.val.val ∈ Deck planeProjection := g.property
      exact h y
    intro eq
    obtain ⟨g,hg⟩ := (p185_l34 example_8_5_12_klein).2.2 (planeProjection y) ⟨y,rfl⟩ ⟨x,eq⟩
    let k : H := ⟨⟨g.val,included g⟩,g.property⟩
    exact Quotient.sound ⟨k,hg⟩
  let e := equalFiberHomeomorph (p096_l26 H) (example_8_5_12_klein.1.isQuotientMap planeOnto) same
  let f := intermediateProjection cov H
  refine ⟨f ∘ e.choose.symm,(theorem_8_5_6_factor cov H).1.comp_homeomorph e.choose.symm,?_⟩
  intro x
  change f (e.choose.symm (planeProjection x)) = _
  exact congrArg f ((congrArg e.choose.symm (e.choose_spec x).symm).trans
    (e.choose.symm_apply_apply _))

def left : Model stretchA := descend stretchA (by
  rintro ⟨x,y⟩
  change planeProjection (3*(x+1/2),-y) = planeProjection (3*x,y)
  rw [show 3*(x+1/2) = 3*x+1/2+1/2+1/2 by ring]
  have h := (across * across * across : Deck planeProjection).property (3*x,y)
  change planeProjection (3*x+1/2+1/2+1/2,-(-(-y))) = planeProjection (3*x,y) at h
  rwa [neg_neg] at h)
  (fun x => (figure_8_9 (3*x.1) x.2).1)

def right : Model stretchB := descend stretchB (by
  rintro ⟨x,y⟩
  change planeProjection (x+1/2,3*(-y)) = planeProjection (x,3*y)
  rw [mul_neg]
  exact (figure_8_9 x (3*y)).2) (by
  rintro ⟨x,y⟩
  change planeProjection (x,3*(y+1)) = planeProjection (x,3*y)
  rw [show 3*(y+1) = 3*y+1+1+1 by ring]
  exact (up * up * up : Deck planeProjection).property (x,3*y))

variable {s : Plane ≃ₜ Plane}
abbrev Model.object (M : Model s) : Cover.{0,0} Klein :=
  {total := Klein, p := M.p, covering := M.cover}

def Model.sheet (M : Model s) (g : Deck planeProjection) : Fiber M.p base :=
  ⟨planeProjection (s.symm (g.val (0,0))),by
    change M.p (planeProjection (s.symm (g.val (0,0)))) = base
    rw [M.formula,s.apply_symm_apply]
    exact g.property (0,0)⟩

lemma transport (M : Model s) (g : Deck planeProjection) (l : Loop) :
    M.cover.monodromy l (M.sheet g) = M.sheet (g * (motion l)⁻¹) := by
  let U : Cover.{0,0} Klein := {total := Plane, p := planeProjection, covering := example_8_5_12_klein.1}
  let f : OverMap U M.object := ⟨⟨planeProjection ∘ s.symm ∘ g.val,
    example_8_5_12_klein.1.continuous.comp (s.symm.continuous.comp g.val.continuous)⟩,by
      intro x
      change M.p (planeProjection (s.symm (g.val x))) = planeProjection x
      rw [M.formula,s.apply_symm_apply]
      exact g.property x⟩
  refine (p175_l14 (P := U) (Q := M.object) f l mark).trans (Subtype.ext ?_)
  exact congrArg f.val (p187_l22 example_8_5_12_klein mark l).symm

-- A transitive action cannot leave any additional sheets once the two
-- generators permute this finite list. No degree assumption is needed.
private lemma allSheets (M : Model s) (r : SheetLabel → Fiber M.p base)
    {u v : SheetMap} (hu : Function.Surjective u) (hv : Function.Surjective v)
    (ha : ∀ i, M.cover.monodromy a (r i) = r (u i))
    (hb : ∀ i, M.cover.monodromy b (r i) = r (v i)) : Function.Surjective r := by
  letI := M.cover.fundamentalGroupMulAction base
  let H : Subgroup Loop := {
    carrier := {g | ∀ x : Fiber M.p base, g • x ∈ Set.range r ↔ x ∈ Set.range r}
    one_mem' := fun x => by rw [one_smul]
    mul_mem' := fun hg hk x => by rw [mul_smul]; exact (hg _).trans (hk x)
    inv_mem' := fun {g} hg x => by simpa only [smul_inv_smul] using (hg (g⁻¹ • x)).symm }
  have saves (g : Loop) (w : SheetMap) (onto : Function.Surjective w)
      (action : ∀ i, g • r i = r (w i)) : g ∈ H := by
    intro x
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨i,rfl⟩ := onto j
      exact ⟨i,MulAction.injective g ((action i).trans hj)⟩
    rintro ⟨i,rfl⟩
    exact ⟨w i,(action i).symm⟩
  intro y
  obtain ⟨l,h⟩ := (theorem_8_3_5_orbit M.cover (r 0) y).mpr (PathConnectedSpace.joined _ _)
  have keep : ∀ x : Fiber M.p base, l • x ∈ Set.range r ↔ x ∈ Set.range r :=
    generators H (saves a u hu ha) (saves b v hv hb) l
  rw [← h]
  exact (keep (r 0)).mpr ⟨0,rfl⟩

private lemma distinct {X : Type} (r : SheetLabel → X) (f : X → X)
    (rotate : ∀ i, f (r i) = r (cycle i)) (different : r 1 ≠ r 0) :
    Function.Injective r := by
  have next : r 2 ≠ r 1 := fun h => different (by
    have e := congrArg f (congrArg f h)
    rw [rotate,rotate,rotate,rotate] at e
    exact e)
  have last : r 0 ≠ r 2 := fun h => different (by
    have e := congrArg f h
    rw [rotate,rotate] at e
    exact e)
  intro i j
  fin_cases i <;> fin_cases j <;> first
    | exact fun _ => rfl
    | exact fun e => (different e).elim
    | exact fun e => (different e.symm).elim
    | exact fun e => (next e).elim
    | exact fun e => (next e.symm).elim
    | exact fun e => (last e).elim
    | exact fun e => (last e.symm).elim

private def table (M : Model s) (r : SheetLabel → Fiber M.p base) {u v : SheetMap}
    (hu : Function.Surjective u) (hv : Function.Surjective v)
    (ha : ∀ i, M.cover.monodromy a (r i) = r (u i))
    (hb : ∀ i, M.cover.monodromy b (r i) = r (v i))
    (inj : Function.Injective r) : Diagram M.object a b u v := by
  let e := Equiv.ofBijective r ⟨inj,allSheets M r hu hv ha hb⟩
  refine ⟨e.symm,?_,?_⟩
  · intro x
    obtain ⟨i,rfl⟩ := e.surjective x
    exact (congrArg e.symm (ha i)).trans ((e.symm_apply_apply _).trans
      (congrArg u (e.symm_apply_apply i)).symm)
  intro x
  obtain ⟨i,rfl⟩ := e.surjective x
  exact (congrArg e.symm (hb i)).trans ((e.symm_apply_apply _).trans
    (congrArg v (e.symm_apply_apply i)).symm)

private def reps (g : Deck planeProjection) (i : SheetLabel) : Deck planeProjection :=
  if i = 0 then 1 else if i = 1 then g else g * g

private lemma back (y : ℝ) : planeProjection (-1/2,y) = planeProjection (0,-y) := by
  have h := (figure_8_9 (-1/2) y).2
  rw [show (-1:ℝ)/2 + 1/2 = 0 by norm_num] at h
  exact h.symm

def leftDiagram : example_8_3_2_left left.object a b := by
  let r := fun i => left.sheet (reps across⁻¹ i)
  have ha (i) : left.cover.monodromy a (r i) = r (cycle i) := by
    unfold r
    rw [transport,a,motion.apply_symm_apply]
    apply Subtype.ext
    fin_cases i
    · rfl
    · rfl
    · change planeProjection (((0-1/2-1/2-1/2)/3),-(-(-0))) = planeProjection (0/3,0)
      have h := back 0
      norm_num at h ⊢
      exact h
  have hb (i) : left.cover.monodromy b (r i) = r i := by
    unfold r
    rw [transport,b,motion.apply_symm_apply]
    apply Subtype.ext
    fin_cases i
    · change planeProjection (0/3,0-1) = planeProjection (0/3,0)
      exact (up⁻¹ : Deck planeProjection).property (0/3,0)
    · change planeProjection ((0-1/2)/3,-(0-1)) = planeProjection ((0-1/2)/3,-0)
      have h := (figure_8_9 ((0-1/2)/3) 0).1
      norm_num at h ⊢
      exact h
    · change planeProjection ((0-1/2-1/2)/3,-(-(0-1))) =
        planeProjection ((0-1/2-1/2)/3,-(-0))
      rw [neg_neg,neg_neg]
      exact (up⁻¹ : Deck planeProjection).property ((0-1/2-1/2)/3,0)
  refine table left r (u := cycle) (v := id) (by unfold Function.Surjective; decide)
    Function.surjective_id ha hb (distinct r (left.cover.monodromy a) ha ?_)
  intro eq
  have h := congrArg Subtype.val eq
  change planeProjection ((0-1/2)/3,-0) = planeProjection (0/3,0) at h
  rw [zero_div] at h
  obtain ⟨n,m,e⟩ := originFiber _ h
  have h' : ((0:ℝ)-1/2)/3 = (m:ℝ)/2 := congrArg Prod.fst e
  have bound : -1 < m ∧ m < 0 := by
    exact_mod_cast (show (-1:ℝ) < m ∧ (m:ℝ) < 0 by constructor <;> linarith)
  omega

def rightDiagram : example_8_3_2_right right.object a b := by
  let r := fun i => right.sheet (reps up i)
  have ha (i) : right.cover.monodromy a (r i) = r (swapLastTwo i) := by
    unfold r
    rw [transport,a,motion.apply_symm_apply]
    apply Subtype.ext
    fin_cases i
    · change planeProjection (0-1/2,-0/3) = planeProjection (0,0/3)
      have h := back 0
      norm_num at h ⊢
      exact h
    · change planeProjection (0-1/2,(-0+1)/3) = planeProjection (0,(0+1+1)/3)
      have h := (back (1/3)).trans (figure_8_9 0 (-(1/3))).1.symm
      norm_num at h ⊢
      exact h
    · change planeProjection (0-1/2,(-0+1+1)/3) = planeProjection (0,(0+1)/3)
      have h := (back (2/3)).trans (figure_8_9 0 (-(2/3))).1.symm
      norm_num at h ⊢
      exact h
  have hb (i) : right.cover.monodromy b (r i) = r (inverseCycle i) := by
    unfold r
    rw [transport,b,motion.apply_symm_apply]
    apply Subtype.ext
    fin_cases i
    · change planeProjection (0,(0-1)/3) = planeProjection (0,(0+1+1)/3)
      have h := (figure_8_9 0 (-1/3)).1.symm
      norm_num at h ⊢
      exact h
    · change planeProjection (0,(0-1+1)/3) = planeProjection (0,0/3)
      norm_num
    · change planeProjection (0,(0-1+1+1)/3) = planeProjection (0,(0+1)/3)
      norm_num
  have turn (i) : right.cover.monodromy b (right.cover.monodromy b (r i)) = r (cycle i) := by
    rw [hb,hb]; fin_cases i <;> rfl
  refine table right r (u := swapLastTwo) (v := inverseCycle)
    (by unfold Function.Surjective; decide) (by unfold Function.Surjective; decide)
    ha hb (distinct r (fun x => right.cover.monodromy b (right.cover.monodromy b x)) turn ?_)
  intro eq
  have h := congrArg Subtype.val eq
  change planeProjection (0,(0+1)/3) = planeProjection (0,0/3) at h
  rw [zero_div] at h
  obtain ⟨n,m,e⟩ := originFiber _ h
  have h' : ((0:ℝ)+1)/3 = (n:ℝ) := congrArg Prod.snd e
  have bound : 0 < n ∧ n < 1 := by
    exact_mod_cast (show (0:ℝ) < n ∧ (n:ℝ) < 1 by constructor <;> linarith)
  omega

end KleinTriples
open KleinTriples

theorem figure_8_7 :
    (∀ z, left.p (planeProjection z) = planeProjection (3*z.1,z.2)) ∧
    (∀ z, right.p (planeProjection z) = planeProjection (z.1,3*z.2)) ∧
    Nonempty (example_8_3_2_left left.object a b) ∧
    Nonempty (example_8_3_2_right right.object a b) :=
  ⟨left.formula,right.formula,⟨leftDiagram⟩,⟨rightDiagram⟩⟩
abbrev GeometricKleinTriples := figure_8_7

end Laures.ABasicCourseInTopology.Chapter08

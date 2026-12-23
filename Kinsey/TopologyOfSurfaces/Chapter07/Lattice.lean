import Kinsey.TopologyOfSurfaces.Chapter07.Coordinates
import Kinsey.TopologyOfSurfaces.Chapter03.Wrapping

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter03 Chapter06 Set
noncomputable section

abbrev Row := Chain ℤ
def step : Row →ₗ[ℤ] Row := definition_6_7 (fun i => atom (i+1) - atom i)
def mass : Row →ₗ[ℤ] ℤ := definition_6_7 (fun _ => 1)

lemma step_inj (x : Row) (h : step x = 0) : x = 0 := by
  ext i
  let cut : Row →ₗ[ℤ] ℤ := definition_6_7 (fun j => if i < j then 1 else 0)
  have eq : cut.comp step = Finsupp.lapply i := by
    apply cells_ext
    intro j
    rw [LinearMap.comp_apply,step,onAtom,map_sub]
    change cut (atom (j+1)) - cut (atom j) = atom j i
    simp only [cut,onAtom]
    rw [atom,Finsupp.single_apply]
    split_ifs <;> omega
  have ht := LinearMap.congr_fun eq x
  rw [LinearMap.comp_apply,h,map_zero] at ht
  exact ht.symm

lemma mass_step (x : Row) : mass (step x) = 0 :=
  onGenerators (mass.comp step) (by intro i; simp [step,mass]) x

lemma rowRead : Reads (0 : Row →ₗ[ℤ] Null) step mass := by
  let q := (LinearMap.range step).mkQ
  have same (i : ℤ) : q (atom (i+1)) = q (atom i) :=
    (Submodule.Quotient.eq _).mpr ⟨atom i,by simp [step]⟩
  have eq (i : ℤ) : q (atom i) = q (atom 0) := by
    induction i using Int.inductionOn' (b := 0) with
    | zero => rfl
    | succ i _ ih => exact (same i).trans ih
    | pred i _ ih =>
      have e := same (i-1)
      rw [sub_add_cancel] at e
      exact e.symm.trans ih
  have eq' : q = (LinearMap.id.smulRight (q (atom 0))).comp mass := by
    apply cells_ext
    intro i
    change q (atom i) = mass (atom i) • q (atom 0)
    rw [mass,onAtom]
    exact (eq i).trans (one_smul ℤ _).symm
  refine ⟨fun _ => rfl,fun z => ⟨z • atom 0,rfl,by simp [mass]⟩,fun x _ => ⟨?_,?_⟩⟩
  · intro zeroMass
    have zeroClass : q x = 0 := by
      rw [eq']
      change mass x • q (atom 0) = 0
      rw [zeroMass]
      exact zero_smul ℤ _
    exact (Submodule.Quotient.mk_eq_zero _).mp zeroClass
  · rintro ⟨y,rfl⟩
    exact mass_step _

theorem exercise_7_6_cells (n : ℤ) :
    Wrap n = 1 ∧ Wrap '' Ioo (n:ℝ) (n+1) = {1}ᶜ ∧ InjOn Wrap (Ioo (n:ℝ) (n+1)) := by
  have hn := p057_l18.2.2.2.2 n
  refine ⟨hn,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨u,⟨ha,hb⟩,rfl⟩ he
      obtain ⟨k,hk⟩ := (p059_l08 n u).mp (hn.trans he.symm)
      have h1 : (0:ℝ) < k := by linarith
      have h2 : (k:ℝ) < 1 := by linarith
      norm_cast at h1 h2
      omega
    · intro hz
      obtain ⟨t,ht⟩ := loop_surj z
      change Wrap t.val = z at ht
      have a : 0 < t.val := t.property.1.lt_of_ne (by
        intro h; apply hz; rw [← ht,← h,p057_l18.1]; exact mem_singleton _)
      have b : t.val < 1 := t.property.2.lt_of_ne (by
        intro h; apply hz; rw [← ht,h,p057_l18.2.2.2.1]; exact mem_singleton _)
      exact ⟨t.val+n,⟨by linarith,by linarith⟩,(p059_l17 _ n).trans ht⟩
  · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ h
    obtain ⟨k,hk⟩ := (p059_l08 x y).mp h
    have a : (-1:ℝ) < k := by linarith
    have b : (k:ℝ) < 1 := by linarith
    norm_cast at a b
    simpa [show k = 0 by omega] using hk.symm
abbrev IntegerSubdivisionWraps := exercise_7_6_cells

theorem exercise_7_6 :
    Carries step (0 : Null →ₗ[ℤ] Row) (0 : Row →ₗ[ℤ] Null)
      (0 : ℤ →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] ℤ) LinearMap.id mass 0 ∧
    Carries (0 : Row →ₗ[ℤ] Null) step mass (0 : ℤ →ₗ[ℤ] Null)
      (0 : ℤ →ₗ[ℤ] ℤ) LinearMap.id mass LinearMap.id := by
  refine ⟨⟨vanishRead _ step_inj,freeRead _ _ _,fun x h => ⟨rfl,?_⟩⟩,
    ⟨rowRead,freeRead _ _ _,fun _ _ => ⟨rfl,rfl⟩⟩⟩
  simp [step_inj x h]
abbrev NoFiniteLoopAboveCircle := exercise_7_6

def tubeEdge : Row × Row →ₗ[ℤ] Row := step.comp (LinearMap.snd ℤ Row Row)
def tubeFace : Row →ₗ[ℤ] Row × Row := step.prod 0
def tubeLoop : Row × Row →ₗ[ℤ] ℤ := mass.comp (LinearMap.fst ℤ Row Row)
def tubeMap : Row × Row →ₗ[ℤ] Pair :=
  tubeLoop.prod (mass.comp (LinearMap.snd ℤ Row Row))
def circleAxis : ℤ →ₗ[ℤ] Pair := LinearMap.inl ℤ ℤ ℤ

theorem exercise_7_12_action :
    Carries tubeFace (0 : Null →ₗ[ℤ] Row) (0 : Row →ₗ[ℤ] Null)
      (0 : ℤ →ₗ[ℤ] Pair) (0 : Null →ₗ[ℤ] ℤ) LinearMap.id mass 0 ∧
    Carries tubeEdge tubeFace tubeLoop (0 : Pair →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] Pair)
      LinearMap.id tubeMap circleAxis ∧
    Carries (0 : Row →ₗ[ℤ] Null) tubeEdge mass (0 : ℤ →ₗ[ℤ] Null)
      (0 : Pair →ₗ[ℤ] ℤ) LinearMap.id mass LinearMap.id := by
  have inj (x) (h : tubeFace x = 0) : x = 0 := step_inj x (congrArg Prod.fst h)
  refine ⟨⟨vanishRead _ inj,freeRead _ _ _,fun x hx => ⟨rfl,?_⟩⟩,
    ⟨⟨?_,?_,?_⟩,freeRead _ _ _,?_⟩,
    ⟨⟨fun _ => rfl,rowRead.onto,?_⟩,freeRead _ _ _,fun _ _ => ⟨rfl,rfl⟩⟩⟩
  · simp [inj x hx]
  · exact fun _ => map_zero step
  · intro a
    obtain ⟨x,_,h⟩ := rowRead.onto a
    exact ⟨(x,0),map_zero step,h⟩
  · rintro ⟨x,y⟩ h
    obtain rfl := step_inj y h
    change mass x = 0 ↔ _
    rw [rowRead.kernel x rfl]
    exact ⟨fun ⟨z,hz⟩ => ⟨z,Prod.ext hz rfl⟩,fun ⟨z,hz⟩ => ⟨z,congrArg Prod.fst hz⟩⟩
  · rintro ⟨x,y⟩ hy
    obtain rfl := step_inj y hy
    exact ⟨rfl,Prod.ext rfl (map_zero mass)⟩
  · intro x _
    rw [rowRead.kernel x rfl]
    exact ⟨fun ⟨z,hz⟩ => ⟨(0,z),hz⟩,fun ⟨z,hz⟩ => ⟨z.2,hz⟩⟩
abbrev InfiniteTubeRetainsFirstLoop := exercise_7_12_action

end
end Kinsey.TopologyOfSurfaces.Chapter07

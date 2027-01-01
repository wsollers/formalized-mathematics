import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Topology.Category.TopCat.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Set Topology MeasureTheory CategoryTheory
open scoped unitInterval ENNReal

universe u

/-- Labelings of the open interval by group elements. Two are close when they agree
outside a set of small measure. -/
def Labeling (G : Type u) := Ioo (0:ℝ) 1 → G

namespace Labeling
variable {G H : Type u}

def differ (f g : Labeling G) : Set ℝ := Subtype.val '' {s | f s ≠ g s}
lemma differ_sub (f g : Labeling G) : differ f g ⊆ Ioo 0 1 := by
  rintro _ ⟨s,-,rfl⟩
  exact s.property

instance : PseudoEMetricSpace (Labeling G) where
  edist f g := volume (differ f g)
  edist_self f := by
    change volume (Subtype.val '' {s | f s ≠ f s}) = 0
    simp
  edist_comm f g := by
    change volume (Subtype.val '' {s | f s ≠ g s}) = volume (Subtype.val '' {s | g s ≠ f s})
    simp only [ne_comm]
  edist_triangle f g h := by
    refine (measure_mono ?_).trans (measure_union_le (differ f g) (differ g h))
    rintro _ ⟨s,hs,rfl⟩
    by_cases k : f s = g s
    · exact .inr ⟨s,fun l => hs (k.trans l),rfl⟩
    · exact .inl ⟨s,k,rfl⟩

lemma dist_def (f g : Labeling G) : edist f g = volume (differ f g) := rfl

section Group
variable [Group G] [Group H]

def unit : Labeling G := fun _ => 1

/-- Erase the labels before time `t`. -/
def erase (t : I) (f : Labeling G) : Labeling G := fun s => if s.val < t then 1 else f s

lemma erase_lipschitz : LipschitzWith 2 fun p : I × Labeling G => erase p.1 p.2 := by
  intro p q
  have sub : differ (erase p.1 p.2) (erase q.1 q.2) ⊆ uIcc (p.1:ℝ) q.1 ∪ differ p.2 q.2 := by
    rintro _ ⟨s,hs,rfl⟩
    by_cases a : s.val < p.1 <;> by_cases b : s.val < q.1
    · exact absurd (by simp [erase,a,b]) hs
    · exact .inl (mem_uIcc.mpr (.inr ⟨not_lt.mp b,a.le⟩))
    · exact .inl (mem_uIcc.mpr (.inl ⟨not_lt.mp a,b.le⟩))
    · exact .inr ⟨s,by simpa [erase,a,b] using hs,rfl⟩
  have one : volume (uIcc (p.1:ℝ) q.1) = edist p.1 q.1 := by
    rw [Real.volume_interval,Subtype.edist_eq,edist_dist,Real.dist_eq,abs_sub_comm]
  calc edist (erase p.1 p.2) (erase q.1 q.2) ≤ volume (uIcc (p.1:ℝ) q.1 ∪ differ p.2 q.2) := measure_mono sub
    _ ≤ volume (uIcc (p.1:ℝ) q.1) + volume (differ p.2 q.2) := measure_union_le _ _
    _ ≤ edist p q + edist p q := by
      rw [one,← dist_def]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = ((2:NNReal):ℝ≥0∞) * edist p q := by rw [← two_mul]; rfl

instance : ContractibleSpace (Labeling G) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨unit,⟨⟨⟨fun p => erase p.1 p.2,erase_lipschitz.continuous⟩,fun f => ?_,fun f => ?_⟩⟩⟩
  · funext s
    exact if_neg (not_lt.mpr s.property.1.le)
  · funext s
    exact if_pos s.property.2

instance : MulAction G (Labeling G) where
  smul g f := fun s => g * f s
  one_smul f := funext fun s => one_mul (f s)
  mul_smul g h f := funext fun s => mul_assoc g h (f s)

lemma smul_apply (g : G) (f : Labeling G) (s : Ioo (0:ℝ) 1) : (g • f) s = g * f s := rfl

lemma far {g : G} (hg : g ≠ 1) (f : Labeling G) : edist (g • f) f = 1 := by
  have : differ (g • f) f = Ioo 0 1 := by
    refine (differ_sub _ _).antisymm fun s hs => ⟨⟨s,hs⟩,fun h => hg ?_,rfl⟩
    exact mul_eq_right.mp h
  rw [dist_def,this,Real.volume_Ioo]
  norm_num

def push (φ : G →* H) (f : Labeling G) : Labeling H := fun s => φ (f s)
def through (φ : G →* H) : C(Labeling G,Labeling H) where
  toFun := push φ
  continuous_toFun := by
    have : LipschitzWith 1 (push φ) := by
      intro f g
      rw [ENNReal.coe_one,one_mul]
      refine measure_mono ?_
      rintro _ ⟨s,hs,rfl⟩
      exact ⟨s,fun k => hs (congrArg φ k),rfl⟩
    exact this.continuous

lemma through_smul (φ : G →* H) (g : G) (f : Labeling G) :
    through φ (g • f) = φ g • through φ f := funext fun s => φ.map_mul g (f s)
lemma through_unit (φ : G →* H) : through φ unit = unit := funext fun _ => φ.map_one

end Group
end Labeling

open Labeling

/-- Labelings up to left translation. -/
abbrev Delooping (G : Type u) [Group G] := MulAction.orbitRel.Quotient G (Labeling G)

namespace Delooping
variable {G H : Type u} [Group G] [Group H]

def proj : Labeling G → Delooping G := Quotient.mk _
def base : Delooping G := proj unit

theorem covering : IsQuotientCoveringMap (proj (G := G)) G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul g := by
    have : LipschitzWith 1 fun f : Labeling G => g • f := by
      intro f h
      rw [ENNReal.coe_one,one_mul]
      refine measure_mono ?_
      rintro _ ⟨s,hs,rfl⟩
      exact ⟨s,fun k => hs (congrArg (g * ·) k),rfl⟩
    exact this.continuous
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint e := by
    refine ⟨Metric.eball e (1/2),Metric.eball_mem_nhds _ (by simp),fun g => ?_⟩
    rintro ⟨_,⟨f,hf,rfl⟩,hg⟩
    by_contra k
    have a : edist (g • f) f < 1/2+1/2 :=
      (edist_triangle_right _ _ e).trans_lt (ENNReal.add_lt_add hg hf)
    rw [far k,ENNReal.add_halves] at a
    exact lt_irrefl _ a

def start : proj (G := G) ⁻¹' {base} := ⟨unit,rfl⟩

/-- The fundamental group of the delooping is the given group. -/
def group (G : Type u) [Group G] : FundamentalGroup (Delooping G) base ≃* G :=
  (covering.fundamentalGroupEquiv start).trans (MulEquiv.inv' G).symm

lemma proj_smul (g : G) (f : Labeling G) : proj (g • f) = proj f := covering.map_smul g

def loop {g : G} (Γ : Path (unit : Labeling G) (g • unit)) : Path (base : Delooping G) base :=
  (Γ.map covering.continuous).cast rfl (proj_smul g unit).symm

lemma group_loop {g : G} (Γ : Path (unit : Labeling G) (g • unit)) :
    group G (.fromPath ⟦loop Γ⟧) = g⁻¹ := by
  have k : covering.fundamentalGroupToMulOpposite start (.fromPath ⟦loop Γ⟧) = MulOpposite.op g := by
    rw [covering.fundamentalGroupToMulOpposite_apply_eq_Iff]
    exact (congrArg Subtype.val (covering.isCoveringMap.monodromy_eq_of_map_eq (γ := ⟦loop Γ⟧)
      (ex := start) (ey := ⟨g • unit,proj_smul g unit⟩) ⟦Γ⟧ rfl)).symm
  change (MulEquiv.inv' G).symm (covering.fundamentalGroupToMulOpposite start _) = _
  rw [k]
  rfl

def map (φ : G →* H) : C(Delooping G,Delooping H) where
  toFun := Quotient.lift (fun f => proj (through φ f)) fun a b h => by
    obtain ⟨g,rfl⟩ := h
    exact (congrArg proj (through_smul φ g b)).trans (proj_smul _ _)
  continuous_toFun := (covering.continuous.comp (through φ).continuous).quotient_lift _

lemma map_proj (φ : G →* H) (f : Labeling G) : map φ (proj f) = proj (through φ f) := rfl
lemma map_base (φ : G →* H) : map φ base = base := congrArg proj (through_unit φ)

lemma natural (φ : G →* H) (γ : FundamentalGroup (Delooping G) base) :
    group H (FundamentalGroup.mapOfEq (map φ) (map_base φ) γ) = φ (group G γ) := by
  let g := (group G γ)⁻¹
  let Γ : Path (unit : Labeling G) (g • unit) := PathConnectedSpace.somePath _ _
  have e : γ = .fromPath ⟦loop Γ⟧ := (group G).injective (by rw [group_loop,inv_inv])
  let Δ : Path (unit : Labeling H) (φ g • unit) :=
    (Γ.map (through φ).continuous).cast (through_unit φ).symm
      ((through_smul φ g unit).trans (congrArg (φ g • ·) (through_unit φ))).symm
  have m : FundamentalGroup.mapOfEq (map φ) (map_base φ) γ = .fromPath ⟦loop Δ⟧ := by
    rw [e,FundamentalGroup.mapOfEq_apply]
    rfl
  rw [m,group_loop,← map_inv,inv_inv]

/-- The delooping as a functor to spaces. -/
def functor : GrpCat.{u} ⥤ TopCat.{u} where
  obj G := TopCat.of (Delooping G)
  map φ := TopCat.ofHom (map φ.hom)
  map_id G := TopCat.hom_ext (ContinuousMap.ext fun z => by
    induction z using Quotient.ind
    rfl)
  map_comp φ ψ := TopCat.hom_ext (ContinuousMap.ext fun z => by
    induction z using Quotient.ind
    rfl)

end Delooping

/-- Every group is a fundamental group, functorially: there is a functor to based spaces whose
fundamental groups are naturally the given groups. -/
theorem p153_l29 : ∃ (F : GrpCat.{u} ⥤ TopCat.{u}) (b : ∀ G, F.obj G)
    (fixed : ∀ {G H : GrpCat.{u}} (φ : G ⟶ H), (F.map φ).hom (b G) = b H)
    (e : ∀ G : GrpCat.{u}, FundamentalGroup (F.obj G) (b G) ≃* G),
    ∀ {G H : GrpCat.{u}} (φ : G ⟶ H) (γ : FundamentalGroup (F.obj G) (b G)),
      e H (FundamentalGroup.mapOfEq (F.map φ).hom (fixed φ) γ) = φ.hom (e G γ) :=
  ⟨Delooping.functor,fun _ => Delooping.base,fun φ => Delooping.map_base φ.hom,
    fun G => Delooping.group G,fun φ γ => Delooping.natural φ.hom γ⟩
abbrev RealizeGroupsFunctorially := @p153_l29

end Laures.ABasicCourseInTopology.Chapter07

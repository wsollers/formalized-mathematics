import Laures.ABasicCourseInTopology.Chapter03.Components
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Topology Metric NormedSpace
open scoped Classical

private abbrev Plane := ℝ × ℝ
private abbrev punctured : Set Plane := {0}ᶜ
private theorem planeRank : 1 < Module.rank ℝ Plane := by
  simpa [Plane,one_add_one_eq_two] using Cardinal.one_lt_two

private theorem outside (R : ℝ) (hR : 0 < R) : IsPreconnected {x : Plane | R ≤ ‖x‖} := by
  let f : ℝ × Plane → Plane := fun p => p.1 • p.2
  have e : {x : Plane | R ≤ ‖x‖} = f '' (Ici R ×ˢ sphere 0 1) := by
    ext x
    constructor
    · intro hx
      have hn : x ≠ 0 := norm_pos_iff.mp (hR.trans_le hx)
      exact ⟨(‖x‖,normalize x),⟨hx,by simp [mem_sphere,norm_normalize hn]⟩,
        norm_smul_normalize x⟩
    · rintro ⟨⟨r,y⟩,⟨hr,hy⟩,rfl⟩
      have h : ‖y‖ = 1 := by simpa [mem_sphere] using hy
      change R ≤ ‖r • y‖
      rwa [norm_smul,h,mul_one,Real.norm_eq_abs,abs_of_pos (hR.trans_le hr)]
  rw [e]
  exact (isPreconnected_Ici.prod (isPreconnected_sphere planeRank 0 1)).image _
    (continuous_fst.smul continuous_snd).continuousOn

-- The two ends of the punctured plane lie on opposite sides of a compact circle.
private theorem twoEnds (e : Plane ≃ₜ punctured) : False := by
  let F := fun x => ‖(e x).val‖
  have hc : Continuous F := e.continuous.subtype_val.norm
  have hp (x) : 0 < F x := norm_pos_iff.mpr (e x).property
  have hits (r : ℝ) (hr : 0 < r) : ∃ x, F x = r := by
    have hn : ‖((r,0) : Plane)‖ = r := by
      simp [Prod.norm_def,Real.norm_eq_abs,abs_of_pos hr,max_eq_left hr.le]
    obtain ⟨x,hx⟩ := e.surjective ⟨(r,0),norm_pos_iff.mp (hr.trans_eq hn.symm)⟩
    exact ⟨x,by unfold F; rw [hx]; exact hn⟩
  have hk : IsCompact (e ⁻¹' ((Subtype.val : punctured → Plane) ⁻¹' sphere 0 1)) := by
    apply e.isCompact_preimage.mpr
    apply IsInducing.subtypeVal.isCompact_preimage' (isCompact_sphere _ _)
    rw [Subtype.range_val]
    intro x hx
    exact norm_pos_iff.mp (by simpa using
      (show (0 : ℝ) < dist x 0 by rw [mem_sphere.mp hx]; norm_num))
  obtain ⟨R,hR,hsub⟩ := hk.isBounded.subset_ball_lt 0 0
  have hn : (closedBall (0 : Plane) R).Nonempty := ⟨0,mem_closedBall_self hR.le⟩
  obtain ⟨a,_,ha⟩ := (isCompact_closedBall _ _).exists_isMinOn hn hc.continuousOn
  obtain ⟨b,_,hb⟩ := (isCompact_closedBall _ _).exists_isMaxOn hn hc.continuousOn
  obtain ⟨x,hx⟩ := hits (min (F a) 1 / 2) (half_pos (lt_min (hp a) zero_lt_one))
  obtain ⟨y,hy⟩ := hits (F b + 1) (by linarith [hp b])
  have h₁ := min_le_left (F a) 1
  have h₂ := min_le_right (F a) 1
  have hxl : R ≤ ‖x‖ := by
    by_contra! h
    have he : F a ≤ F x := ha (show x ∈ closedBall 0 R by simpa using h.le)
    linarith [hp a]
  have hyl : R ≤ ‖y‖ := by
    by_contra! h
    have he : F y ≤ F b := hb (show y ∈ closedBall 0 R by simpa using h.le)
    linarith
  obtain ⟨z,hz,he⟩ := ((outside R hR).image F hc.continuousOn).Icc_subset
    ⟨x,hxl,rfl⟩ ⟨y,hyl,rfl⟩
    (show (1 : ℝ) ∈ Icc (F x) (F y) by constructor <;> linarith [hp b])
  have hz' : z ∈ ball (0 : Plane) R := hsub (show dist (e z).val 0 = 1 by
    rw [dist_zero_right]; exact he)
  exact (not_lt.mpr hz) (by simpa using hz')

private def movePoint (K : Set Plane) (hc : IsClosed K) (a b : Plane)
    (ha : a ∉ K) (hb : b ∉ K) : ↥(K ∪ {a}) ≃ₜ ↥(K ∪ {b}) := by
  let f (p x : Plane) := if x ∈ K then x else p
  have maps (p q : Plane) (x : ↥(K ∪ {p})) : f q x ∈ K ∪ {q} := by
    unfold f
    split
    · exact Or.inl ‹_›
    · exact Or.inr rfl
  have inv (p q : Plane) (hp : p ∉ K) (hq : q ∉ K) (x : ↥(K ∪ {p})) : f p (f q x) = x.val := by
    rcases x.property with h|h
    · simp [f,h]
    · simp [f,show x.val = p from h,hp,hq]
  have cont (p q : Plane) (hp : p ∉ K) : ContinuousOn (f q) (K ∪ {p}) := by
    rw [continuousOn_union_iff_of_isClosed hc isClosed_singleton]
    exact ⟨continuousOn_id.congr fun x hx => if_pos hx,
      (show ContinuousOn (fun _ : Plane => q) {p} from continuousOn_const).congr
        fun x hx => if_neg (show x ∉ K from (show x = p from hx).symm ▸ hp)⟩
  exact { toFun := fun x => ⟨_,maps a b x⟩
          invFun := fun x => ⟨_,maps b a x⟩
          left_inv := fun x => Subtype.ext (inv a b ha hb x)
          right_inv := fun y => Subtype.ext (inv b a hb ha y)
          continuous_toFun := (cont a b ha).restrict.subtype_mk _
          continuous_invFun := (cont b a hb).restrict.subtype_mk _ }

private def side (T : Set Plane) (s : ℝ) : Set ↥(Tᶜ : Set Plane) :=
  {x | 0 < s * x.val.1}

private theorem sideClopen (T : Set Plane) (hT : ∀ x : Plane, x.1 = 0 → x ∈ T)
    (s : ℝ) (hs : s ≠ 0) : IsClopen (side T s) := by
  refine ⟨?_,isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val.fst)⟩
  have e : side T s = {x : ↥(Tᶜ : Set Plane) | 0 ≤ s * x.val.1} := by
    ext x
    change 0 < s * x.val.1 ↔ 0 ≤ s * x.val.1
    exact ⟨fun h => le_of_lt h,fun h => lt_of_le_of_ne h
      (Ne.symm (mul_ne_zero hs (fun h => x.property (hT _ h))))⟩
  rw [e]
  exact isClosed_le continuous_const (continuous_const.mul continuous_subtype_val.fst)

private def chart (T D : Set Plane) (s : ℝ) (hs : s * s = 1)
    (h : ∀ p : Plane, (s * Real.exp p.1,p.2) ∉ T ↔ p ∈ D) : D ≃ₜ side T s := by
  let j := fun p : Plane => (s * Real.exp p.1,p.2)
  let k := fun x : side T s => (Real.log (s * x.val.val.1),x.val.val.2)
  have e (x : side T s) : j (k x) = x.val.val := by
    unfold j k
    simp only [Real.exp_log (show 0 < s * x.val.val.1 from x.property),← mul_assoc,hs,
      one_mul,Prod.mk.eta]
  have hk (x : side T s) : k x ∈ D := (h _).mp (show j (k x) ∉ T by rw [e]; exact x.val.property)
  have hj (p : D) : (⟨j p,(h p).mpr p.property⟩ : ↥(Tᶜ : Set Plane)) ∈ side T s := by
    change 0 < s * (s * Real.exp p.val.1)
    rw [← mul_assoc,hs,one_mul]
    exact Real.exp_pos _
  exact { toFun := fun p => ⟨_,hj p⟩
          invFun := fun x => ⟨_,hk x⟩
          left_inv := fun p => Subtype.ext (show (Real.log (s * (s * Real.exp p.val.1)),p.val.2)
            = p.val by rw [← mul_assoc,hs,one_mul,Real.log_exp])
          right_inv := fun x => Subtype.ext (Subtype.ext (e x))
          continuous_toFun := (((continuous_const.mul continuous_subtype_val.fst.rexp).prodMk
            continuous_subtype_val.snd).subtype_mk _).subtype_mk _
          continuous_invFun := (((continuous_const.mul continuous_subtype_val.subtype_val.fst).log
            (fun x : side T s => ne_of_gt x.property)).prodMk
            continuous_subtype_val.subtype_val.snd).subtype_mk _ }

theorem p060_l32 : ∃ A B : Set (ℝ × ℝ), IsClosed A ∧ IsClosed B ∧ Nonempty (A ≃ₜ B) ∧
    ¬ Nonempty (↥(Aᶜ : Set (ℝ × ℝ)) ≃ₜ ↥(Bᶜ : Set (ℝ × ℝ))) := by
  let K : Set Plane := {p | p.1 = 0} ∪ {(-1,0)}
  let A := K ∪ {(-2,0)}
  let B := K ∪ {(1,0)}
  have hc : IsClosed K := (isClosed_eq continuous_fst continuous_const).union isClosed_singleton
  refine ⟨A,B,hc.union isClosed_singleton,hc.union isClosed_singleton,
    ⟨movePoint K hc _ _ (by norm_num [K]) (by norm_num [K])⟩,?_⟩
  rintro ⟨e⟩
  have he (p : Plane) : (1 * Real.exp p.1,p.2) ∉ A ↔ p ∈ (univ : Set Plane) := by
    refine ⟨fun _ => mem_univ _, fun _ h => ?_⟩
    rcases h with (h | h) | h
    · exact (show 1 * Real.exp p.1 ≠ 0 by positivity) h
    · have eq : 1 * Real.exp p.1 = -1 := congrArg Prod.fst
        (show (1 * Real.exp p.1,p.2) = (-1,0) from h)
      linarith [Real.exp_pos p.1]
    · have eq : 1 * Real.exp p.1 = -2 := congrArg Prod.fst
        (show (1 * Real.exp p.1,p.2) = (-2,0) from h)
      linarith [Real.exp_pos p.1]
  let L := (Homeomorph.Set.univ Plane).symm.trans (chart A univ 1 (by norm_num) he)
  have hL : IsPreconnected (side A 1) :=
    (isConnected_iff_connectedSpace.mpr (L.connectedSpace_iff.mp inferInstance)).2
  have hLA := sideClopen A (fun _ h => Or.inl (Or.inl h)) 1 one_ne_zero
  let z := e (L 0).val
  obtain ⟨s,hs,hz⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ z ∈ side B s := by
    rcases lt_or_gt_of_ne (show z.val.1 ≠ 0 from fun h => z.property (Or.inl (Or.inl h))) with h|h
    · exact ⟨-1,Or.inr rfl,by change 0 < -1 * z.val.1; linarith⟩
    · exact ⟨1,Or.inl rfl,by change 0 < 1 * z.val.1; linarith⟩
  have hs' : s * s = 1 := by rcases hs with rfl|rfl <;> norm_num
  have hR (p : Plane) : (s * Real.exp p.1,p.2) ∉ B ↔ p ∈ punctured := by
    have hp := Real.exp_pos p.1
    have hne : Real.exp p.1 ≠ -1 := by linarith
    have hne' : -Real.exp p.1 ≠ 1 := by linarith
    rcases hs with rfl|rfl <;>
      simp [B,K,punctured,Prod.ext_iff,hne,hne',hp.ne',Real.exp_eq_one_iff]
  let R := chart B punctured s hs' hR
  have hP : IsConnected punctured := isConnected_compl_singleton_of_one_lt_rank planeRank 0
  have hr : IsPreconnected (side B s) :=
    (isConnected_iff_connectedSpace.mpr (R.connectedSpace_iff.mp (Subtype.connectedSpace hP))).2
  have hRB := sideClopen B (fun _ h => Or.inl (Or.inl h)) s
    (fun h => by rw [h,zero_mul] at hs'; exact zero_ne_one hs')
  have fwd := hL.subset_isClopen (hRB.preimage e.continuous) ⟨_,(L 0).property,hz⟩
  have rev := hr.subset_isClopen (hLA.preimage e.symm.continuous)
    ⟨z,hz,by change e.symm (e (L 0).val) ∈ side A 1; rw [e.symm_apply_apply]; exact (L 0).property⟩
  have eq (x) : x ∈ side A 1 ↔ e x ∈ side B s :=
    ⟨fun hx => fwd hx,fun hx => by
      have h : e.symm (e x) ∈ side A 1 := rev hx
      rwa [e.symm_apply_apply] at h⟩
  exact twoEnds ((L.trans (e.subtype eq)).trans R.symm)
abbrev UnstablePlaneComplements := p060_l32

end Laures.ABasicCourseInTopology.Chapter03

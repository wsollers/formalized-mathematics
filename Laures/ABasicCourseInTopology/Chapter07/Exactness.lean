import Laures.ABasicCourseInTopology.Chapter07.Amalgamation

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter06 Set
universe u
variable {W U V X : Type u} [CommGroup W] [CommGroup U] [CommGroup V] [CommGroup X]

theorem abelianPushoutExact {a : W →* U} {b : W →* V} {i : U →* X} {j : V →* X}
    (p : GroupPushout a b i j) :
    (a.prod b⁻¹).range = (i.coprod j).ker ∧ Function.Surjective (i.coprod j) := by
  let D := a.prod b⁻¹
  let E := i.coprod j
  let q := QuotientGroup.mk' D.range
  have eq : (q.comp (MonoidHom.inl U V)).comp a = (q.comp (MonoidHom.inr U V)).comp b := by
    apply MonoidHom.ext
    intro w
    change q (a w,1) = q (1,b w)
    rw [← mul_inv_eq_one,← map_inv,← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨w,by simp [D]⟩
  obtain ⟨h,⟨l,r⟩,_⟩ := p.desc _ _ eq
  have g : h.comp E = q := by
    apply MonoidHom.ext
    rintro ⟨u,v⟩
    change h (i u * j v) = q (u,v)
    rw [map_mul,show h (i u) = q (u,1) from DFunLike.congr_fun l u,
      show h (j v) = q (1,v) from DFunLike.congr_fun r v,← map_mul]
    simp
  have k : D.range ≤ E.ker := by
    rintro _ ⟨w,rfl⟩
    change i (a w) * j (b w)⁻¹ = 1
    rw [map_inv,mul_inv_eq_one]
    exact DFunLike.congr_fun p.comm w
  let e := QuotientGroup.lift D.range E k
  have s : e.comp h = MonoidHom.id _ := p.ext
    (by rw [MonoidHom.comp_assoc,l]; exact MonoidHom.ext fun u => by change i u * j 1 = i u; simp)
    (by rw [MonoidHom.comp_assoc,r]; exact MonoidHom.ext fun v => by change i 1 * j v = j v; simp)
  refine ⟨le_antisymm k ?_,?_⟩
  · intro t ht
    apply (QuotientGroup.eq_one_iff _).mp
    change q t = 1
    rw [← g,MonoidHom.comp_apply,show E t = 1 from ht,map_one]
  · intro x
    obtain ⟨y,hy⟩ := QuotientGroup.mk'_surjective D.range (h x)
    exact ⟨y,show e (q y) = x by rw [show q y = _ from hy]; exact DFunLike.congr_fun s x⟩

theorem exercise_7_2_120_exact {Y : Type u} [TopologicalSpace Y] {A B : Set Y}
    (o : TwoOpen A B) (x : ↥(A ∩ B)) (c : PairwiseJoined ↥(A ∩ B))
    (hw : ∀ a b : FundamentalGroup ↥(A ∩ B) x, a * b = b * a)
    (hu : ∀ a b : FundamentalGroup ↥A (inc inter_subset_left x), a * b = b * a)
    (hv : ∀ a b : FundamentalGroup ↥B (inc inter_subset_right x), a * b = b * a)
    (hx : ∀ a b : FundamentalGroup Y x.val, a * b = b * a) :
    ∃ (d : FundamentalGroup ↥(A ∩ B) x →*
        FundamentalGroup ↥A (inc inter_subset_left x) × FundamentalGroup ↥B (inc inter_subset_right x))
      (e : FundamentalGroup ↥A (inc inter_subset_left x) × FundamentalGroup ↥B (inc inter_subset_right x)
        →* FundamentalGroup Y x.val),
      (∀ t, d t = (FundamentalGroup.map (inc inter_subset_left) x t,
        (FundamentalGroup.map (inc inter_subset_right) x t)⁻¹)) ∧
      (∀ a b,
        let leftImage : FundamentalGroup Y x.val := FundamentalGroup.map (into A) (inc inter_subset_left x) a
        let rightImage : FundamentalGroup Y x.val := FundamentalGroup.map (into B) (inc inter_subset_right x) b
        e (a,b) = leftImage * rightImage) ∧
      d.range = e.ker ∧ Function.Surjective e := by
  letI : CommGroup (FundamentalGroup ↥(A ∩ B) x) := { mul_comm := hw }
  letI : CommGroup (FundamentalGroup ↥A (inc inter_subset_left x)) := { mul_comm := hu }
  letI : CommGroup (FundamentalGroup ↥B (inc inter_subset_right x)) := { mul_comm := hv }
  letI : CommGroup (FundamentalGroup Y x.val) := { mul_comm := hx }
  exact ⟨_,_,fun _ => rfl,fun _ _ => rfl,
    abelianPushoutExact (X := FundamentalGroup Y x.val) (corollary_7_2_7 o x c)⟩
abbrev AbelianCoverSequence := @exercise_7_2_120_exact

end Laures.ABasicCourseInTopology.Chapter07

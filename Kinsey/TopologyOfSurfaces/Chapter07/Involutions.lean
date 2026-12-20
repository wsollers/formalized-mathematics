import Kinsey.TopologyOfSurfaces.Chapter07.Covering
import Kinsey.TopologyOfSurfaces.Chapter04.Hemispheres
import Kinsey.TopologyOfSurfaces.Chapter04.Exploration

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Set Topology Function Chapter03 Chapter04
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Double (p : X → Y) := IsCoveringMap p ∧ Surjective p ∧
  ∀ y, Nat.card ↥(p ⁻¹' {y}) = 2

lemma paired [CompactSpace X] [T2Space X] [T2Space Y] (p : X → Y) (a : X → X)
    (hp : Continuous p) (hs : Surjective p) (ha : Continuous a) (hn : ∀ x, a x ≠ x)
    (hf : ∀ x y, p x = p y ↔ x = y ∨ x = a y) : Double p := by
  have ho : IsOpenMap p := by
    intro U hU
    have he : p ⁻¹' (p '' U) = U ∪ a ⁻¹' U := by
      ext x
      simp only [mem_preimage,mem_image,hf,mem_union]
      exact ⟨fun ⟨y,hy,e⟩ => e.elim (fun h => .inl (h ▸ hy)) (fun h => .inr (h ▸ hy)),
        fun h => h.elim (fun hx => ⟨x,hx,.inl rfl⟩) (fun hx => ⟨a x,hx,.inr rfl⟩)⟩
    rw [← (IsQuotientMap.of_surjective_continuous hs hp).isCoinducing.isOpen_preimage,he]
    exact hU.union (hU.preimage ha)
  refine ⟨isLocalHomeomorph_iff_isCoveringMap.mp ?_,hs,?_⟩
  · apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro x
    obtain ⟨U,V,hU,hV,hx,ha',hd⟩ := t2_separation (hn x).symm
    let S := U ∩ a ⁻¹' V
    have hS : IsOpen S := hU.inter (hV.preimage ha)
    refine ⟨S,hS.mem_nhds ⟨hx,ha'⟩,.of_continuous_injective_isOpenMap
      (hp.comp continuous_subtype_val) ?_ (ho.comp hS.isOpenMap_subtype_val)⟩
    intro z w h
    rcases (hf z.val w.val).mp h with e|e
    · exact Subtype.ext e
    · exact False.elim (disjoint_left.mp hd (e ▸ z.property.1) w.property.2)
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    let f : Bool → ↥(p ⁻¹' {p x}) := fun b =>
      if b then ⟨a x,(hf _ _).mpr (.inr rfl)⟩ else ⟨x,rfl⟩
    have bij : Bijective f := by
      constructor
      · intro b c; cases b <;> cases c <;> simp [f,Subtype.ext_iff,hn x,(hn x).symm]
      · rintro ⟨z,hz⟩
        rcases (hf z x).mp hz with rfl|rfl
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f bij)]
    simp [Nat.card_eq_fintype_card]

abbrev Sky := Chapter01.Globe
abbrev anti := Chapter01.opposite
lemma anti_twice (x : Sky) : anti (anti x) = x := Subtype.ext (neg_neg x.val)
lemma anti_cont : Continuous anti := continuous_subtype_val.neg.subtype_mk _

def capPoint (x : Sky) := if 0 ≤ x.val.2 then x else anti x
def lines (x : Sky) := project (equatorial (capPoint x))

lemma cap_positive (x : Sky) : 0 ≤ (capPoint x).val.2 := by
  unfold capPoint
  split
  · assumption
  · exact neg_nonneg.mpr (le_of_not_ge ‹¬ 0 ≤ x.val.2›)

lemma altitude (x : Sky) : ‖x.val.1‖ = 1 ↔ x.val.2 = 0 := by
  have h : Complex.normSq x.val.1 + x.val.2^2 = 1 := x.property
  rw [Complex.normSq_eq_norm_sq] at h
  constructor <;> intro he <;> nlinarith [norm_nonneg x.val.1]

theorem figure_7_20 : Continuous lines ∧ Surjective lines ∧
    (∀ x y, lines x = lines y ↔ x = y ∨ x = anti y) := by
  have eq (x : Sky) (h : x.val.2 = 0) :
      project (equatorial x) = project (equatorial (anti x)) :=
    (figure_4_29.1 _ _).mpr (.inr ⟨(altitude x).mpr h,(neg_neg _).symm⟩)
  have cont : Continuous (project ∘ equatorial) :=
    project_cont.comp (continuous_subtype_val.fst.subtype_mk _)
  refine ⟨?_,?_,?_⟩
  · have form : lines = fun x => if 0 ≤ x.val.2 then project (equatorial x)
        else project (equatorial (anti x)) := by
      funext x; unfold lines capPoint; split <;> rfl
    rw [form]
    exact continuous_if_le continuous_const continuous_subtype_val.snd cont.continuousOn
      (cont.comp anti_cont).continuousOn (fun x h => eq x h.symm)
  · intro y
    obtain ⟨z,rfl⟩ := (show Surjective project from rangeFactorization_surjective) y
    have h : 0 ≤ (north z).val.2 := Real.sqrt_nonneg _
    exact ⟨north z,by rw [lines,capPoint,if_pos h]; rfl⟩
  · intro x y
    constructor
    · intro h
      have h' : capPoint x = capPoint y ∨ capPoint x = anti (capPoint y) := by
        rcases (figure_4_29.1 _ _).mp h with he|⟨hr,he⟩
        · have hn (z : Sky) : north (equatorial (capPoint z)) = capPoint z :=
            Subtype.ext (Prod.ext rfl ((shrink_eq_abs _).trans (abs_of_nonneg (cap_positive z))))
          exact .inl (by rw [← hn x,he,hn])
        · have hx := (altitude (capPoint x)).mp hr
          have hy := (altitude (capPoint y)).mp (by
            change ‖(capPoint x).val.1‖ = 1 at hr
            change (capPoint x).val.1 = -(capPoint y).val.1 at he
            rwa [he,norm_neg] at hr)
          exact .inr (Subtype.ext (Prod.ext he (by change _ = -(capPoint y).val.2; rw [hx,hy,neg_zero])))
      unfold capPoint at h'
      split_ifs at h' <;> rcases h' with h|h <;>
        first | exact .inl h | exact .inr h |
          (have k := congrArg anti h; simp only [anti_twice] at *; tauto)
    · rintro (rfl|rfl)
      · rfl
      · simp only [lines,capPoint,show (anti y).val.2 = -y.val.2 from rfl,anti_twice]
        split_ifs <;> first | rfl | exact (eq y (by linarith)).symm | exfalso; linarith
abbrev OppositeHemispheresWithRimGlued := figure_7_20

theorem example_7_17_cover : Double lines := by
  letI : CompactSpace Sky := exercise_4_4_sphere.1
  exact paired _ anti figure_7_20.1 figure_7_20.2.1 anti_cont Chapter01.opposite_ne figure_7_20.2.2
abbrev AntipodalDoubleCover := example_7_17_cover

def stripTurn (x : Cylinder) : Cylinder := (-x.1,unitInterval.symm x.2)
def unroll (x : Cylinder) : Circle × ℂ := (x.1^2,height x.2 * (x.1:ℂ))

lemma unrollRange : range unroll = range sweep := by
  have sq (s : unitInterval) : Circle.exp (Real.pi*s.val)^2 = loopMap s := by
    unfold loopMap Wrap p057_l14
    rw [pow_two,← Circle.exp_add]
    congr 1; ring
  apply Subset.antisymm
  · rintro _ ⟨⟨z,t⟩,rfl⟩
    obtain ⟨s,hs⟩ := loop_surj (z^2)
    rcases (double_fiber _ _).mp ((sq s).trans hs) with he|he
    · exact ⟨(s,t),Prod.ext hs (by simp [unroll,sweep,he])⟩
    · exact ⟨(s,unitInterval.symm t),Prod.ext hs (by
        simp [unroll,sweep,he,height]; push_cast; ring)⟩
  · rintro _ ⟨⟨s,t⟩,rfl⟩
    exact ⟨(Circle.exp (Real.pi*s.val),t),Prod.ext (sq s) rfl⟩

def bandCover (x : Cylinder) : MobiusBand := ⟨unroll x,unrollRange ▸ mem_range_self x⟩

theorem example_7_18 : Double bandCover := by
  apply paired _ stripTurn
  · unfold bandCover unroll height; fun_prop
  · rintro ⟨z,hz⟩
    rw [← unrollRange] at hz
    obtain ⟨x,rfl⟩ := hz
    exact ⟨x,rfl⟩
  · exact (continuous_fst.neg.prodMk (unitInterval.continuous_symm.comp continuous_snd))
  · exact fun x h => Circle.neg_ne_self x.1 (congrArg Prod.fst h)
  · rintro ⟨z,s⟩ ⟨w,t⟩
    rw [Subtype.ext_iff]
    change unroll (z,s) = unroll (w,t) ↔ _
    constructor
    · intro h
      have he : height s * (z:ℂ) = height t * (w:ℂ) := congrArg Prod.snd h
      rcases (double_fiber z w).mp (congrArg Prod.fst h) with rfl|rfl
      · unfold height at he
        have e := Complex.ofReal_inj.mp (mul_right_cancel₀ z.coe_ne_zero he)
        exact .inl (Prod.ext rfl (Subtype.ext (by linarith)))
      · rw [Circle.coe_neg,mul_neg,← neg_mul] at he
        have e := mul_right_cancel₀ w.coe_ne_zero he
        unfold height at e
        rw [← Complex.ofReal_neg,Complex.ofReal_inj] at e
        exact .inr (Prod.ext rfl (Subtype.ext (by change s.val = 1-t.val; linarith)))
    · rintro (h|h)
      · rw [h]
      · rw [h]
        apply Prod.ext
        · exact (double_fiber _ _).mpr (.inr rfl)
        · simp [unroll,stripTurn,height]; push_cast; ring
abbrev CylinderDoubleCoverOfBand := example_7_18

def glide (x : Torus) : Torus := (-x.1,x.2⁻¹)
def bottleMap (x : Torus) : Circle × ℝ × ℂ :=
  (x.1^2,(x.2:ℂ).re,((x.2:ℂ).im : ℂ) * x.1)
abbrev Bottle := ↥(range bottleMap)
def bottleCover : Torus → Bottle := rangeFactorization bottleMap

theorem exercise_7_10_cover :
    Double bottleCover ∧ ∀ x y, bottleCover x = bottleCover y ↔ x = y ∨ x = glide y := by
  have fibers (x y : Torus) : bottleCover x = bottleCover y ↔ x = y ∨ x = glide y := by
    rw [Subtype.ext_iff]
    change bottleMap x = bottleMap y ↔ _
    constructor
    · intro h
      have hr := congrArg (fun p : Circle × ℝ × ℂ => p.2.1) h
      have hi := congrArg (fun p : Circle × ℝ × ℂ => p.2.2) h
      simp only [bottleMap] at hr hi
      rcases (double_fiber x.1 y.1).mp (congrArg Prod.fst h) with e|e
      · rw [e] at hi
        exact .inl (Prod.ext e (Circle.coe_injective (Complex.ext hr
          (Complex.ofReal_inj.mp (mul_right_cancel₀ y.1.coe_ne_zero hi)))))
      · rw [e,Circle.coe_neg,mul_neg,← neg_mul] at hi
        have hu := mul_right_cancel₀ y.1.coe_ne_zero hi
        rw [← Complex.ofReal_neg,Complex.ofReal_inj] at hu
        refine .inr (Prod.ext e (Circle.coe_injective ?_))
        change (x.2 : ℂ) = ↑(y.2⁻¹)
        rw [Circle.coe_inv_eq_conj]
        exact Complex.ext hr (by simp; linarith)
    · rintro (rfl|rfl)
      · rfl
      · exact Prod.ext ((double_fiber _ _).mpr (.inr rfl))
          (by simp [bottleMap,glide,Circle.coe_inv_eq_conj])
  refine ⟨paired bottleCover glide ?_ rangeFactorization_surjective ?_ ?_ fibers,fibers⟩
  · apply Continuous.rangeFactorization; unfold bottleMap; fun_prop
  · unfold glide; fun_prop
  · exact fun x h => Circle.neg_ne_self x.1 (congrArg Prod.fst h)
abbrev ReflectedTorusDoubleCover := exercise_7_10_cover

end
end Kinsey.TopologyOfSurfaces.Chapter07

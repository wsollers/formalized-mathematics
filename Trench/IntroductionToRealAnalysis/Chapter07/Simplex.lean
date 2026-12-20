import Trench.IntroductionToRealAnalysis.Chapter07.Layers

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Set MeasureTheory Lebl.BasicAnalysis2.Chapter10
open scoped Classical

abbrev Three := Fin 1 ⊕ PairAxis
abbrev first : Three := .inl 0
abbrev second : Three := .inr (.inl 0)
abbrev third : Three := .inr (.inr 0)

def simplex (w : X Three) (r : ℝ) :=
  {x : X Three | (∀ i, 0 ≤ x i) ∧ ∑ i, w i*x i ≤ r}

lemma simplexData {w : X Three} {r : ℝ} (p : ∀ i, 0 < w i) :
    IsCompact (simplex w r) ∧ Jordan (simplex w r) := by
  have c : IsClosed (simplex w r) := by
    change IsClosed (Ici (0 : X Three) ∩ {x | ∑ i, w i*x i ≤ r})
    exact isClosed_Ici.inter (isClosed_le (by fun_prop) continuous_const)
  have b : simplex w r ⊆ Icc 0 (fun i => r/w i) := by
    intro x hx
    refine ⟨hx.1,fun i => (le_div_iff₀ (p i)).mpr ?_⟩
    rw [mul_comm]
    exact (Finset.single_le_sum (f := fun i => w i*x i)
      (fun i _ => mul_nonneg (p i).le (hx.1 i)) (Finset.mem_univ i)).trans hx.2
  have k := isCompact_Icc.of_isClosed_subset c b
  refine ⟨k,exercise_10_5_2 k.isBounded ?_⟩
  intro x hx y hy a b ha hb e
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)),?_⟩
  calc
    _ = a*(∑ i, w i*x i)+b*(∑ i, w i*y i) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    _ ≤ a*r+b*r := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = r := by rw [← add_mul,e,one_mul]

abbrev permute (σ : Equiv.Perm Three) := MeasurableEquiv.piCongrLeft (fun _ : Three => ℝ) σ

def allSix (w : X Three) (r : ℝ) (f : X Three → ℝ) :=
  OnRegion (simplex w r) f ∧ ∀ σ : Equiv.Perm Three,
    let A := w (σ first)
    let B := w (σ second)
    let C := w (σ third)
    let X₀ := segmentBox 0 (r/A)
    let X₁ := fun x : Line => segmentBox 0 ((r-A*x 0)/B)
    let X₂ := fun x y : Line => segmentBox 0 ((r-A*x 0-B*y 0)/C)
    let F := fun x y z : Line => f (permute σ (Sum.elim x (Sum.elim y z)))
    let g := fun x y => RegionInt (X₂ x y) (F x y)
    let h := fun x => RInt (X₁ x) (g x)
    (∀ x ∈ X₀, ∀ y ∈ X₁ x, OnRegion (X₂ x y) (F x y)) ∧
    (∀ x ∈ X₀, Riemann (X₁ x) (g x)) ∧
    Riemann X₀ h ∧ RInt X₀ h = RegionInt (simplex w r) f

lemma simplexOrders {w : X Three} {r : ℝ} {f : X Three → ℝ}
    (p : ∀ i, 0 < w i) (c : ContinuousOn f (simplex w r)) : allSix w r f := by
  obtain ⟨K,J⟩ := simplexData (r := r) p
  have R := compactRegion K J c
  refine ⟨R,fun σ => ?_⟩
  intro A B C X₀ X₁ X₂ F g h
  let u := w ∘ σ
  let G := f ∘ permute σ
  let S := simplex u r
  have pr : permute σ ⁻¹' simplex w r = S := by
    ext x
    change ((∀ i, 0 ≤ permute σ x i) ∧ ∑ i, w i*permute σ x i ≤ r) ↔ _
    rw [σ.surjective.forall,← Equiv.sum_comp σ (fun i => w i*permute σ x i)]
    simp only [permute,MeasurableEquiv.piCongrLeft_apply_apply]; rfl
  have m : MapsTo (permute σ) S (simplex w r) := pr.ge
  have d : Continuous (permute σ) := by
    rw [continuous_pi_iff]
    intro i
    obtain ⟨k,rfl⟩ := σ.surjective i
    simp only [permute,MeasurableEquiv.piCongrLeft_apply_apply]
    exact continuous_apply k
  have e : ContinuousOn G S := c.comp d.continuousOn m
  obtain ⟨k,j⟩ := simplexData (w := u) (r := r) (fun i => p (σ i))
  have t := compactRegion k j e
  have v : RegionInt S G = RegionInt (simplex w r) f := by
    have z := setIntegral_map_equiv (μ := volume) (permute σ) f (simplex w r)
    have b : MeasurePreserving (permute σ) := volume_measurePreserving_piCongrLeft _ σ
    rw [b.map_eq,pr] at z
    rw [regionBridge j t,regionBridge J R]; exact z.symm
  have pa : 0 < A := p _
  have pb : 0 < B := p _
  have pc : 0 < C := p _
  have test (z : X Three) : z ∈ S ↔
      0 ≤ z first ∧ 0 ≤ z second ∧ 0 ≤ z third ∧
      A*z first + B*z second + C*z third ≤ r := by
    simp [S,simplex,Sum.forall,Fintype.sum_sum_type,first,second,third,A,B,C,u,add_assoc]
    <;> tauto
  have outer : ∀ z ∈ S, (fun i => z (.inl i)) ∈ X₀ := by
    intro z hz
    obtain ⟨a,b,c,l⟩ := (test z).mp hz
    exact segmentMem.mpr ⟨a,(le_div_iff₀ pa).mpr
      (by change z first * A ≤ r; nlinarith [mul_nonneg pb.le b,mul_nonneg pc.le c])⟩
  have sectionEq (x : Line) (hx : x ∈ X₀) :
      fiber S x = region 0 ((r-A*x 0)/B) (fun _ => 0) (fun y => (r-A*x 0-B*y)/C) := by
    ext z
    change Sum.elim x z ∈ S ↔ _
    rw [test]
    simp only [region,column,mem_setOf_eq,segmentMem,mem_Icc,Pi.le_def,Fin.forall_fin_one,base,height,first,second,third,
      Sum.elim_inl,Sum.elim_inr,le_div_iff₀ pc,le_div_iff₀ pb]
    constructor
    · rintro ⟨_,h,i,l⟩
      exact ⟨⟨h,by nlinarith [mul_nonneg pc.le i]⟩,i,by nlinarith⟩
    rintro ⟨⟨l,_⟩,i,b⟩
    exact ⟨(segmentMem.mp hx).1,l,i,by nlinarith⟩
  have innerEq (x : Line) (hx : x ∈ X₀) (y : Line) (hy : y ∈ X₁ x) :
      fiber (fiber S x) y = X₂ x y := by
    rw [sectionEq x hx]
    ext z; rw [segmentMem]; exact and_iff_right hy
  have slices (x : Line) (hx : x ∈ X₀) :
      OnRegion (fiber S x) (fun z => G (Sum.elim x z)) := by
    have ce : ContinuousOn (fun z => G (Sum.elim x z)) (fiber S x) :=
      e.comp (f := fun z => Sum.elim x z) (by
        apply Continuous.continuousOn
        rw [continuous_pi_iff]; intro i; cases i <;> simp <;> fun_prop) (fun _ h => h)
    have a : IsCompact (fiber S x) ∧ Jordan (fiber S x) := by
      rw [sectionEq x hx]
      exact columnData isCompact_Icc (fromBoundary isCompact_Icc.isBounded (boxNull _ _))
        continuousOn_const (by fun_prop)
    exact compactRegion a.1 a.2 ce
  have inner (x : Line) (hx : x ∈ X₀) (y : Line) (hy : y ∈ X₁ x) :
      OnRegion (X₂ x y) (F x y) := by
    apply compactRegion isCompact_Icc (fromBoundary isCompact_Icc.isBounded (boxNull _ _))
    apply e.comp (f := fun z => Sum.elim x (Sum.elim y z))
    · apply Continuous.continuousOn
      rw [continuous_pi_iff]; intro i
      rcases i with i|i|i <;> simp <;> fun_prop
    intro z hz
    exact (show z ∈ fiber (fiber S x) y by rwa [innerEq x hx y hy])
  have mid (x : Line) (hx : x ∈ X₀) :
      Riemann (X₁ x) (g x) ∧ RInt (X₁ x) (g x) = RegionInt (fiber S x) (fun z => G (Sum.elim x z)) := by
    have sub : ∀ z ∈ fiber S x, (fun i => z (.inl i)) ∈ X₁ x := by
      rw [sectionEq x hx]
      exact fun _ h => h.1
    obtain ⟨p,q⟩ := theorem_7_2_6 (slices x hx) sub (fun y hy => by
      rw [innerEq x hx y hy]; exact inner x hx y hy)
    obtain ⟨i,l⟩ := p096_l60 p (g := g x) (fun y hy => by rw [innerEq x hx y hy]; rfl)
    exact ⟨i,l.trans q⟩
  obtain ⟨o,l⟩ := theorem_7_2_6 t outer slices
  obtain ⟨i,q⟩ := p096_l60 o (g := h) (fun x hx => (mid x hx).2)
  exact ⟨inner,fun x hx => (mid x hx).1,i,q.trans (l.trans v)⟩

def weights (a b c : ℝ) : X Three := Sum.elim (fun _ => a) (Sum.elim (fun _ => b) (fun _ => c))

theorem example_7_2_9 {f : X Three → ℝ} (h : ContinuousOn f (simplex (weights 1 1 2) 2)) :
    allSix (weights 1 1 2) 2 f :=
  simplexOrders (by simp [weights,Sum.forall]) h

abbrev exercise_7_2_15 := @example_7_2_9

theorem exercise_7_2_16 {f : X Three → ℝ} (h : ContinuousOn f (simplex (weights 1 2 3) 1)) :
    allSix (weights 1 2 3) 1 f :=
  simplexOrders (by simp [weights,Sum.forall]) h

abbrev SixOrdersOnInterceptSimplex := @example_7_2_9 -- 486:63-487:80
abbrev FiveRemainingSimplexOrders := @exercise_7_2_15 -- 493:46-49
abbrev PermuteWeightedSimplexAxes := @exercise_7_2_16 -- 493:50-54
end Trench.IntroductionToRealAnalysis.Chapter07

import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Stars
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Set Filter Metric MeasureTheory
open scoped Topology
variable {x y z : ℂ} {f : ℂ → ℂ}

private lemma shiftedEdge (a : ℝ) (z w : ℂ)
    (h : ∀ t ∈ Ioo a (a+1), square t = Edge z w (t-a)) :
    Line square a (a+1) f = side z w f := by
  let V := fun t => f (Edge z w t) * deriv (Edge z w) t
  calc
    _ = ∫ t in a..a+1, V (t + -a) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro t ht
      have eq : square =ᶠ[𝓝 t] fun u => Edge z w (u-a) :=
        (Filter.eventually_mem_set.mpr (Ioo_mem_nhds ht.1 ht.2)).mono fun _ hu => h _ hu
      have D := (edgeD z w (t-a)).scomp t ((hasDerivAt_id' t).sub_const a)
      dsimp only
      rw [eq.eq_of_nhds,eq.deriv_eq]
      change _ * deriv (Edge z w ∘ fun u => u - a) t = _
      rw [D.deriv]
      simp [V,(edgeD _ _ _).deriv,sub_eq_add_neg]
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_right,add_neg_cancel,show a+1+ -a = 1 by ring]
      rfl

theorem p061_l55 (h : ContinuousOn f (square '' Icc 0 4)) :
    (∃ P : Track univ, P.curve = square ∧ P.start = 0 ∧ P.stop = 4 ∧ Cycle [(1,P)]) ∧
    Line square 0 4 f = side 0 1 f + side 1 (1+I) f + side (1+I) I f + side I 0 f := by
  let P : Track univ := ⟨0,4,square,example_3_1_2.1.1,mapsTo_univ _ _⟩
  refine ⟨⟨P,rfl,rfl,rfl,[(1,P)],fun _ _ => rfl,by simp [P,Track.closed,example_3_1_2.1.2]⟩,?_⟩
  have A : Line square 0 1 f = side 0 1 f := by
    convert shiftedEdge (f := f) 0 0 1 ?_ using 1 <;> try norm_num only [Nat.cast_ofNat,zero_add]
    intro t ht; simp [square,show t ≤ 1 by linarith [ht.2],Edge,definition_3_1_12]
  have B : Line square 1 2 f = side 1 (1+I) f := by
    convert shiftedEdge (f := f) 1 1 (1+I) ?_ using 1 <;> try norm_num only [Nat.cast_ofNat,zero_add]
    intro t ht
    simp [square,ht.1.not_ge,show t ≤ 2 by linarith [ht.2],Edge,definition_3_1_12]; ring
  have C : Line square 2 3 f = side (1+I) I f := by
    convert shiftedEdge (f := f) 2 (1+I) I ?_ using 1 <;> try norm_num only [Nat.cast_ofNat,zero_add]
    intro t ht
    simp [square,ht.1.not_ge,show ¬t ≤ 1 by linarith [ht.1],show t ≤ 3 by linarith [ht.2],
      Edge,definition_3_1_12]; ring
  have D : Line square 3 4 f = side I 0 f := by
    convert shiftedEdge (f := f) 3 I 0 ?_ using 1 <;> try norm_num only [Nat.cast_ofNat,zero_add]
    intro t ht
    simp [square,ht.1.not_ge,show ¬t ≤ 1 by linarith [ht.1],show ¬t ≤ 2 by linarith [ht.1],
      Edge,definition_3_1_12]; ring
  have E (y z : ℝ) (hy : y ∈ Icc (0:ℝ) 4) (hz : z ∈ Icc (0:ℝ) 4) :=
    lineSplit example_3_1_2.1.1 h (x := 0) (by norm_num) hy hz
  rw [← A,← B,← C,← D,E 1 2 (by norm_num) (by norm_num),E 2 3 (by norm_num) (by norm_num),
    E 3 4 (by norm_num) (by norm_num)]
abbrev SquareAsCycle := @p061_l55

theorem p062_l40 {w : ℂ} :
    w ∈ Triangle x y z ↔ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      a+b+c = 1 ∧ a • x + b • y + c • z = w := by
  unfold Triangle p062_l38
  rw [convexHull_insert (show ({y,z} : Set ℂ).Nonempty by simp),convexHull_pair,
    convexJoin_singleton_left]
  constructor
  · rintro h
    obtain ⟨v,hv,u⟩ := mem_iUnion₂.mp h
    obtain ⟨a,d,ha,hd,s,rfl⟩ := u
    obtain ⟨b,c,hb,hc,t,rfl⟩ := hv
    exact ⟨a,d*b,d*c,ha,mul_nonneg hd hb,mul_nonneg hd hc,by nlinarith,
      by rw [smul_add,smul_smul,smul_smul,add_assoc]⟩
  rintro ⟨a,b,c,ha,hb,hc,s,rfl⟩
  by_cases e : b+c = 0
  · have B : b = 0 := by linarith
    have C : c = 0 := by linarith
    have A : a = 1 := by linarith
    exact mem_iUnion₂.mpr ⟨y,left_mem_segment ℝ _ _,by simp [A,B,C,left_mem_segment]⟩
  refine mem_iUnion₂.mpr ⟨(b/(b+c)) • y + (c/(b+c)) • z,⟨_,_,
    div_nonneg hb (add_nonneg hb hc),div_nonneg hc (add_nonneg hb hc),
    by rw [← add_div,div_self e],rfl⟩,a,b+c,ha,add_nonneg hb hc,by linarith,?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ e,mul_div_cancel₀ _ e,add_assoc]
abbrev BarycentricTriangle := @p062_l40

private lemma positiveSide {a b : ℂ} (h : 0 < b.im*a.re - b.re*a.im) :
    (∀ t : ℝ, Edge a b t ≠ 0) ∧ 0 < (side a b (fun w => w⁻¹)).im := by
  have e (t : ℝ) : (b-a).im * (Edge a b t).re - (b-a).re * (Edge a b t).im =
      b.im*a.re - b.re*a.im := by
    simp [Edge,definition_3_1_12,sub_re,sub_im,mul_re,mul_im]
    ring
  have n (t : ℝ) : Edge a b t ≠ 0 := by
    intro j
    have q := e t
    simp [j] at q
    linarith
  let G := fun t => (b-a)/Edge a b t
  have c : Continuous G := continuous_const.div
    (show Continuous (Edge a b) by unfold Edge definition_3_1_12; fun_prop) n
  have pos (t : ℝ) : 0 < (G t).im := by
    unfold G
    rw [div_im,← sub_div,e]
    exact div_pos h (normSq_pos.mpr (n _))
  have eq : side a b (fun w => w⁻¹) = ∫ t in (0:ℝ)..1, G t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [(edgeD _ _ _).deriv]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  refine ⟨n,?_⟩
  rw [eq]
  change 0 < RCLike.im (∫ t in (0:ℝ)..1, G t)
  rw [← intervalIntegral.intervalIntegral_im (c.intervalIntegrable 0 1)]
  exact intervalIntegral.integral_pos zero_lt_one (Complex.continuous_im.comp c).continuousOn
    (fun t _ => (pos t).le) ⟨0,by simp,pos 0⟩

theorem p063_l23 :
    ∃ a b c : ℂ, PositiveOrder a b c ∧ 0 ∈ Triangle a b c ∧
      (∀ t : ℝ, Edge a b t ≠ 0 ∧ Edge b c t ≠ 0 ∧ Edge c a t ≠ 0) ∧
      Chapter02.Holomorphic (fun w => w⁻¹) {0}ᶜ ∧ Around a b c (fun w => w⁻¹) ≠ 0 := by
  have h := positiveSide (a := 1) (b := I) (by norm_num)
  have j := positiveSide (a := I) (b := -1-I) (by norm_num)
  have k := positiveSide (a := -1-I) (b := 1) (by norm_num)
  refine ⟨1,I,-1-I,by norm_num [PositiveOrder,p063_l10,mul_im],
    p062_l40.mpr ⟨1/3,1/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num,
      by simp [real_smul]; ring⟩,fun t => ⟨h.1 t,j.1 t,k.1 t⟩,
    fun w hw => differentiableAt_id.inv (show w ≠ 0 from hw),?_⟩
  intro e
  have q := congrArg im e
  simp only [Around,p063_l15,add_im,zero_im] at q
  linarith [h.2,j.2,k.2]
abbrev TriangleNeedsInterior := p063_l23

theorem p063_l41 (k : ContinuousOn f (Triangle x y z)) {a b c : ℂ}
    (ha : a ∈ segment ℝ x y) (hb : b ∈ segment ℝ y z) (hc : c ∈ segment ℝ z x) :
    Around x y z f =
      Around x a c f + Around a y b f + Around c b z f + Around a b c f := by
  have s := (p063_l07 x y z).1
  have A := splitSide (k.mono (s.1.segment_subset s.2.1 s.2.2.1)) ha
  have B := splitSide (k.mono (s.1.segment_subset s.2.2.1 s.2.2.2)) hb
  have C := splitSide (k.mono (s.1.segment_subset s.2.2.2 s.2.1)) hc
  unfold Around p063_l15
  rw [← A,← B,← C,p060_l04 a c,p060_l04 b a,p060_l04 c b]; abel
abbrev SubdivisionCancellation := @p063_l41

theorem p064_l28 (u v w t : ℂ) :
    ‖u+v+w+t‖ / 4 ≤ max (max ‖u‖ ‖v‖) (max ‖w‖ ‖t‖) := by
  have h := norm_add_le (u+v+w) t
  have j := norm_add_le (u+v) w
  have k := norm_add_le u v
  generalize e : max (max ‖u‖ ‖v‖) (max ‖w‖ ‖t‖) = m
  have L := (le_max_left (max ‖u‖ ‖v‖) (max ‖w‖ ‖t‖)).trans_eq e
  have R := (le_max_right (max ‖u‖ ‖v‖) (max ‖w‖ ‖t‖)).trans_eq e
  linarith [le_max_left ‖u‖ ‖v‖,le_max_right ‖u‖ ‖v‖,le_max_left ‖w‖ ‖t‖,
    le_max_right ‖w‖ ‖t‖]
abbrev QuarterLowerBound := p064_l28

theorem p064_l30 (A : ℕ → ℂ) (h : ∀ n, ‖A n‖ / 4 ≤ ‖A (n+1)‖) (n : ℕ) :
    ‖A 0‖ / 4^n ≤ ‖A n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← div_div]
    exact (div_le_div_of_nonneg_right ih (by norm_num)).trans (h n)
abbrev IteratedQuarterBound := p064_l30

theorem p064_l44 (a b c : ℂ) : dist ((a+b)/2) ((a+c)/2) = dist b c / 2 := by
  rw [dist_eq_norm,dist_eq_norm,show (a+b)/2-(a+c)/2 = (b-c)/2 by ring,norm_div]
  norm_num
abbrev MidsegmentLength := p064_l44

theorem p064_l49 (a : ℂ) (s : Set ℂ) (b : Bornology.IsBounded s) :
    diam (convexHull ℝ ((fun w => (a+w)/2) '' s)) = diam (convexHull ℝ s)/2 := by
  rw [convexHull_diam,convexHull_diam]
  let g := fun w : ℂ => (a+w)/2
  have B : Bornology.IsBounded (g '' s) :=
    ((b.isCompact_closure.image (show Continuous g by unfold g; fun_prop)).isBounded).subset
      (image_mono subset_closure)
  apply le_antisymm
  · apply diam_le_of_forall_dist_le (div_nonneg diam_nonneg (by norm_num))
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [p064_l44]
    exact div_le_div_of_nonneg_right (dist_le_diam_of_mem b hx hy) (by norm_num)
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply diam_le_of_forall_dist_le (mul_nonneg diam_nonneg (by norm_num))
  intro x hx y hy
  have h := dist_le_diam_of_mem B (mem_image_of_mem g hx) (mem_image_of_mem g hy)
  unfold g at h
  rw [p064_l44] at h
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp h
abbrev HalfSizeHull := p064_l49

theorem p064_l52 (s : ℕ → Set ℂ) (d : ∀ n, s (n+1) ⊆ s n) (k : ∀ n, IsCompact (s n))
    (m : ∀ n, (s n).Nonempty) (l : Tendsto (fun n => diam (s n)) atTop (𝓝 0)) :
    ∃ z, (⋂ n, s n) = {z} := by
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s d m
    (k 0) (fun n => (k n).isClosed)
  refine ⟨z,Subset.antisymm ?_ (singleton_subset_iff.mpr hz)⟩
  intro w hw
  exact dist_le_zero.mp (ge_of_tendsto l (Eventually.of_forall fun n =>
    dist_le_diam_of_mem (k n).isBounded (mem_iInter.mp hw n) (mem_iInter.mp hz n)))
abbrev ShrinkingCompactIntersection := p064_l52

def remainderAt (f : ℂ → ℂ) (p a w : ℂ) := f w - (f p + a*(w-p))

theorem p064_l61 {p a : ℂ} : HasDerivAt f a p ↔
    Tendsto (fun h => remainderAt f p a (p+h)/h) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  have e : (fun h => remainderAt f p a (p+h)/h) =ᶠ[𝓝[≠] (0:ℂ)]
      fun h => (f (p+h)-f p)/h-a := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have n : h ≠ 0 := hh
    unfold remainderAt
    field_simp
    ring
  rw [Chapter02.p027_l05,tendsto_congr' e]
  constructor
  · intro k; simpa using k.sub_const a
  intro k
  simpa using k.add_const a
abbrev DifferentiableRemainder := @p064_l61

theorem p064_l64 {p a : ℂ} {U : Set ℂ} {A : List (ℤ × Track U)}
    (h : Cycle A) (c : ContinuousOn f U) :
    Along A (remainderAt f p a) = Along A f := by
  let P : Polynomial ℂ := Polynomial.C (f p) + Polynomial.C a * (Polynomial.X - Polynomial.C p)
  let g := fun w => P.eval w
  have j : ContinuousOn g U := (show Differentiable ℂ g from
    fun z => (P.hasDerivAt z).differentiableAt).continuous.continuousOn
  have d : IsExactOn g univ := Differentiable.isExactOn_univ
    (fun z => (P.hasDerivAt z).differentiableAt)
  obtain ⟨F,D⟩ := d
  have v := corollary_3_2_6 h j (F := F) (fun z _ => D z (mem_univ z))
  rw [show remainderAt f p a = fun w => f w - g w by funext w; simp [remainderAt,g,P],
    alongSub A c j,v,sub_zero]
abbrev AffineTermsCancel := @p064_l64

theorem p065_l40 {g : ℂ → ℂ} {p w : ℂ} {L D c : ℝ} (n : ℕ)
    (l : 0 < L) (d : 0 < D) (u : 0 < c) (z : g p = 0)
    (i : c / 4^n ≤ (L / 2^n)*‖g w‖) (s : ‖w-p‖ ≤ D/2^n) :
    w ≠ p ∧ c/(D*L) ≤ ‖g w / (w-p)‖ := by
  have h : c ≤ L*‖g w‖*2^n := by
    rw [show (4:ℝ)^n = 2^n * 2^n by rw [← mul_pow]; norm_num] at i
    field_simp at i
    nlinarith
  have e : w ≠ p := by
    intro j
    simp [j,z] at h
    linarith
  refine ⟨e,?_⟩
  rw [norm_div,div_le_div_iff₀ (by positivity) (norm_pos_iff.mpr (sub_ne_zero.mpr e))]
  calc
    c * ‖w-p‖ ≤ c * (D/2^n) := mul_le_mul_of_nonneg_left s u.le
    _ ≤ L*‖g w‖*2^n * (D/2^n) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by field_simp
abbrev RemainderRatioBound := @p065_l40

theorem p065_l68 {p a : ℂ} {u : ℕ → ℂ} {δ : ℝ} (d : 0 < δ)
    (m : ∀ n, u n ≠ p) (l : Tendsto u atTop (𝓝 p))
    (h : ∀ n, δ ≤ ‖remainderAt f p a (u n) / (u n - p)‖) : ¬HasDerivAt f a p := by
  intro v
  have t : Tendsto (fun n => u n - p) atTop (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using l.sub_const p,
      Eventually.of_forall fun n => sub_ne_zero.mpr (m n)⟩
  have k := ((p064_l61.mp v).comp t).norm
  have q : δ ≤ ‖(0:ℂ)‖ := ge_of_tendsto k (Eventually.of_forall fun n => by
    simpa [Function.comp_def] using h n)
  exact d.not_ge (by simpa using q)
abbrev RemainderPreventsDerivative := @p065_l68

theorem p066_l10 : ∃ A B : Set ℂ, Convex ℝ A ∧ Convex ℝ B ∧ ¬ Convex ℝ (A ∪ B) := by
  refine ⟨{0},{1},convex_singleton _,convex_singleton _,?_⟩
  intro k
  have j := k (show (0:ℂ) ∈ ({0} ∪ {1} : Set ℂ) by simp)
    (show (1:ℂ) ∈ ({0} ∪ {1} : Set ℂ) by simp)
    (show 0 ≤ (1:ℝ)/2 by norm_num) (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)
  norm_num [real_smul] at j
abbrev NonconvexUnion := p066_l10

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03

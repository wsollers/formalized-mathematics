import Bartle.RealAnalysis.Chapter05.GaugeExercises
import Bartle.RealAnalysis.Chapter07.ClassExercises
import Bartle.RealAnalysis.Chapter07.Products

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Filter Topology
open scoped Classical
variable {a b c d u v x L K ε : ℝ} {P Q : Panels} {f g δ γ : ℝ → ℝ}

/-- On a genuine interval these are exactly the strict partitions of §5.5.
The empty path is useful at the base of a primitive. -/
def Path (a b : ℝ) (P : Panels) := Chain a b P ∨ (a = b ∧ P = [])

theorem Path.join (p : Path a c P) (q : Path c b Q) : Path a b (P ++ Q) := by
  rcases p with p|⟨rfl,rfl⟩
  · rcases q with q|⟨rfl,rfl⟩
    · exact .inl (.join p q)
    rw [List.append_nil]
    exact .inl p
  exact q

theorem pathExists (l : a ≤ b) (h : Gauge δ a b) : ∃ P, Path a b P ∧ Fine δ P := by
  rcases l.eq_or_lt with rfl|l
  · exact ⟨[],.inr ⟨rfl,rfl⟩,by simp [Fine,definition_5_5_2_fine]⟩
  obtain ⟨P,p,q⟩ := theorem_5_5_5 l h
  exact ⟨P,.inl p,q⟩

def HasG (f : ℝ → ℝ) (a b L : ℝ) := ∀ ε : ℝ, 0 < ε → ∃ δ, Gauge δ a b ∧
    ∀ P, Path a b P → Fine δ P → |S f P - L| < ε
abbrev G (f : ℝ → ℝ) (a b : ℝ) := ∃ L, HasG f a b L
abbrev definition_10_1_1 := G

theorem strictG (l : a < b) : HasG f a b L ↔ ∀ ε : ℝ, 0 < ε → ∃ δ, Gauge δ a b ∧
    ∀ P, Chain a b P → Fine δ P → |S f P - L| < ε := by
  simp [HasG,Path,l.ne]

def fineFilter (a b : ℝ) : Filter Panels where
  sets := {U | ∃ δ, Gauge δ a b ∧ ∀ P, Path a b P → Fine δ P → P ∈ U}
  univ_sets := ⟨fun _ => 1,fun _ _ => zero_lt_one,fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro U V ⟨δ,h,H⟩ k
    exact ⟨δ,h,fun P p i => k (H P p i)⟩
  inter_sets := by
    rintro U V ⟨δ,h,H⟩ ⟨γ,k,K⟩
    obtain ⟨m,M⟩ := example_5_5_4_b h k
    refine ⟨_,m,fun P p i => ?_⟩
    have j : Fine δ P ∧ Fine γ P := by
      rcases p with p|⟨_,rfl⟩
      · exact M _ p i
      simp [Fine,definition_5_5_2_fine]
    exact ⟨H P p j.1,K P p j.2⟩

theorem fineNe (l : a ≤ b) : (fineFilter a b).NeBot := by
  apply Filter.neBot_iff.mpr
  intro h
  obtain ⟨δ,d,D⟩ : (∅ : Set Panels) ∈ fineFilter a b := by simp [h]
  obtain ⟨P,p,i⟩ := pathExists l d
  exact D P p i

theorem asLimit : HasG f a b L ↔ Tendsto (S f) (fineFilter a b) (𝓝 L) := by
  rw [Metric.tendsto_nhds]; simp only [Real.dist_eq]; rfl

theorem theorem_10_1_2 (l : a ≤ b) (h : HasG f a b L) (k : HasG f a b K) : L = K := by
  letI := fineNe l
  exact tendsto_nhds_unique (asLimit.mp h) (asLimit.mp k)

theorem exercise_10_1_1_a (p : Chain a b P) (i : Fine δ P) (I) (j : I ∈ P) :
    0 < I.r-I.l ∧ I.r-I.l ≤ 2*δ I.tag :=
  ⟨sub_pos.mpr (panelIn p I j).1,(figure_5_5_1 (panelIn p I j).1.le).2 (i I j)⟩

theorem exercise_10_1_1_b (p : Chain a b P) (i : Fine δ P) (h : BddAbove (δ '' Icc a b)) :
    mesh P ≤ 2*sSup (δ '' Icc a b) := by
  obtain ⟨I,j,E⟩ := p207_l10 p
  rw [← E]; exact (exercise_10_1_1_a p i I j).2.trans
    (mul_le_mul_of_nonneg_left (le_csSup h ⟨_,tagIn p j,rfl⟩) (by norm_num))

theorem fineWidth (p : Chain a b P) (i : ∀ I ∈ P, I.r-I.l ≤ δ I.tag) : Fine δ P := by
  intro I j y hy
  have t := (panelIn p I j).2.1
  exact inWindow.mpr (abs_le.mpr (by constructor <;> linarith [t.1,t.2,hy.1,hy.2,i I j]))

theorem exercise_10_1_1_c (h : Gauge δ a b) (_ : 0 < sInf (δ '' Icc a b))
    (p : Chain a b P) (m : mesh P ≤ sInf (δ '' Icc a b)) : Fine δ P := by
  apply fineWidth p
  intro I j
  exact (width j).trans (m.trans (csInf_le ⟨0,by rintro _ ⟨t,ht,rfl⟩; exact (h t ht).le⟩
    ⟨_,tagIn p j,rfl⟩))

theorem exercise_10_1_6 (l : a < b) : HasG f a b L ↔ ∀ ε : ℝ, 0 < ε → ∃ γ, Gauge γ a b ∧
    ∀ P, Chain a b P → (∀ I ∈ P, 0 < I.r-I.l ∧ I.r-I.l ≤ γ I.tag) → |S f P-L| < ε := by
  rw [strictG l]
  constructor <;> intro h e he <;> obtain ⟨δ,d,H⟩ := h e he
  · exact ⟨δ,d,fun P p i => H P p (fineWidth p fun I j => (i I j).2)⟩
  refine ⟨fun t => δ t/2,fun t ht => half_pos (d t ht),fun P p i => H P p ?_⟩
  intro I j
  obtain ⟨l,r⟩ := exercise_10_1_1_a p i I j
  exact ⟨l,by linarith⟩

theorem theorem_10_1_3 (l : a < b) (r : HasR f a b L) : HasG f a b L := by
  apply (strictG l).mpr
  intro e he
  obtain ⟨d,hd,H⟩ := r e he
  refine ⟨fun _ => d/4,fun _ _ => by positivity,fun P p i => H P p ?_⟩
  obtain ⟨I,j,E⟩ := p207_l10 p
  linarith [(exercise_10_1_1_a p i I j).2]

theorem ofR (l : a < b) (r : R f a b) : HasG f a b (J f a b) := theorem_10_1_3 l (value l r)

theorem refineSteps (op : ℝ → ℝ → ℝ) (H : Steps f (Icc a b)) (K : Steps g (Icc a b)) :
    Steps (fun x => op (f x) (g x)) (Icc a b) := by
  obtain ⟨o,U,hU,cU,V⟩ := H; obtain ⟨_,W,hW,cW,Y⟩ := K
  let cut (p : Set ℝ × Set ℝ) := p.1 ∩ p.2
  refine ⟨o,cut '' (U ×ˢ W),(hU.prod hW).image cut,?_,?_⟩
  · ext x; constructor
    · rintro ⟨I,⟨⟨J,L⟩,⟨i,j⟩,rfl⟩,hx⟩
      rw [← cU]; exact ⟨J,i,hx.1⟩
    intro i
    obtain ⟨J,j,k⟩ := mem_sUnion.mp (show x ∈ ⋃₀ U from cU.symm ▸ i)
    obtain ⟨L,l,m⟩ := mem_sUnion.mp (show x ∈ ⋃₀ W from cW.symm ▸ i)
    exact ⟨_,⟨(J,L),⟨j,l⟩,rfl⟩,k,m⟩
  rintro I ⟨⟨J,L⟩,⟨j,l⟩,rfl⟩
  obtain ⟨r,c,R⟩ := V J j; obtain ⟨t,d,T⟩ := Y L l
  exact ⟨r.inter t,op c d,fun x i => congrArg₂ op (R x i.1) (T x i.2)⟩

theorem p289_l36 (l : a < b) (h : Steps f (Icc a b) ∨ ContinuousOn f (Icc a b) ∨ p161_l32 f (Icc a b)) :
    G f a b := ⟨_,ofR l (h.elim theorem_7_2_5 fun k => k.elim (theorem_7_2_6 l) (theorem_7_2_7 l))⟩

theorem constG (k a b : ℝ) : HasG (fun _ => k) a b (k*(b-a)) := by
  refine fun _ he => ⟨fun _ => 1,fun _ _ => zero_lt_one,?_⟩
  rintro P (p|⟨rfl,rfl⟩) _
  · simpa [sConst p] using he
  simpa [S] using he

theorem selfG (f : ℝ → ℝ) (a : ℝ) : HasG f a a 0 := by
  refine fun _ he => ⟨fun _ => 1,fun _ _ => zero_lt_one,?_⟩
  rintro P (p|⟨_,rfl⟩) _
  · exact (lt_irrefl _ (chainLt p)).elim
  simpa [S] using he

theorem theorem_10_1_5_a (h : HasG f a b L) (k : ℝ) : HasG (fun t => k*f t) a b (k*L) := by
  apply asLimit.mpr; simpa only [show S (fun t => k*f t) = fun P => k*S f P from funext (sScale k f)]
    using (asLimit.mp h).const_mul k

theorem theorem_10_1_5_b (h : HasG f a b L) (k : HasG g a b K) : HasG (fun x => f x+g x) a b (L+K) := by
  rw [asLimit,show S (fun x => f x+g x) = fun P => S f P+S g P from funext (sAdd f g)]
  exact (asLimit.mp h).add (asLimit.mp k)

theorem theorem_10_1_5_c (l : a ≤ b) (h : HasG f a b L) (k : HasG g a b K)
    (i : ∀ t ∈ Icc a b, f t ≤ g t) : L ≤ K := by
  letI := fineNe l
  refine le_of_tendsto_of_tendsto (asLimit.mp h) (asLimit.mp k) ⟨fun _ => 1,fun _ _ => zero_lt_one,?_⟩
  rintro P (p|⟨_,rfl⟩) _
  · exact sMono p fun _ j => i _ (tagIn p j)
  simp [S]

alias HasG.add := theorem_10_1_5_b
alias HasG.scale := theorem_10_1_5_a

theorem HasG.sub (h : HasG f a b L) (k : HasG g a b K) : HasG (fun x => f x-g x) a b (L-K) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.scale (-1))

theorem HasG.congr (h : HasG f a b L) (e : EqOn f g (Icc a b)) : HasG g a b L := by
  apply asLimit.mpr; refine (asLimit.mp h).congr' ⟨fun _ => 1,fun _ _ => zero_lt_one,?_⟩
  rintro P (p|⟨_,rfl⟩) _
  · exact le_antisymm (sMono p fun _ j => (e (tagIn p j)).le) (sMono p fun _ j => (e (tagIn p j)).ge)
  simp [S]

theorem theorem_10_1_6 (l : a < b) : G f a b ↔ ∀ e : ℝ, 0 < e → ∃ δ, Gauge δ a b ∧
    ∀ P Q, Chain a b P → Chain a b Q → Fine δ P → Fine δ Q → |S f P-S f Q| < e := by
  constructor
  · rintro ⟨L,h⟩ e he
    obtain ⟨δ,d,H⟩ := (strictG l).mp h _ (half_pos he)
    refine ⟨δ,d,fun P Q p q i j => ?_⟩
    linarith [abs_sub_le (S f P) L (S f Q),abs_sub_comm (S f Q) L,H P p i,H Q q j]
  intro h
  letI := fineNe l.le
  have c : Cauchy (map (S f) (fineFilter a b)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun e he => ?_⟩
    obtain ⟨δ,d,H⟩ := h e he
    refine ⟨S f '' {P | Chain a b P ∧ Fine δ P},⟨δ,d,fun P p i => ⟨P,⟨?_,i⟩,rfl⟩⟩,?_⟩
    · simpa [Path,l.ne] using p
    rintro _ ⟨P,⟨p,i⟩,rfl⟩ _ ⟨Q,⟨q,j⟩,rfl⟩; rw [Real.dist_eq]; exact H P Q p q i j
  obtain ⟨L,H⟩ := CompleteSpace.complete c
  exact ⟨L,asLimit.mpr H⟩

theorem theorem_10_1_7 (l : a < b) : G f a b ↔ ∀ e : ℝ, 0 < e → ∃ g h A B,
    HasG g a b A ∧ HasG h a b B ∧ (∀ x ∈ Icc a b, g x ≤ f x ∧ f x ≤ h x) ∧ B-A ≤ e := by
  constructor
  · rintro ⟨L,H⟩ e he; exact ⟨_,_,_,_,H,H,fun _ _ => ⟨le_rfl,le_rfl⟩,by linarith⟩
  intro H; apply (theorem_10_1_6 l).mpr; intro e he
  obtain ⟨g,h,A,B,r,s,w,z⟩ := H _ (half_pos he)
  obtain ⟨δ,d,D⟩ := (strictG l).mp r (e/4) (by positivity)
  obtain ⟨γ,k,K⟩ := (strictG l).mp s (e/4) (by positivity)
  obtain ⟨m,M⟩ := example_5_5_4_b d k
  have T (P) (p : Chain a b P) (i : Fine (fun t => min (δ t) (γ t)) P) :
      A-e/4 < S f P ∧ S f P < B+e/4 := by
    have u : S g P ≤ S f P := sMono p fun _ j => (w _ (tagIn p j)).1
    have v : S f P ≤ S h P := sMono p fun _ j => (w _ (tagIn p j)).2
    constructor <;> linarith [(abs_lt.mp (D P p (M P p i).1)).1,(abs_lt.mp (K P p (M P p i).2)).2]
  exact ⟨_,m,fun P Q p q i j => abs_lt.mpr (by constructor <;> linarith [T P p i,T Q q j])⟩

abbrev GaugeIntegrability := @definition_10_1_1
abbrev UniqueGaugeValue := @theorem_10_1_2
abbrev MeshImpliesGauge := @theorem_10_1_3
abbrev ThreeGaugeClasses := @p289_l36
abbrev GaugeScalar := @theorem_10_1_5_a
abbrev GaugeAddition := @theorem_10_1_5_b
abbrev GaugeOrder := @theorem_10_1_5_c
abbrev GaugeCauchyCriterion := @theorem_10_1_6
abbrev GaugeSqueeze := @theorem_10_1_7
abbrev LocalGaugeWidth := @exercise_10_1_1_a
abbrev MeshFromGaugeSupremum := @exercise_10_1_1_b
abbrev MeshBelowGaugeFloor := @exercise_10_1_1_c
abbrev EquivalentWidthGauge := @exercise_10_1_6

end
end Bartle.RealAnalysis.Chapter10

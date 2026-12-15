import Bartle.RealAnalysis.Chapter10.StepSeries

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Filter Topology
open scoped Classical
variable {a b x y L B d : ℝ} {f g F δ : ℝ → ℝ} {D : Set ℝ} {E : Filter (ℝ × ℝ)}

def rayFine (δ : ℝ → ℝ) (d a y : ℝ) (P : Panels) := Chain a y P ∧ Fine δ P ∧ 1/d ≤ y
def HasRay (f : ℝ → ℝ) (a L : ℝ) := ∀ e : ℝ, 0 < e → ∃ δ d, (∀ x ≥ a, 0 < δ x) ∧ 0 < d ∧
  ∀ y P, rayFine δ d a y P → |S f P-L| ≤ e
abbrev Ray (f : ℝ → ℝ) (a : ℝ) := ∃ L, HasRay f a L
abbrev RayLeb (f : ℝ → ℝ) (a : ℝ) := Ray f a ∧ Ray (fun t => |f t|) a
abbrev definition_10_3_1_a := Ray
abbrev definition_10_3_1_b := RayLeb

def leftFine (d : ℝ) (δ : ℝ → ℝ) (x b : ℝ) (P : Panels) := Chain x b P ∧ Fine δ P ∧ x ≤ -1/d
def HasLeft (f : ℝ → ℝ) (b L : ℝ) := ∀ e : ℝ, 0 < e → ∃ d δ, 0 < d ∧ (∀ x ≤ b, 0 < δ x) ∧
  ∀ x P, leftFine d δ x b P → |S f P-L| ≤ e
abbrev LeftLeb (f : ℝ → ℝ) (b : ℝ) := (∃ L, HasLeft f b L) ∧ ∃ L, HasLeft (fun x => |f x|) b L

def lineFine (d : ℝ) (δ : ℝ → ℝ) (r x y : ℝ) (P : Panels) := Chain x y P ∧ Fine δ P ∧ x ≤ -1/d ∧ 1/r ≤ y
def HasLine (f : ℝ → ℝ) (L : ℝ) := ∀ e : ℝ, 0 < e → ∃ d δ r, 0 < d ∧ (∀ x, 0 < δ x) ∧ 0 < r ∧
  ∀ x y P, lineFine d δ r x y P → |S f P-L| ≤ e
abbrev LineLeb (f : ℝ → ℝ) := (∃ L, HasLine f L) ∧ ∃ L, HasLine (fun x => |f x|) L

theorem p307_l16 : Ici y ⊆ Ici (1/d) ↔ 1/d ≤ y := Ici_subset_Ici
theorem p310_l24 : Iic x ⊆ Iic (-1/d) ↔ x ≤ -1/d := Iic_subset_Iic

theorem exercise_10_3_1 (h : ∀ x ≥ a, 0 < δ x) (p : 0 < d) : ∃ y P, rayFine δ d a y P := by
  let y := max a (1/d)+1
  obtain ⟨P,i,j⟩ := theorem_5_5_5 (δ := δ) (show a < y by unfold y; linarith [le_max_left a (1/d)]) (fun x m => h x m.1)
  exact ⟨y,P,i,j,by unfold y; linarith [le_max_right a (1/d)]⟩

/-- The filter selects independent far endpoints; finite endpoints are held fixed. -/
def AtEnds (D : Set ℝ) (E : Filter (ℝ × ℝ)) (f : ℝ → ℝ) (L : ℝ) := ∀ e : ℝ, 0 < e →
  ∃ δ, (∀ t ∈ D, 0 < δ t) ∧ ∀ᶠ z in E, ∀ P, Chain z.1 z.2 P → Fine δ P → |S f P-L| ≤ e

def LocalG (f : ℝ → ℝ) (D : Set ℝ) := ∀ x ∈ D, ∀ y ∈ D, x < y → G f x y

theorem endsHake [E.NeBot] (co : ∀ x ∈ D, ∀ y ∈ D, x < y → ∀ᶠ z in E, z.1 ≤ x ∧ y ≤ z.2)
    (within : ∀ᶠ z in E, z.1 < z.2 ∧ Icc z.1 z.2 ⊆ D) (I : OrdConnected D)
    (u v : ℕ → ℝ) (l : ∀ n, u n < v n) (i : ∀ n, u n ∈ D ∧ v n ∈ D)
    (ex : ∀ t ∈ D, ∃ n, t ∈ Icc (u n) (v n) ∧ Icc (u n) (v n) ∈ 𝓝[D] t) :
    AtEnds D E f L ↔ LocalG f D ∧ Tendsto (fun z : ℝ × ℝ => GI f z.1 z.2) E (𝓝 L) := by
  constructor
  · intro H
    have M : LocalG f D := by
      intro a ha b hb r; apply (theorem_10_1_6 r).mpr; intro e he
      obtain ⟨δ,d,U⟩ := H (e/3) (by positivity)
      obtain ⟨z,⟨w,m⟩,k,q⟩ := (within.and ((co _ ha _ hb r).and U)).exists
      have g : Gauge δ z.1 z.2 := fun t j => d t (m j)
      obtain ⟨P,p,j⟩ := pathExists k.1 (δ := δ) fun t ht => g t ⟨ht.1,ht.2.trans (r.le.trans k.2)⟩
      obtain ⟨Q,s,t⟩ := pathExists k.2 (δ := δ) fun t ht => g t ⟨(k.1.trans r.le).trans ht.1,ht.2⟩
      have W {R} (h : Chain a b R) (b : Fine δ R) := q _ (((p.join (.inl h)).join s).resolve_right
        (fun m => w.ne m.1)) (fineAppend.mpr ⟨fineAppend.mpr ⟨j,b⟩,t⟩)
      refine ⟨δ,fun t ht => d t (I.out ha hb ht),fun A B a b i j => ?_⟩
      have R := abs_le.mp (W a i); have S := abs_le.mp (W b j)
      simp only [sAppend] at R S; exact abs_lt.mpr (by constructor <;> linarith)
    refine ⟨M,Metric.tendsto_nhds.mpr fun e he => ?_⟩
    obtain ⟨δ,d,U⟩ := H _ (half_pos he)
    filter_upwards [within,U] with z h k
    obtain ⟨γ,g,T⟩ := (strictG h.1).mp ((M _ (h.2 (left_mem_Icc.mpr h.1.le)) _
      (h.2 (right_mem_Icc.mpr h.1.le)) h.1).val h.1.le) _ (half_pos he)
    obtain ⟨w,V⟩ := example_5_5_4_b g (show Gauge δ z.1 z.2 from fun x i => d _ (h.2 i))
    obtain ⟨P,p,j⟩ := theorem_5_5_5 h.1 w; obtain ⟨m,n⟩ := V _ p j
    rw [Real.dist_eq]; exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp (T _ p m),abs_le.mp (k _ p n)])
  rintro ⟨M,T⟩ e he
  have O {x y} (p : x ∈ D) (q : y ∈ D) : GO f x y := by
    rcases lt_trichotomy x y with h|rfl|h
    · simpa [GO,min_eq_left h.le,max_eq_right h.le] using M x p y q h
    · simpa [GO] using (show G f x x from ⟨_,selfG _ _⟩)
    simpa [GO,min_eq_right h.le,max_eq_left h.le] using M y q x p h
  let F := GI f (u 0)
  have J {x y} (p : x ∈ D) (q : y ∈ D) : GI f x y = F y-F x := by
    unfold F; linarith [(p293_l28 (O (i 0).1 p) (O p q)).2]
  obtain ⟨B,m,k,Y⟩ := patch (D := D) (F := F) u v l (fun n => M _ (i n).1 _ (i n).2 (l n))
    (fun n _ hx => J (i n).1 (I.out (i n).1 (i n).2 hx)) (half_pos he)
  choose! r p H using fun t j => Metric.mem_nhdsWithin_iff.mp (Y t j (ex t j))
  refine ⟨fun t => r t/2,fun t j => half_pos (p t j),?_⟩
  filter_upwards [within,Metric.tendsto_nhds.mp T _ (half_pos he)] with z h q P w d
  have W : |S f P-(F z.2-F z.1)| ≤ B z.2-B z.1 := by
    apply payPanels w; intro A j
    obtain ⟨l,t,s⟩ := panelIn w A j
    have A' := s.trans h.2
    have R {x} (hx : x ∈ A.span) := H _ (A' t) ⟨show x ∈ Metric.ball A.tag (r A.tag) by
      rw [Metric.mem_ball,Real.dist_eq]; exact (inWindow.mp (d _ j hx)).trans_lt (half_lt_self (p _ (A' t))),A' hx⟩
    exact p294_l15 t.1 t.2 (m t.1) (m t.2) (R (left_mem_Icc.mpr l.le)) (R (right_mem_Icc.mpr l.le))
  rw [← J (h.2 (left_mem_Icc.mpr h.1.le)) (h.2 (right_mem_Icc.mpr h.1.le))] at W
  rw [Real.dist_eq] at q; exact abs_le.mpr (by constructor <;> linarith [abs_le.mp W,abs_lt.mp q,k z.1,k z.2])

abbrev Prefix (f : ℝ → ℝ) (a : ℝ) := ∀ y > a, G f a y

theorem theorem_10_3_2 : HasRay f a L ↔ Prefix f a ∧ Tendsto (GI f a) atTop (𝓝 L) := by
  let E := map (fun y => (a,y)) (atTop : Filter ℝ)
  have A : HasRay f a L ↔ AtEnds (Ici a) E f L := by
    constructor
    · intro h e p; obtain ⟨δ,d,k,r,W⟩ := h e p
      exact ⟨δ,k,eventually_map.mpr ((eventually_ge_atTop (1/d)).mono fun y i P j q => W _ _ ⟨j,q,i⟩)⟩
    intro h e p; obtain ⟨δ,k,W⟩ := h e p; obtain ⟨t,T⟩ := eventually_atTop.mp (eventually_map.mp W)
    let b := max 1 t; have q : 0 < b := lt_of_lt_of_le one_pos (le_max_left ..)
    exact ⟨δ,1/b,k,by positivity,fun y P j => T y ((le_max_right 1 t).trans (by simpa [b] using j.2.2)) P j.1 j.2.1⟩
  have R := endsHake (D := Ici a) (E := E) (f := f) (L := L) (fun x i y _ _ =>
    eventually_map.mpr ((eventually_ge_atTop y).mono fun t k => ⟨i,k⟩)) (eventually_map.mpr
      ((eventually_gt_atTop a).mono fun t j => ⟨j,fun _ k => k.1⟩)) ordConnected_Ici
    (fun _ => a) (fun n => a+n+1) (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun n => ⟨le_refl a,by simp; linarith [Nat.cast_nonneg (α := ℝ) n]⟩) (by
      intro t i; obtain ⟨n,h⟩ := exists_nat_gt (t-a); have z : t < a+n+1 := by linarith
      exact ⟨n,⟨i,z.le⟩,by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds z)] with x j k using ⟨j,k.le⟩⟩)
  rw [A,R]; simp only [E,tendsto_map'_iff,Function.comp_def]
  exact and_congr_left' ⟨fun h y i => h _ (le_refl a) _ i.le i,fun h x i y _ j => (h _ (lt_of_le_of_lt i j)).subinterval i j.le le_rfl⟩

theorem p310_l48 : HasLeft f b L ↔ (∀ x < b, G f x b) ∧ Tendsto (fun x => GI f x b) atBot (𝓝 L) := by
  let E := map (fun x => (x,b)) (atBot : Filter ℝ)
  have A : HasLeft f b L ↔ AtEnds (Iic b) E f L := by
    constructor
    · intro h e p; obtain ⟨d,δ,r,k,W⟩ := h e p
      exact ⟨δ,k,eventually_map.mpr ((eventually_le_atBot (-1/d)).mono fun y i P j q => W _ _ ⟨j,q,i⟩)⟩
    intro h e p; obtain ⟨δ,k,W⟩ := h e p; obtain ⟨t,T⟩ := eventually_atBot.mp (eventually_map.mp W)
    let c := max 1 (-t); have q : 0 < c := lt_of_lt_of_le one_pos (le_max_left ..)
    refine ⟨1/c,δ,by positivity,k,fun y P j => T y ?_ P j.1 j.2.1⟩
    have w := j.2.2; rw [neg_div,one_div_one_div] at w; unfold c at w; linarith [le_max_right 1 (-t)]
  have R := endsHake (D := Iic b) (E := E) (f := f) (L := L) (fun x _ y i _ =>
    eventually_map.mpr ((eventually_le_atBot x).mono fun t k => ⟨k,i⟩)) (eventually_map.mpr
      ((eventually_lt_atBot b).mono fun t j => ⟨j,fun _ k => k.2⟩)) ordConnected_Iic
    (fun n => b-n-1) (fun _ => b) (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun n => ⟨by simp; linarith [Nat.cast_nonneg (α := ℝ) n],le_refl b⟩) (by
      intro t i; obtain ⟨n,h⟩ := exists_nat_gt (b-t); have z : b-n-1 < t := by linarith
      exact ⟨n,⟨z.le,i⟩,by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds z)] with x j k using ⟨k.le,j⟩⟩)
  rw [A,R]; simp only [E,tendsto_map'_iff,Function.comp_def]
  exact and_congr_left' ⟨fun h x i => h _ i.le _ (le_refl b) i,fun h x _ y i j => (h _ (j.trans_le i)).subinterval le_rfl j.le i⟩

abbrev farEnds : Filter (ℝ × ℝ) := atBot ×ˢ atTop

theorem theorem_10_3_6 : HasLine f L ↔ (∀ x y, x < y → G f x y) ∧
    Tendsto (fun z : ℝ × ℝ => GI f z.1 z.2) farEnds (𝓝 L) := by
  have A : HasLine f L ↔ AtEnds univ farEnds f L := by
    constructor
    · intro h e p; obtain ⟨d,δ,r,m,k,n,W⟩ := h e p
      exact ⟨δ,fun x _ => k x,((eventually_le_atBot (-1/d)).prod_mk (eventually_ge_atTop (1/r))).mono
        fun z i P j q => W _ _ _ ⟨j,q,i⟩⟩
    intro h e p; obtain ⟨δ,k,W⟩ := h e p
    obtain ⟨s,i,u,j,v⟩ := eventually_prod_iff.mp W
    obtain ⟨a,m⟩ := eventually_atBot.mp i; obtain ⟨b,n⟩ := eventually_atTop.mp j
    refine ⟨1/max 1 (-a),δ,1/max 1 b,by positivity,fun _ => k _ trivial,by positivity,fun x y P z =>
      v (m x ?_) (n y ?_) _ z.1 z.2.1⟩
    · have w := z.2.2.1; rw [neg_div,one_div_one_div] at w; linarith [le_max_right 1 (-a)]
    exact (le_max_right 1 b).trans (by simpa using z.2.2.2)
  have R := endsHake (D := univ) (E := farEnds) (f := f) (L := L) (fun x _ y _ _ =>
    (eventually_le_atBot x).prod_mk (eventually_ge_atTop y))
    (((eventually_lt_atBot (0:ℝ)).prod_mk (eventually_gt_atTop (0:ℝ))).mono fun z i => ⟨i.1.trans i.2,subset_univ _⟩)
    ordConnected_univ (fun n => -(n:ℝ)-1) (fun n => n+1) (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun _ => ⟨trivial,trivial⟩) (by
      intro t _; obtain ⟨n,h⟩ := exists_nat_gt |t|; have p : -(n:ℝ)-1 < t := by linarith [abs_lt.mp h]
      have q : t < n+1 := by linarith [abs_lt.mp h]
      exact ⟨n,⟨p.le,q.le⟩,mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds p q)⟩)
  rw [A]; simpa [LocalG] using R

abbrev RightRaySubpartition := @rayFine
abbrev RightTailContainment := @p307_l16
abbrev GaugeRightRay := @definition_10_3_1_a
abbrev AbsoluteRightRay := @definition_10_3_1_b
abbrev HakeRightRay := @theorem_10_3_2
abbrev LeftRaySubpartition := @leftFine
abbrev LeftTailContainment := @p310_l24
abbrev GaugeLeftRay := @HasLeft
abbrev AbsoluteLeftRay := @LeftLeb
abbrev HakeLeftRay := @p310_l48
abbrev WholeLineSubpartition := @lineFine
abbrev GaugeWholeLine := @HasLine
abbrev AbsoluteWholeLine := @LineLeb
abbrev JointHake := @theorem_10_3_6
abbrev FineRayExists := @exercise_10_3_1

end
end Bartle.RealAnalysis.Chapter10

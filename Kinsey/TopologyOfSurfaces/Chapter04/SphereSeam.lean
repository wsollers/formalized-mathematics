import Kinsey.TopologyOfSurfaces.Chapter04.SeamOrder
import Kinsey.TopologyOfSurfaces.Chapter04.Latitude
import Kinsey.TopologyOfSurfaces.Chapter04.Bottle

/-!
Joining the two rims of a cylinder, and so the rims of two discs in the sphere, gives
the torus or the Klein bottle.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Topology Function Metric
noncomputable section

/-- A turn of one rim of the cylinder spreads over it and dies out at the other rim. -/
lemma cylinder_turn {θ : Circle → Circle} (h : Turning θ) :
    ∃ F : Cylinder ≃ₜ Cylinder, (∀ u, F (u,1) = (θ u,1)) ∧ ∀ u, F (u,0) = (u,0) := by
  obtain ⟨g,g1,gn,g2⟩ := turning_extends h
  have pos (t : unitInterval) : 0 < 2-(t:ℝ) := by linarith [t.2.2]
  have size (k : ℂ ≃ₜ ℂ) (kn : ∀ z, ‖k z‖ = ‖z‖) (p : Cylinder) :
      ‖k (((2-(p.2:ℝ):ℝ):ℂ)*p.1)‖ = 2-(p.2:ℝ) := by
    rw [kn,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg (pos _).le]
  let T (k : ℂ ≃ₜ ℂ) (kn : ∀ z, ‖k z‖ = ‖z‖) (p : Cylinder) : Cylinder :=
    (⟨k (((2-(p.2:ℝ):ℝ):ℂ)*p.1)/((2-(p.2:ℝ):ℝ):ℂ),mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div,size k kn,Complex.norm_real,Real.norm_of_nonneg (pos _).le,
        div_self (pos _).ne'])⟩,p.2)
  have Tc (k kn) : Continuous (T k kn) := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd
    exact (k.continuous.comp (by fun_prop)).div (by fun_prop)
      fun p => Complex.ofReal_ne_zero.mpr (pos _).ne'
  have inv (k l : ℂ ≃ₜ ℂ) (kn ln) (lk : ∀ z, l (k z) = z) (p) : T l ln (T k kn p) = p := by
    refine Prod.ext (Circle.ext ?_) rfl
    change l (((2-(p.2:ℝ):ℝ):ℂ)*(k (((2-(p.2:ℝ):ℝ):ℂ)*p.1)/((2-(p.2:ℝ):ℝ):ℂ)))/((2-(p.2:ℝ):ℝ):ℂ) = _
    have ne := Complex.ofReal_ne_zero.mpr (pos p.2).ne'
    rw [mul_div_cancel₀ _ ne,lk,mul_div_cancel_left₀ _ ne]
  have sn (z) : ‖g.symm z‖ = ‖z‖ := by rw [← gn,g.apply_symm_apply]
  refine ⟨⟨⟨T g gn,T g.symm sn,inv g g.symm gn sn g.symm_apply_apply,
    inv g.symm g sn gn g.apply_symm_apply⟩,
    Tc g gn,Tc g.symm sn⟩,fun u => ?_,fun u => ?_⟩
  · refine Prod.ext (Circle.ext ?_) rfl
    change g (((2-((1:unitInterval):ℝ):ℝ):ℂ)*u)/((2-((1:unitInterval):ℝ):ℝ):ℂ) = _
    rw [show (2-((1:unitInterval):ℝ):ℝ) = 1 by norm_num,Complex.ofReal_one,one_mul,div_one,g1]
  · refine Prod.ext (Circle.ext ?_) rfl
    change g (((2-((0:unitInterval):ℝ):ℝ):ℂ)*u)/((2-((0:unitInterval):ℝ):ℝ):ℂ) = _
    rw [show (2-((0:unitInterval):ℝ):ℝ) = 2 by norm_num,g2 _ (by
      rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real]; norm_num)]
    exact mul_div_cancel_left₀ _ (by norm_num)

variable {G : Type*} [TopologicalSpace G]

/-- Joining the ends of a cylinder directly gives the torus. -/
lemma ends_torus {π : Cylinder → G} (s : Sewn (fun u : Circle => ((u,1) : Cylinder))
    (fun u => (u,0)) π) : Nonempty (G ≃ₜ Torus) := by
  let f : Cylinder → Torus := fun p => (p.1,loopMap p.2)
  have fc : Continuous f := continuous_fst.prodMk (loop_cont.comp continuous_snd)
  refine p078_l02 s.quot (IsQuotientMap.of_surjective_continuous (f := f) ?_ fc) ?_
  · rintro ⟨u,v⟩
    obtain ⟨t,rfl⟩ := loop_surj v
    exact ⟨(u,t),rfl⟩
  · rintro ⟨u,x⟩ ⟨v,y⟩
    rw [s.fib]
    have e : f (u,x) = f (v,y) ↔ u = v ∧ ends x y := by
      rw [← loop_ker]; exact Prod.mk.injEq _ _ _ _ ▸ .rfl
    rw [e]
    simp only [ends,Prod.mk.injEq]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨z,⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨z,⟨rfl,rfl⟩,rfl,rfl⟩) <;> simp
    · rintro ⟨rfl,rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> simp

lemma loop_symm (x : unitInterval) : loopMap (unitInterval.symm x) = (loopMap x)⁻¹ := by
  change Circle.exp (2*Real.pi*(1-(x:ℝ))) = (Circle.exp (2*Real.pi*x))⁻¹
  rw [show 2*Real.pi*(1-(x:ℝ)) = 2*Real.pi-2*Real.pi*x by ring,Circle.exp_sub,Circle.exp_two_pi,
    one_div]

/-- Joining the ends of a cylinder with one reversed gives the Klein bottle. -/
lemma ends_klein {π : Cylinder → G} (s : Sewn (fun u : Circle => ((u,1) : Cylinder))
    (fun u => (u⁻¹,0)) π) : Nonempty (G ≃ₜ KleinBottle) := by
  obtain ⟨e⟩ := p073_l09
  have q : IsQuotientMap (rangeFactorization Bottle.model) :=
    IsQuotientMap.of_surjective_continuous rangeFactorization_surjective
      Bottle.model_cont.rangeFactorization
  obtain ⟨f⟩ := p078_l02 (s.quot.comp (IsQuotientMap.of_surjective_continuous cylinder_surj
    cylinder_cont)) q (fun p q => by
      obtain ⟨x,a⟩ := p
      obtain ⟨y,b⟩ := q
      change π (loopMap x,a) = π (loopMap y,b) ↔ _
      rw [s.fib,Subtype.ext_iff]
      change _ ↔ Bottle.model _ = Bottle.model _
      have k : KleinSeams (x,a) (y,b) ↔ (loopMap x = loopMap y ∧ a = b) ∨
          (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ (loopMap x)⁻¹ = loopMap y) := by
        rw [loop_ker,← loop_symm,loop_ker]; rfl
      rw [Bottle.fibers,k]
      simp only [Prod.mk.injEq]
      constructor
      · rintro (h | ⟨z,⟨rfl,rfl⟩,h,rfl⟩ | ⟨z,⟨h,rfl⟩,rfl,rfl⟩)
        · exact .inl h
        · exact .inr ⟨.inr ⟨rfl,rfl⟩,h.symm⟩
        · exact .inr ⟨.inl ⟨rfl,rfl⟩,by rw [h,inv_inv]⟩
      · rintro (h | ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,h⟩)
        · exact .inl h
        · exact .inr (.inr ⟨_,⟨by rw [← h,inv_inv],rfl⟩,rfl,rfl⟩)
        · exact .inr (.inl ⟨_,⟨rfl,rfl⟩,h.symm,rfl⟩))
  exact ⟨f.trans e.symm⟩

theorem cylinder_torus {φ : Circle ≃ₜ Circle} (h : Turning φ) {π : Cylinder → G}
    (s : Sewn (fun u : Circle => ((u,1) : Cylinder)) (fun u => (φ u,0)) π) :
    Nonempty (G ≃ₜ Torus) := by
  obtain ⟨F,f1,f0⟩ := cylinder_turn h
  have t : Sewn (fun u : Circle => ((u,1) : Cylinder)) (fun u => (u,0)) (π ∘ F.symm) := {
    quot := s.quot.comp F.symm.isQuotientMap
    fib := fun x y => by
      change π (F.symm x) = π (F.symm y) ↔ _
      rw [s.fib,F.symm.injective.eq_iff]
      simp only [F.symm_apply_eq,f1,f0]
      refine or_congr .rfl (or_congr ?_ ?_)
      · exact (φ.surjective.exists (p := fun z => x = (z,1) ∧ y = (z,0))).symm
      · exact (φ.surjective.exists (p := fun z => x = (z,0) ∧ y = (z,1))).symm
    cont_left := by fun_prop
    cont_right := by fun_prop
    inj_left := fun _ _ h => congrArg Prod.fst h
    inj_right := fun _ _ h => congrArg Prod.fst h
    apart := fun u v h => one_ne_zero (congrArg Prod.snd h) }
  exact ends_torus t

theorem cylinder_klein {φ : Circle ≃ₜ Circle} (h : Turning fun z => (φ z)⁻¹) {π : Cylinder → G}
    (s : Sewn (fun u : Circle => ((u,1) : Cylinder)) (fun u => (φ u,0)) π) :
    Nonempty (G ≃ₜ KleinBottle) := by
  obtain ⟨F,f1,f0⟩ := cylinder_turn h
  let ψ := φ.trans (Homeomorph.inv Circle)
  have t : Sewn (fun u : Circle => ((u,1) : Cylinder)) (fun u => (u⁻¹,0)) (π ∘ F.symm) := {
    quot := s.quot.comp F.symm.isQuotientMap
    fib := fun x y => by
      change π (F.symm x) = π (F.symm y) ↔ _
      rw [s.fib,F.symm.injective.eq_iff]
      simp only [F.symm_apply_eq,f1,f0]
      refine or_congr .rfl (or_congr ?_ ?_)
      · refine Iff.trans ?_ (ψ.surjective.exists (p := fun z => x = (z,1) ∧ y = (z⁻¹,0))).symm
        simp [ψ]
      · refine Iff.trans ?_ (ψ.surjective.exists (p := fun z => x = (z⁻¹,0) ∧ y = (z,1))).symm
        simp [ψ]
    cont_left := by fun_prop
    cont_right := by fun_prop
    inj_left := fun _ _ h => congrArg Prod.fst h
    inj_right := fun _ _ h => inv_injective (congrArg Prod.fst h)
    apart := fun u v h => one_ne_zero (congrArg Prod.snd h) }
  exact ends_klein t

/-- A round cap of the sphere, above or below. -/
def capMap (s : ℝ) (hs : s^2 = 1) (z : Chapter01.Disc) : Chapter01.Globe :=
  ⟨(((latitude (1/2) : ℝ) : ℂ)*z.val,s*Real.sqrt (1-Complex.normSq (((latitude (1/2) : ℝ) : ℂ)*z.val))),by
    have a : Complex.normSq z.val ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      have := mem_closedBall_zero_iff.mp z.2
      nlinarith [norm_nonneg z.val]
    have l : latitude (1/2)*latitude (1/2) = 3/4 := by
      unfold latitude; rw [Real.mul_self_sqrt] <;> norm_num
    change Complex.normSq _+(s*_)^2 = 1
    rw [mul_pow,hs,Real.sq_sqrt (by rw [Complex.normSq_mul,Complex.normSq_ofReal,l]; linarith)]
    ring⟩

lemma lat_sq : latitude (1/2)*latitude (1/2) = 3/4 := by
  unfold latitude; rw [Real.mul_self_sqrt] <;> norm_num

lemma lat_pos : 0 < latitude (1/2) := Real.sqrt_pos.mpr (by norm_num)

lemma cap_cont (s hs) : Continuous (capMap s hs) := by
  unfold capMap
  refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (continuous_const.mul ?_)) _
  exact (continuous_const.sub (Complex.continuous_normSq.comp (by fun_prop))).sqrt

lemma cap_inj (s hs) : Injective (capMap s hs) := fun _ _ h =>
  Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr lat_pos.ne')
    (congrArg (fun x : Chapter01.Globe => x.val.1) h))

lemma cap_height (s hs) (z : Chapter01.Disc) :
    s*(capMap s hs z).val.2 = Real.sqrt (1-3/4*Complex.normSq z.val) := by
  change s*(s*Real.sqrt (1-Complex.normSq _)) = _
  rw [← mul_assoc,← sq,hs,one_mul,Complex.normSq_mul,Complex.normSq_ofReal,lat_sq]

lemma cap_core (s hs) : capMap s hs '' {z | ‖z.val‖ < 1} = {x | 1/2 < s*x.val.2} := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change 1/2 < s*(capMap s hs z).val.2
    rw [cap_height]
    change ‖z.val‖ < 1 at hz
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z.val]
  · intro hx
    change 1/2 < s*x.val.2 at hx
    have e : Complex.normSq x.val.1+x.val.2^2 = 1 := x.2
    have e' : Complex.normSq x.val.1+(s*x.val.2)^2 = 1 := by rw [mul_pow,hs]; linarith
    have ne := Complex.ofReal_ne_zero.mpr lat_pos.ne'
    have n : ‖x.val.1/((latitude (1/2) : ℝ) : ℂ)‖ < 1 := by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg lat_pos.le,div_lt_one lat_pos]
      have l := lat_sq
      rw [Complex.normSq_eq_norm_sq] at e'
      nlinarith [norm_nonneg x.val.1,lat_pos]
    refine ⟨⟨_,mem_closedBall_zero_iff.mpr n.le⟩,n,Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact mul_div_cancel₀ _ ne
    · change s*Real.sqrt (1-Complex.normSq (_*(_/_))) = _
      rw [mul_div_cancel₀ _ ne,show 1-Complex.normSq x.val.1 = (s*x.val.2)^2 by linarith,
        Real.sqrt_sq (by linarith),← mul_assoc,← sq,hs,one_mul]

lemma cap_low (s hs) (z : Chapter01.Disc) : 1/2 ≤ s*(capMap s hs z).val.2 := by
  rw [cap_height]
  refine Real.le_sqrt_of_sq_le ?_
  rw [Complex.normSq_eq_norm_sq]
  have := mem_closedBall_zero_iff.mp z.2
  nlinarith [norm_nonneg z.val]

def capPatch (s : ℝ) (hs : s^2 = 1) : Patch Chapter01.Globe where
  map := capMap s hs
  embedding := ((cap_cont s hs).isClosedEmbedding (cap_inj s hs)).isEmbedding
  openCore := by rw [cap_core]; exact isOpen_lt continuous_const (by fun_prop)

lemma cap_rim (s hs) (u : Circle) : (capMap s hs (Chapter01.rim u)).val =
    ((((latitude (1/2) : ℝ) : ℂ)*u,s*(1/2)) : ℂ × ℝ) := by
  refine Prod.ext rfl ?_
  have h := cap_height s hs (Chapter01.rim u)
  have : Complex.normSq (Chapter01.rim u).val = 1 := Circle.normSq_coe u
  rw [this,show (1-3/4*1 : ℝ) = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)] at h
  change _ = s*(1/2)
  rw [← h,← mul_assoc,← sq,hs,one_mul]

/-- The sphere without two round caps is a cylinder, whose ends are the rims. -/
theorem capped_cylinder : ∃ (p q : Patch Chapter01.Globe) (d : Disjoint (range p.map) (range q.map))
    (e : Cylinder ≃ₜ TwoHoles p q), (∀ u, e (u,1) = firstRim p q d u) ∧
      ∀ u, e (u,0) = secondRim p q d u := by
  let p := capPatch 1 (by norm_num)
  let q := capPatch (-1) (by norm_num)
  have d : Disjoint (range p.map) (range q.map) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z,rfl⟩ ⟨w,h⟩
    have a := cap_low 1 (by norm_num) z
    have b := cap_low (-1) (by norm_num) w
    have h' : capMap (-1) (by norm_num) w = capMap 1 (by norm_num) z := h
    rw [h'] at b
    linarith
  have zc : Continuous zone := by
    unfold zone
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.mul ?_ (by fun_prop)) (by fun_prop)) _
    exact Complex.continuous_ofReal.comp
      (continuous_const.sub (Continuous.pow (by fun_prop) 2)).sqrt
  have rz : range zone = (p.core ∪ q.core)ᶜ := by
    have cp : p.core = {x | 1/2 < 1*x.val.2} := cap_core 1 (by norm_num)
    have cq : q.core = {x | 1/2 < (-1)*x.val.2} := cap_core (-1) (by norm_num)
    rw [cp,cq]
    ext x
    simp only [mem_compl_iff,mem_union,mem_setOf_eq,not_or,not_lt]
    constructor
    · rintro ⟨⟨u,t⟩,rfl⟩
      change 1*((t:ℝ)-1/2) ≤ 1/2 ∧ (-1)*((t:ℝ)-1/2) ≤ 1/2
      constructor <;> linarith [t.2.1,t.2.2]
    · rintro ⟨a,b⟩
      let t : unitInterval := ⟨x.val.2+1/2,by constructor <;> linarith⟩
      refine ⟨(Circle.exp x.val.1.arg,t),Subtype.ext (Prod.ext ?_ ?_)⟩
      · have hn : latitude (t.val-1/2) = ‖x.val.1‖ := by
          have h : Complex.normSq x.val.1+x.val.2^2 = 1 := x.2
          unfold latitude
          rw [show t.val-1/2 = x.val.2 by dsimp [t]; ring,
            show 1-x.val.2^2 = Complex.normSq x.val.1 by linarith,Complex.normSq_eq_norm_sq,
            Real.sqrt_sq (norm_nonneg _)]
        change ((latitude (t.val-1/2) : ℝ) : ℂ)*(Circle.exp x.val.1.arg : ℂ) = _
        rw [hn]
        exact Complex.norm_mul_exp_arg_mul_I _
      · change t.val-1/2 = x.val.2
        dsimp [t]; ring
  refine ⟨p,q,d,(zc.isClosedEmbedding zone_inj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr rz),fun u => Subtype.ext (Subtype.ext ?_),
    fun u => Subtype.ext (Subtype.ext ?_)⟩
  · refine Eq.trans ?_ (cap_rim 1 (by norm_num) u).symm
    change (((latitude ((1:ℝ)-1/2) : ℝ) : ℂ)*u,(1:ℝ)-1/2) = _
    norm_num
  · refine Eq.trans ?_ (cap_rim (-1) (by norm_num) u).symm
    change (((latitude ((0:ℝ)-1/2) : ℝ) : ℂ)*u,(0:ℝ)-1/2) = _
    rw [show latitude ((0:ℝ)-1/2) = latitude (1/2) by unfold latitude; norm_num]
    norm_num

end
end Kinsey.TopologyOfSurfaces.Chapter04

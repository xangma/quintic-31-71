module
public import Quintic.Support

/-! Necessary integral quartic equations for the descent classes. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Descent
open NumberField Case
open UniqueFactorizationMonoid

def quartic {A : Type*} [CommRing A] (dual : Bool) (t d r s : A) :=
  t*((t*r^2)^2 + (if dual then 5 else -10)*(t*r^2)*(d*s^2)+5*(d*s^2)^2)

def Cover {A : Type*} [CommRing A] (dual : Bool) (t d : A) : Prop :=
  ∃ r s w : A, IsCoprime r s ∧ w^2 = quartic dual t d r s

theorem cover_of_point {A F : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [Field F] [Algebra A F] [IsFractionRing A F] (dual : Bool) {t d : A}
    {x y z : F} (hx : x ≠ 0) (hz : x = algebraMap A F t*z^2)
    (he : y^2 = x*(x^2+(if dual then 5 else -10)*algebraMap A F d*x+5*(algebraMap A F d)^2)) :
    Cover dual t d := by
  let φ := algebraMap A F
  let m := IsFractionRing.num A z
  let n : A := IsFractionRing.den A z
  have hn : n ≠ 0 := nonZeroDivisors.coe_ne_zero (IsFractionRing.den A z)
  have hn' : φ n ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective A F)).mpr hn
  have eq : φ m / φ n = z := IsFractionRing.mk'_num_den' A z
  have hm : φ m ≠ 0 := by intro h; rw [h,zero_div] at eq; apply hx; rw [hz,← eq]; ring
  have hc : IsCoprime m n := (IsFractionRing.num_den_reduced A z).isCoprime
  have hs : (y * φ n ^ 3 / φ m)^2 = φ (quartic dual t d m n) := by
    change x = φ t * z^2 at hz
    change y^2 = x*(x^2+(if dual then 5 else -10)*φ d*x+5*(φ d)^2) at he
    rw [div_pow,mul_pow,he,hz,← eq]
    simp only [quartic,map_mul,map_add,map_pow,map_ofNat,apply_ite φ,map_neg]
    field_simp
  have hi : IsIntegral A ((y*φ n^3/φ m)^2) := hs ▸ isIntegral_algebraMap
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 2) hi
  refine ⟨m,n,w,hc,?_⟩
  apply IsFractionRing.injective A F
  rw [map_pow,hw]; exact hs

theorem transfer {A B : Type*} [CommRing A] [CommRing B] {dual : Bool} {t d : A}
    (φ : A →+* B) (h : Cover dual t d) : Cover dual (φ t) (φ d) := by
  obtain ⟨r,s,w,hc,hw⟩ := h
  exact ⟨φ r,φ s,φ w,hc.map φ,by
    rw [← map_pow,hw]; simp only [quartic,map_mul,map_add,map_pow,map_ofNat,apply_ite φ,map_neg]⟩

variable (i : Case)

def classVec (m : Fin 32) (e f : Bool) :=
  prodV i [unitVec i m, if e then fiveVec i else Vec.one, if f then pVec i else Vec.one]

def dVec := mulV i (pVec i) (unitVec i (mask i))

theorem cover_abscissa (dual : Bool) {x y : K i}
    (hp : (curve i dual).Nonsingular x y) (hx : x ≠ 0)
    {m : Fin 32} {e f : Bool} {r : K i} (hr : x = (rep i m e f : K i)*r^2) :
    Cover dual ((classVec i m e f).atRoot (rootInt i)) ((dVec i).atRoot (rootInt i)) := by
  let h : K i := inK i (hVec i)
  have hh : h ≠ 0 := by
    intro hz
    apply D_ne i
    rw [D_eq,show (inK i (hVec i) : K i) = 0 from hz]; ring
  have he := ((curve i dual).equation_iff x y).mp hp.1
  have eq : (y/h^3)^2 = (x/h^2)*((x/h^2)^2+
      (if dual then 5 else -10)*algebraMap (𝓞 (K i)) (K i) (reducedD i)*(x/h^2)+
      5*(algebraMap (𝓞 (K i)) (K i) (reducedD i))^2) := by
    have hd : D i = algebraMap (𝓞 (K i)) (K i) (reducedD i)*h^2 := D_eq i
    cases dual <;> simp [curve,hd] at he ⊢ <;> field_simp <;> linear_combination he
  have he' : x/h^2 = algebraMap (𝓞 (K i)) (K i) (rep i m e f)*(r/h)^2 := by
    rw [hr,div_pow,← mul_div_assoc]
  have c := transfer (toSmall i).toRingHom
    (cover_of_point dual (div_ne_zero hx (pow_ne_zero _ hh)) he' eq)
  change Cover dual (toSmall i (rep i m e f)) (toSmall i (reducedD i)) at c
  cases e <;> cases f <;> simp only [rep,reducedD,inK,map_mul,change_unit,
    RingEquiv.apply_symm_apply, Bool.false_eq_true,ite_false,ite_true,
    classVec,dVec,prodV,eval_mulV (rootInt_rel i),
    show Vec.one.atRoot (rootInt i) = 1 by simp [Vec.one,Vec.atRoot],mul_one,one_mul] at c ⊢ <;>
    exact c

section Normalize
variable {A : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]

omit [IsDomain A] [IsPrincipalIdealRing A] in
theorem scale_cover {t d r s w : A} {dual : Bool} (h : w^2 = quartic dual t d r s)
    (a : A) : (w*a^2)^2 = quartic dual t d (r*a) (s*a) := by
  rw [mul_pow,h]; unfold quartic; ring

theorem divide_cover {t d r s w l b u : A} (h : w^2 = quartic false t d r s)
    (hl : l*b = 2) (hu : t*r^2-5*d*s^2 = l*u) (hl0 : l ≠ 0) :
    ∃ v, v^2 = t*(u^2-5*b^2*(d*s^2)^2) := by
  have he : w^2 = l^2*(t*(u^2-5*b^2*(d*s^2)^2)) := by
    rw [h]
    unfold quartic
    simp only [Bool.false_eq_true,ite_false]
    calc
      _ = t*((t*r^2-5*d*s^2)^2-5*(l*b)^2*(d*s^2)^2) := by rw [hl]; ring
      _ = _ := by rw [hu]; ring
  obtain ⟨v,hv⟩ := (pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp (show l^2 ∣ w^2 from ⟨_,he⟩)
  rw [hv,mul_pow] at he
  exact ⟨v,mul_left_cancel₀ (pow_ne_zero _ hl0) he⟩
end Normalize
end Beal.Quintic.Descent

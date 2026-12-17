module
public import Quintic.Orientation

/-! Global square-class support on both isogenous models.
The proof works with a reduced fraction for the abscissa. -/
@[expose] public section
namespace Beal.Quintic.Descent
open Case NumberField

section Fraction
variable {A F : Type*} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [Field F] [Algebra A F] [IsFractionRing A F]

theorem support {a b : A} {x y : F} (hx : x ≠ 0)
    (he : y^2 = x * (x^2 + algebraMap A F a*x + algebraMap A F b)) :
    ∃ t : A, Squarefree t ∧ t ∣ b ∧ ∃ r : F, x = algebraMap A F t * r^2 := by
  let φ := algebraMap A F
  let m := IsFractionRing.num A x
  let n : A := IsFractionRing.den A x
  have hn : n ≠ 0 := nonZeroDivisors.coe_ne_zero (IsFractionRing.den A x)
  have hn' : φ n ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective A F)).mpr hn
  have eq : φ m / φ n = x := IsFractionRing.mk'_num_den' A x
  have hm : m ≠ 0 := by intro h; rw [h,map_zero,zero_div] at eq; exact hx eq.symm
  have hc : IsCoprime m n := (IsFractionRing.num_den_reduced A x).isCoprime
  obtain ⟨e,t,het,ht⟩ := exists_sq_mul_squarefree (m*n)
  have he0 : e ≠ 0 := by
    intro h; rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul] at het
    exact mul_ne_zero hm hn het.symm
  have he' : φ e ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective A F)).mpr he0
  let B := m^2+(a*m+b*n)*n
  have hs : (y * φ n ^ 2 / φ e)^2 = φ (t*B) := by
    have hφ : φ e ^ 2 * φ t = φ m * φ n := by rw [← map_pow, ← map_mul, het,map_mul]
    change y^2 = x*(x^2+φ a*x+φ b) at he
    rw [div_pow,mul_pow,he,← eq]
    simp only [B,map_mul,map_add,map_pow]
    field_simp
    linear_combination -(φ m ^ 2 + φ a * φ m * φ n + φ b * φ n ^ 2) * hφ
  have hi : IsIntegral A ((y*φ n^2/φ e)^2) := hs ▸ isIntegral_algebraMap
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 2) hi
  have htB : t ∣ B := by
    apply ht.dvd_of_isSquare_mul
    refine ⟨w,?_⟩
    apply IsFractionRing.injective A F
    rw [map_mul _ w w,hw,← sq]; exact hs.symm
  have hcn : IsCoprime t n :=
    (hc.pow_left.add_mul_right_left (a*m+b*n)).of_isCoprime_of_dvd_left htB
  have htm := hcn.dvd_of_dvd_mul_right (show t ∣ m*n from ⟨e^2,het.symm.trans (mul_comm _ _)⟩)
  refine ⟨t,ht,?_,φ e / φ n,?_⟩
  · apply (hcn.pow_right (n := 2)).dvd_of_dvd_mul_right
    have h := dvd_sub htB (dvd_mul_of_dvd_left htm (m+a*n))
    convert h using 1
    unfold B; ring
  · rw [← eq]
    have hφ : φ e ^ 2 * φ t = φ m * φ n := by rw [← map_pow, ← map_mul, het,map_mul]
    change _ = φ t * _
    field_simp
    linear_combination -hφ

end Fraction

def hVec : Case → Vec
  | p31 => ⟨3,-10,6,-1,0⟩
  | p71 => ⟨3479,4262,1401,46,-19⟩

def pVec : Case → Vec
  | p31 => ⟨79,-690,-256,266,98⟩
  | p71 => ⟨575,880,458,96,7⟩

def fiveVec : Case → Vec
  | p31 => ⟨-1,-8,-2,3,1⟩
  | p71 => ⟨551,681,224,7,-3⟩

noncomputable section
variable (i : Case)

def inK (v : Vec) := (toSmall i).symm (v.atRoot (rootInt i))

theorem prime_inK (v : Vec) (h : (norm i v).Prime) : Prime (inK i v) := by
  apply (MulEquiv.prime_iff (toSmall i).symm).mpr
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [norm_eq]; exact h

theorem scaled : inK i (pVec i) * inK i (hVec i)^2 = (prime i : 𝓞 (K i)) := by
  have h : prodV i [pVec i,hVec i,hVec i] = ⟨prime i,0,0,0,0⟩ := by cases i <;> decide +kernel
  have e := congrArg (fun v => (toSmall i).symm (Vec.atRoot v (rootInt i))) h
  simp only [prodV,eval_mulV (rootInt_rel i),map_mul,
    show Vec.one.atRoot (rootInt i) = 1 by simp [Vec.atRoot, Vec.one], mul_one] at e
  rw [show Vec.atRoot ⟨prime i,0,0,0,0⟩ (rootInt i) = (prime i : 𝓞 (L i))
    by simp [Vec.atRoot], map_natCast] at e
  rw [sq]; exact e

theorem pPrime : Prime (inK i (pVec i)) := by
  apply prime_inK
  rw [show norm i (pVec i) = prime i by cases i <;> decide +kernel]
  exact prime_prime i

theorem fivePrime : Prime (inK i (fiveVec i)) := by
  apply prime_inK
  rw [show norm i (fiveVec i) = 5 by cases i <;> decide +kernel]
  exact Nat.prime_five

theorem five_assoc : Associated (inK i (fiveVec i)^5) 5 := by
  obtain ⟨a,ha,h5⟩ := five_ramified i
  have hd : inK i (fiveVec i) ∣ 5 := by
    have h := Ideal.absNorm_mem (Ideal.span {(fiveVec i).atRoot (rootInt i)})
    rw [norm_eq,show norm i (fiveVec i) = 5 by cases i <;> decide +kernel,
      Ideal.mem_span_singleton] at h
    have ht := map_dvd (toSmall i).symm h
    rw [map_natCast,Nat.cast_ofNat] at ht
    exact ht
  obtain ⟨u,hu⟩ := ((fivePrime i).dvd_prime_iff_associated ha).mp
    ((fivePrime i).dvd_of_dvd_pow (hd.trans h5.symm.dvd))
  apply Associated.trans _ h5
  exact ⟨u^5,by rw [Units.val_pow_eq_pow_val,← mul_pow,hu]⟩

private theorem divisors {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {a b t : R} (ha : Prime a) (hb : Prime b) (hd : t ∣ a*b) :
    ∃ e f : Bool, Associated ((if e then a else 1)*(if f then b else 1)) t := by
  have h {r : R} (hr : r ∣ b) : ∃ f : Bool, Associated (if f then b else 1) r := by
    rcases hb.irreducible.dvd_iff.mp hr with hu|hu
    · exact ⟨false,hu.unit,by simp⟩
    · exact ⟨true,hu⟩
  by_cases het : a ∣ t
  · obtain ⟨r,rfl⟩ := het
    obtain ⟨f,hf⟩ := h ((mul_dvd_mul_iff_left ha.ne_zero).mp hd)
    exact ⟨true,f,hf.mul_left _⟩
  · obtain ⟨f,hf⟩ := h ((ha.coprime_iff_not_dvd.mpr het).symm.dvd_of_dvd_mul_left hd)
    exact ⟨false,f,by simpa using hf⟩

def rep (m : Fin 32) (e f : Bool) : 𝓞 (K i) :=
  (unitOf i m).val * ((if e then inK i (fiveVec i) else 1)*(if f then inK i (pVec i) else 1))

def reducedD : 𝓞 (K i) := inK i (pVec i) * (unitOf i (mask i)).val

theorem support_classes {t : 𝓞 (K i)} (ht : Squarefree t) (hd : t ∣ 5*reducedD i^2) :
    ∃ (m : Fin 32) (e f : Bool) (r : 𝓞 (K i)), t = rep i m e f*r^2 := by
  have h : t ∣ (inK i (fiveVec i)*inK i (pVec i))^5 := by
    rw [reducedD,mul_pow,← mul_assoc,((unitOf i (mask i)).isUnit.pow 2).dvd_mul_right
      (a := t) (b := 5*inK i (pVec i)^2)] at hd
    rw [mul_pow]
    exact hd.trans (mul_dvd_mul (five_assoc i).symm.dvd (pow_dvd_pow _ (by decide)))
  obtain ⟨e,f,u,hu⟩ := divisors (fivePrime i) (pPrime i) ((ht.dvd_pow_iff_dvd (by decide)).mp h)
  obtain ⟨m,⟨r,hr⟩,_⟩ := unit_classes i u
  refine ⟨m,e,f,r.val,?_⟩
  rw [← hu,hr,Units.val_mul,Units.val_pow_eq_pow_val,rep]
  ring

theorem D_eq : D i = (reducedD i : K i) * (inK i (hVec i) : K i)^2 := by
  have h := congrArg (algebraMap (𝓞 (K i)) (K i)) (scaled i)
  rw [map_mul,map_pow,map_natCast] at h
  unfold D reducedD twist
  rw [← h]
  change _ = algebraMap (𝓞 (K i)) (K i) (_ * _) * _
  rw [map_mul]
  ring

theorem abscissa_support (dual : Bool) {x y : K i}
    (hp : (curve i dual).Nonsingular x y) (hx : x ≠ 0) :
    ∃ (m : Fin 32) (e f : Bool) (r : K i), x = (rep i m e f : K i)*r^2 := by
  let h : K i := inK i (hVec i)
  have hh : h ≠ 0 := by
    intro hz
    apply D_ne i
    rw [D_eq,show (inK i (hVec i) : K i) = 0 from hz]; ring
  let a := (if dual then 5 else -10) * reducedD i
  let b := 5*reducedD i^2
  have he := ((curve i dual).equation_iff x y).mp hp.1
  have eq : (y/h^3)^2 = (x/h^2)*((x/h^2)^2+
      algebraMap (𝓞 (K i)) (K i) a*(x/h^2)+algebraMap (𝓞 (K i)) (K i) b) := by
    have hd : D i = algebraMap (𝓞 (K i)) (K i) (reducedD i)*h^2 := D_eq i
    cases dual <;> simp [a,b,curve,map_ofNat,hd] at he ⊢ <;> field_simp <;>
      linear_combination he
  obtain ⟨t,ht,hd,r,hr⟩ := support (div_ne_zero hx (pow_ne_zero _ hh)) eq
  obtain ⟨m,e,f,w,hw⟩ := support_classes i ht hd
  refine ⟨m,e,f,w*r*h,?_⟩
  rw [hw,map_mul,map_pow] at hr
  rw [(div_eq_iff (pow_ne_zero 2 hh)).mp hr]
  change _ = algebraMap (𝓞 (K i)) (K i) _ * (algebraMap (𝓞 (K i)) (K i) _ * _ * _)^2
  ring

end
end Beal.Quintic.Descent

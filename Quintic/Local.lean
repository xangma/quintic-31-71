module
public import Quintic.Chart

/-! Integral arithmetic in the ramified quadratic extension at p. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Local
open QuadraticAlgebra PadicInt Case

variable (i : Case)
abbrev O := QuadraticAlgebra (Log.Zp i) (-(prime i : Log.Zp i)) 0

theorem p_odd : (2 : ZMod (prime i)) ≠ 0 := by cases i <;> decide

instance : Fact (¬ IsSquare (-(prime i : ℚ_[prime i]))) := by
  constructor
  rintro ⟨x,hx⟩
  let j := algebraMap (Log.Zp i) ℚ_[prime i]
  have he : x^2 = j (-(prime i : Log.Zp i)) := by rw [sq,← hx,map_neg,map_natCast]
  have hi : IsIntegral (Log.Zp i) (x^2) := he ▸ isIntegral_algebraMap
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 2) hi
  have he' : z^2 = -(prime i : Log.Zp i) := IsFractionRing.injective _ ℚ_[prime i]
    (by rw [map_pow,hz]; exact he)
  have hp : Prime (prime i : Log.Zp i) := prime_p
  obtain ⟨y,hy⟩ := hp.dvd_of_dvd_pow (show (prime i : Log.Zp i) ∣ z^2 by rw [he']; simp)
  rw [hy,sq,mul_assoc,show -(prime i : Log.Zp i) = prime i * (-1) by ring] at he'
  have h := congrArg PadicInt.toZMod (mul_left_cancel₀ hp.ne_zero he')
  simp at h

abbrev F := QuadraticAlgebra ℚ_[prime i] (-(prime i : ℚ_[prime i])) 0
def incl : O i →+* F i where
  toFun x := ⟨x.re,x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp
theorem inj : Function.Injective (incl i) := by
  intro x y h
  exact QuadraticAlgebra.ext (PadicInt.ext (congrArg QuadraticAlgebra.re h))
    (PadicInt.ext (congrArg QuadraticAlgebra.im h))

def s : O i := omega
theorem s_sq : s i ^ 2 = -(prime i : O i) := by
  rw [s,sq,omega_mul_omega_eq_algebraMap,map_neg,map_natCast,map_zero,zero_mul,add_zero]

def red : O i →+* ZMod (prime i) where
  toFun x := toZMod x.re
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp
  map_mul' a b := by simp [QuadraticAlgebra.re_mul]

theorem unit_iff {x : O i} : IsUnit x ↔ red i x ≠ 0 := by
  rw [isUnit_iff_norm_isUnit,← IsLocalRing.notMem_maximalIdeal,← ker_toZMod,
    RingHom.mem_ker,QuadraticAlgebra.norm_def]
  change _ ↔ PadicInt.toZMod x.re ≠ 0
  simp

def ints (φ : K i →+* F i) := (incl i).range.comap φ

variable (φ : K i →+* F i)

def proj : ints i φ →+* O i :=
  let ψ := φ.comp (ints i φ).subtype
  let f : ints i φ → O i := fun t => (show ∃ x, incl i x = ψ t from t.property).choose
  have hf (t) : incl i (f t) = ψ t :=
    (show ∃ x, incl i x = ψ t from t.property).choose_spec
  { toFun := f
    map_zero' := inj i (by rw [hf,map_zero,map_zero])
    map_one' := inj i (by rw [hf,map_one,map_one])
    map_add' a b := inj i (by rw [hf,map_add,map_add,hf,hf])
    map_mul' a b := inj i (by rw [hf,map_mul,map_mul,hf,hf]) }

theorem proj_spec (t : ints i φ) : incl i (proj i φ t) = φ t :=
  (show ∃ x, incl i x = φ t from t.property).choose_spec

theorem unit_lift (t : ints i φ) (ht : IsUnit (proj i φ t)) : IsUnit t := by
  obtain ⟨b,hb⟩ : proj i φ t ∣ 1 := ht.dvd
  have h : φ t * incl i b = 1 := by rw [← proj_spec,← map_mul,← hb,map_one]
  have hn : (t : K i) ≠ 0 := fun e => by rw [e,map_zero,zero_mul] at h; exact zero_ne_one h
  have hu : (t : K i)⁻¹ ∈ ints i φ := by
    refine ⟨b,?_⟩
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_right h
  exact IsUnit.of_mul_eq_one (⟨_,hu⟩ : ints i φ) (Subtype.ext (mul_inv_cancel₀ hn))

theorem units (x : ints i φ) : IsUnit (1+(prime i : ints i φ)*x) := by
  apply unit_lift
  rw [unit_iff]
  simp

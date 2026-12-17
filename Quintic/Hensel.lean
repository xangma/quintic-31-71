module
public import Quintic.Local

/-! High-precision certificates for the two simple Hensel lifts. -/
@[expose] public section
namespace Beal.Quintic.Local
open Polynomial PadicInt Case
section
variable {p : ℕ} [Fact p.Prime]

theorem zero_res (x : ℤ_[p]) : toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker,ker_toZMod,maximalIdeal_eq_span_p,Ideal.mem_span_singleton]

theorem hensel_precise (f : ℤ[X]) (a n : ℕ) (hn : 0 < n)
    (hf : aeval (a : ZMod (p^n)) f = 0)
    (hd : aeval (a : ZMod p) f.derivative ≠ 0) :
    ∃ z : ℤ_[p], aeval z f = 0 ∧ toZModPow n z = a := by
  let x : ℤ_[p] := a
  have hx : toZModPow n (aeval x f) = 0 := by
    have e := (Polynomial.aeval_algHom_apply (toZModPow n (p := p)).toIntAlgHom x f).symm
    simpa [x,hf] using e
  have hd' : toZMod (aeval x f.derivative) ≠ 0 := by
    intro h
    have e := (Polynomial.aeval_algHom_apply (toZMod (p := p)).toIntAlgHom x f.derivative).symm
    apply hd; simpa [x] using e.symm.trans h
  rw [← RingHom.mem_ker,ker_toZModPow,Ideal.mem_span_singleton] at hx
  have h1 := (norm_lt_one_iff_dvd _).mpr ((dvd_pow_self _ hn.ne').trans hx)
  have h2 : ‖aeval x f.derivative‖ = 1 := le_antisymm (norm_le_one _)
    (le_of_not_gt fun h => hd' ((zero_res _).mpr ((norm_lt_one_iff_dvd _).mp h)))
  obtain ⟨z,hz,he,_⟩ := hensels_lemma (F := f) (a := x) (by rw [h2,one_pow]; exact h1)
  rw [h2,norm_lt_one_iff_dvd] at he
  obtain ⟨q,hq⟩ := (f.map (algebraMap ℤ ℤ_[p])).binomExpansion x (z-x)
  simp only [eval_map_algebraMap,derivative_map,add_sub_cancel,hz] at hq
  have hm : (aeval x f.derivative + q*(z-x))*(z-x) = -aeval x f := by
    linear_combination -hq
  have hu : IsUnit (aeval x f.derivative + q*(z-x)) := by
    rw [← IsLocalRing.notMem_maximalIdeal,← ker_toZMod,RingHom.mem_ker,map_add,map_mul,
      (zero_res _).mpr he,mul_zero,add_zero]
    exact hd'
  refine ⟨z,hz,?_⟩
  have hh : (p:ℤ_[p])^n ∣ z-x := hu.dvd_mul_left.mp (by rw [hm]; exact dvd_neg.mpr hx)
  rw [← Ideal.mem_span_singleton,← ker_toZModPow, RingHom.mem_ker,map_sub,sub_eq_zero] at hh
  rw [hh]; exact map_natCast _ _
end

def coeff : Case → ℕ
  | p31 => 1
  | p71 => 21

def factor : Case → ℕ
  | p31 => 2
  | p71 => 4

noncomputable def liftPoly (i : Case) : ℤ[X] :=
  let p : ℤ := prime i
  C (coeff i : ℤ)*(5*X-10*C p*X^3+C p^2*X^5) - (1-10*C p*X^2+5*C p^2*X^4)

noncomputable def unityPoly : ℤ[X] := X^5-1

def precision : ℕ := 12
def rootT : Case → ℕ
  | p31 => 517587948849112757
  | p71 => 13411910384765941653435
def rootZ : Case → ℕ
  | p31 => 72477097614684992
  | p71 => 5529690243360075761034

variable (i : Case)

theorem get_t : ∃ t : Log.Zp i, aeval t (liftPoly i) = 0 ∧
    toZModPow precision t = rootT i := by
  apply hensel_precise _ _ _ (by decide)
  · simp only [liftPoly,map_add,map_sub,map_mul,map_pow,aeval_C,aeval_X,map_ofNat,map_one]
    cases i <;> decide +kernel
  · simp only [liftPoly,derivative_pow,derivative_mul,derivative_C,derivative_one,
      derivative_X,derivative_ofNat,map_add,map_sub,map_mul,map_pow,aeval_C,
      aeval_X,map_ofNat,map_zero,map_one]
    cases i <;> decide +kernel

theorem get_zeta : ∃ z : Log.Zp i, aeval z unityPoly = 0 ∧
    toZModPow precision z = rootZ i := by
  apply hensel_precise _ _ _ (by decide)
  · simp only [unityPoly,map_sub,map_pow,aeval_X,map_one]
    cases i <;> decide +kernel
  · simp only [unityPoly,derivative_X_pow,derivative_one,
      map_sub,map_mul,map_pow,aeval_X,map_natCast,map_zero]
    cases i <;> decide +kernel

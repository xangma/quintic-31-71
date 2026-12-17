module
public import Quintic.OrientedFactor

/-! Rational coordinates and the descent to the selected trace curve. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Quadratic
open Case
open scoped QuadraticAlgebra
variable (i : Case)

def pair (A B : ℚ) : E i := ⟨A-B,2*B⟩

theorem pair_eq {A B C D : ℚ} (h : pair i A B = pair i C D) : A = C ∧ B = D := by
  have h1 : A-B = C-D := congrArg QuadraticAlgebra.re h
  have h2 : 2*B = 2*D := congrArg QuadraticAlgebra.im h
  exact ⟨by linarith,by linarith⟩

theorem pair_mul (A B C D : ℚ) :
    pair i A B * pair i C D = pair i (A*C-prime i*B*D) (A*D+B*C) := by
  cases i <;> ext <;> norm_num [pair,prime,coeff] <;> ring

theorem pair_pow (A B : ℚ) :
    pair i A B ^ 5 = pair i (realPart (prime i) A B) (imagPart (prime i) A B) := by
  rw [show 5 = 2+2+1 by decide, pow_succ, pow_add, sq]
  simp only [pair_mul,realPart,imagPart]
  congr 1 <;> ring

theorem norm_pair (A B : ℚ) :
    (pair i A B).norm = A^2 + prime i*B^2 := by
  cases i <;> norm_num [QuadraticAlgebra.norm_def,pair,prime,coeff] <;> ring

theorem pair_ne {A B : ℚ} (ha : A ≠ 0) : pair i A B ≠ 0 := by
  intro h
  exact ha (pair_eq i (C := 0) (D := 0) (h.trans (by ext <;> simp [pair]))).1

def k : Case → ℕ
  | p31 => 2
  | p71 => 3

def excess : Case → ℕ
  | p31 => 1
  | p71 => 4

def lam := (algebraMap (R i) (E i) (w i))^2 / 2^j i

theorem lam_pow : lam i ^ k i = pair i (re i) (im i) := by
  unfold lam
  rw [div_pow,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ (by norm_num))),← pow_mul]
  cases i <;> norm_num [pair,re,im,k,j,w,pow_succ] <;>
    ext <;> norm_num [coeff,QuadraticAlgebra.Int.re_algebraMap,
      QuadraticAlgebra.Int.im_algebraMap,QuadraticAlgebra.re_ofNat,
      QuadraticAlgebra.im_ofNat]

theorem pair_f (V : ℕ) (y : ℤ) :
    algebraMap (R i) (E i) (V^2 + y*s i : R i) = pair i ((V:ℚ)^2) y := by
  have e : s i = ⟨-1,2⟩ := by cases i <;> decide +kernel
  rw [e]
  ext <;> simp [pair,sq,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast] <;> ring

theorem take_root {f u : E i} (hf : f ≠ 0) (h : f^j i = lam i * u^5) :
    ∃ v, f = pair i (re i) (im i) * v^5 := by
  refine ⟨u^k i / f^excess i,?_⟩
  rw [← lam_pow,div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hf))]
  have e : j i * k i = excess i * 5 + 1 := by cases i <;> decide
  rw [← pow_mul,← pow_mul,mul_comm (k i),← pow_succ',← e,pow_mul,h,mul_pow,
    ← pow_mul]

theorem orientation : Orientation i := by
  intro V Y Z hp
  obtain ⟨y,u,hy,hu⟩ := oriented_factor i hp
  have h := congrArg (algebraMap (R i) (E i)) hu
  rw [map_mul,map_pow,map_ofNat,map_pow,pair_f,map_mul,map_pow,map_pow] at h
  obtain ⟨v,hv⟩ := take_root i (u := algebraMap (R i) (E i) u)
    (pair_ne i (A := (V:ℚ)^2) (B := y) (by have := hp.1; positivity)) (by
      rw [lam,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ (by norm_num)),mul_comm]; exact h)
  let A := v.re + v.im/2
  let B := v.im/2
  have hAB : v = pair i A B := by ext <;> simp [pair,A,B]; ring
  rw [hAB] at hv
  have hn := congrArg QuadraticAlgebra.norm hv
  rw [map_mul,map_pow,norm_pair,norm_pair,norm_pair] at hn
  have h1 : re i ^ 2+prime i*im i^2 = 1 := by cases i <;> norm_num [re,im,prime]
  rw [h1,one_mul,show (y:ℚ)^2 = (Y:ℚ)^2 by exact_mod_cast hy,← pow_mul] at hn
  rw [pair_pow,pair_mul] at hv
  obtain ⟨hRe,hIm⟩ := pair_eq i hv
  refine ⟨A,B,hRe.symm,?_,?_⟩
  · unfold ImagEq; rw [← hIm]; exact_mod_cast hy
  · have hz : (V:ℚ)^4 + prime i*(Y:ℚ)^2 = (Z:ℚ)^5 := by exact_mod_cast hp.2.2.2.2.2
    exact (Odd.strictMono_pow (by decide : Odd 5)).injective (hn.symm.trans hz)

end Beal.Quintic.Quadratic

namespace Beal.Quintic

theorem classification_of_slope (i : Case) (hu : SlopeUniqueness i) (V Y Z : ℕ) :
    Primitive i V Y Z ↔ listed i V Y Z :=
  reduction i (Quadratic.orientation i) hu V Y Z

end Beal.Quintic

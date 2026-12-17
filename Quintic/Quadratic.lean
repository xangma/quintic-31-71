module
public import Quintic.Reduction
public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant

/-! The imaginary quadratic fields, using the generator (1+√(-p))/2. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Quadratic
open NumberField Case

def coeff : Case → ℤ
  | p31 => -8
  | p71 => -18

def j : Case → ℕ
  | p31 => 3
  | p71 => 7

variable (i : Case)
abbrev R := QuadraticAlgebra ℤ (coeff i) 1
abbrev E := QuadraticAlgebra ℚ (coeff i) ((1 : ℤ) : ℚ)

theorem discr_int : QuadraticAlgebra.discr (coeff i) 1 = -(prime i : ℤ) := by
  cases i <;> norm_num [QuadraticAlgebra.discr_def, coeff,prime]

instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (coeff i) 1)) := by
  rw [discr_int]
  constructor; rintro ⟨x,hx⟩
  have hp := (prime_prime i).pos
  nlinarith [mul_self_nonneg x]

instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (coeff i : ℚ) ((1 : ℤ) : ℚ))) := by
  constructor
  rintro ⟨x,hx⟩
  cases i <;> norm_num [QuadraticAlgebra.discr_def,coeff] at hx <;> nlinarith [mul_self_nonneg x]

instance : NumberField (E i) where

instance : IsIntegralClosure (R i) ℤ (E i) := by
  rw [QuadraticAlgebra.Int.isIntegralClosure_iff]
  have h : QuadraticAlgebra.discr (coeff i) 1 = 4*coeff i+1 := by
    rw [QuadraticAlgebra.discr_def]; ring
  rw [h,Int.isFundamentalDiscr_four_mul_add_one,← h,discr_int]
  apply Prime.squarefree
  rw [Int.prime_iff_natAbs_prime,Int.natAbs_neg,Int.natAbs_natCast]
  exact prime_prime i

def equiv : R i ≃ₐ[ℤ] 𝓞 (E i) :=
  (NumberField.RingOfIntegers.equiv (K := E i) (R i)).symm.toIntAlgEquiv

theorem norm_int (x : R i) : N (equiv i x) = x.norm.natAbs := by
  rw [N,Ideal.absNorm_span_singleton,Algebra.norm_eq_of_algEquiv, Algebra.norm_apply]
  exact congrArg Int.natAbs (QuadraticAlgebra.det_toLinearMap_eq_norm x)

theorem dim : Module.finrank ℚ (E i) = 2 := QuadraticAlgebra.finrank_eq_two _ _

theorem discr_eq : NumberField.discr (E i) = -(prime i : ℤ) := by
  let b := QuadraticAlgebra.basis (coeff i) 1
  rw [← NumberField.discr_eq_discr _ (b.map (equiv i).toLinearEquiv)]
  change Algebra.discr ℤ (equiv i ∘ b) = _
  rw [← Algebra.discr_eq_discr_of_algEquiv,← discr_int, Algebra.discr, Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply,Algebra.traceForm_apply,QuadraticAlgebra.trace_def,b,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,
    QuadraticAlgebra.discr_def]
  ring

def bound : Case → ℕ
  | p31 => 3
  | p71 => 5

theorem small_norm (n : ℕ)
    (hn : (n : ℝ) ≤ (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces (E i) *
      ((Nat.factorial (Module.finrank ℚ (E i)) : ℝ) /
       (Module.finrank ℚ (E i) : ℝ) ^ Module.finrank ℚ (E i) *
       Real.sqrt |(NumberField.discr (E i) : ℝ)|)) : n ≤ bound i := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank (E i)
  rw [dim] at h
  have hfac : (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces (E i) ≤ 4/3 := by
    have hle : InfinitePlace.nrComplexPlaces (E i) ≤ 1 := by omega
    interval_cases InfinitePlace.nrComplexPlaces (E i)
    · norm_num
    · rw [pow_one]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        Real.pi_gt_three.le
  rw [dim,discr_eq] at hn
  norm_num [Nat.factorial] at hn
  have h' := hn.trans (mul_le_mul_of_nonneg_right hfac (by positivity))
  suffices hlt : (n:ℝ) < (bound i:ℝ)+1 by exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
  cases i
  · norm_num [prime] at h'; rw [bound]
    have : Real.sqrt 31 < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    push_cast; linarith
  · norm_num [prime] at h'; rw [bound]
    have : Real.sqrt 71 < 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    push_cast; linarith

end Beal.Quintic.Quadratic

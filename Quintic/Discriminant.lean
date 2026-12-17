module
public import Quintic.Masks

/-! A second generator in each field gives a small discriminant multiple.
The power basis need not be proved maximal for the Minkowski argument. -/
@[expose] public section
noncomputable section
open Polynomial NumberField

namespace Beal.Quintic
open Case

def smallPoly : Case → ℤ[X]
  | p31 => X^5 - C 10 * X^3 + C 20 * X - C 2
  | p71 => X^5 - C 80 * X^3 - C 400 * X^2 - C 710 * X - C 426

variable (i : Case)
theorem smallLeading : (smallPoly i).coeff 5 = 1 := by
  cases i <;> norm_num [smallPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]

theorem smallDegree : (smallPoly i).natDegree = 5 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [smallLeading]; decide)
  cases i <;> rw [smallPoly] <;> compute_degree!

theorem smallMonic : (smallPoly i).Monic := by
  rw [Monic.def, leadingCoeff, smallDegree, smallLeading]

theorem smallIrred : Irreducible (smallPoly i) := by
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr (by norm_num)
  apply irreducible_of_eisenstein_criterion hP _ _ _ _ (smallMonic i).isPrimitive
  · rw [(smallMonic i).leadingCoeff, Ideal.mem_span_singleton]; norm_num
  · intro n hn
    rw [coe_lt_degree, smallDegree] at hn
    rw [Ideal.mem_span_singleton]
    cases i <;> interval_cases n <;>
      norm_num [smallPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]
  · rw [← natDegree_pos_iff_degree_pos, smallDegree]; decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    cases i <;> norm_num [smallPoly]

def h := (smallPoly i).map (algebraMap ℤ ℚ)
theorem hm : (h i).Monic := (smallMonic i).map _
theorem hd : (h i).natDegree = 5 := by rw [h, (smallMonic i).natDegree_map, smallDegree]

instance : Fact (Irreducible (h i)) :=
  ⟨(smallMonic i).isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp (smallIrred i)⟩

abbrev L := AdjoinRoot (h i)
instance : NumberField (L i) where

def α : L i := AdjoinRoot.root _

theorem alpha_rel : aeval (α i) (smallPoly i) = 0 := by
  rw [← aeval_map_algebraMap ℚ]
  exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self

def original : (i : Case) → L i
  | p31 => let x := α p31; x^2 - 4
  | p71 => let x := α p71; 3*x^4 - 7*x^3 - 224*x^2 - 676*x - 536

theorem original_rel : aeval (original i) (poly i) = 0 := by
  have hr := alpha_rel i
  cases i <;> simp only [original, poly, smallPoly, map_add, map_mul, map_sub, map_pow,
    aeval_X, map_ofNat] at hr ⊢
  · set x := α p31
    linear_combination (x^5 - 10*x^3 + 20*x + 2) * hr
  · set x := α p71
    linear_combination (243*x^15 - 2835*x^14 - 58050*x^13 + 412470*x^12 + 7352745*x^11 -
      7519699*x^10 - 459520570*x^9 - 1785412580*x^8 + 6459276410*x^7 + 80540056920*x^6 +
      330096924182*x^5 + 766007894580*x^4 + 1098999625300*x^3 + 968323466100*x^2 +
      481739155060*x + 103822959956) * hr

def changeField : K i ≃ₐ[ℚ] L i := by
  let φ : K i →ₐ[ℚ] L i := AdjoinRoot.liftAlgHom (g i) (Algebra.ofId ℚ _) (original i)
    (by
      change aeval (original i) (g i) = 0
      rw [g, aeval_map_algebraMap, original_rel])
  refine AlgEquiv.ofBijective φ ⟨φ.injective, ?_⟩
  have hh : Module.finrank ℚ (K i) = Module.finrank ℚ (L i) := by
    rw [dim, AdjoinRoot.finrank_eq_natDegree (hm i).ne_zero, hd]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hh
    (f := φ.toLinearMap)).mp φ.injective

private theorem reduce (A B Q R : ℚ[X]) (n : ℕ) (c : ℚ)
    (e : A = R + B*Q) (hq : Q.natDegree ≤ 1) (hr : R.natDegree ≤ n)
    (hb : B.natDegree ≤ n+1) (hc : B.coeff (n+1) = c) :
    resultant A B (n+2) (n+1) = c^2 * resultant B R (n+1) n := by
  rw [e, resultant_add_mul_left _ _ _ _ _ (by omega) hb, resultant_add_left_deg _ _ n _ 2 hr,
    hc, resultant_comm R B]
  have ev : Even (n * (n+1)) := Nat.even_mul_succ_self n
  rw [ev.neg_one_pow, mul_comm (n+1) 2, pow_mul, neg_one_sq, one_pow]
  ring

def discBound : Case → ℤ
  | p31 => 48050000
  | p71 => 252050000

private theorem resultant31 :
    resultant (X^5 - 10*X^3 + 20*X - 2 : ℚ[X]) (5*X^4 - 30*X^2 + 20) 5 4 = 48050000 := by
  rw [reduce _ _ (C (1/5)*X) (-4*X^3+16*X-2) 3 5]
  rw [reduce _ _ (C (-5/4)*X) (-10*X^2 + C (-5/2)*X + 20) 2 (-4)]
  rw [reduce _ _ (C (2/5)*X + C (-1/10)) (C (31/4)*X) 1 (-10)]
  rw [reduce _ _ (C (-40/31)*X + C (-10/31)) (C 20) 0 (31/4)]
  · rw [resultant_C_zero_right]; norm_num
  all_goals first | compute_degree! | norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow]
  all_goals
    apply Polynomial.funext
    intro z
    simp [eval_ofNat]
    ring

private theorem resultant71 :
    resultant (X^5-80*X^3-400*X^2-710*X-426 : ℚ[X])
      (5*X^4-240*X^2-800*X-710) 5 4 = 252050000 := by
  rw [reduce _ _ (C (1/5)*X) (-32*X^3-240*X^2-568*X-426) 3 5]
  rw [reduce _ _ (C (-5/32)*X+C (75/64))
    (C (-95/2)*X^2+C (-3215/16)*X+C (-6745/32)) 2 (-32)]
  rw [reduce _ _ (C (64/95)*X+C (3976/1805)) (C (11999/722)*X+C (2911/76)) 1 (-95/2)]
  rw [reduce _ _ (C (-34295/11999)*X+C (-89280715/16222648)) (C (1805/114244)) 0 (11999/722)]
  · rw [resultant_C_zero_right]; norm_num
  all_goals first | compute_degree! | norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow]
  all_goals
    apply Polynomial.funext
    intro z
    simp [eval_ofNat]
    ring

theorem smallDiscr : (h i).discr = (discBound i : ℚ) := by
  have e := resultant_deriv (f := h i) (by rw [← natDegree_pos_iff_degree_pos, hd]; decide)
  rw [hd, (hm i).leadingCoeff] at e
  norm_num at e
  rw [← e]
  cases i
  · have hh : h p31 = X^5-10*X^3+20*X-2 := by
      simp only [h, smallPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, map_X, map_C]
      norm_num [C_ofNat]
    rw [hh]
    convert resultant31 using 2
    all_goals norm_num [discBound, derivative_ofNat, C_ofNat]
    ring
  · have hh : h p71 = X^5-80*X^3-400*X^2-710*X-426 := by
      simp only [h, smallPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        map_X, map_C]
      norm_num [C_ofNat]
    rw [hh]
    convert resultant71 using 2
    all_goals norm_num [discBound, derivative_ofNat, C_ofNat]
    ring

theorem discr_dvd : NumberField.discr (K i) ∣ discBound i := by
  rw [NumberField.discr_eq_discr_of_algEquiv _ (changeField i)]
  have hd' := AdjoinRoot.discr_powerBasis_eq_discr (K := ℚ) (hm i)
    (natDegree_derivative _)
  have hi : IsIntegral ℤ (AdjoinRoot.powerBasis (hm i).ne_zero).gen := by
    rw [AdjoinRoot.powerBasis_gen]
    exact ⟨_, smallMonic i, alpha_rel i⟩
  obtain ⟨q,hq⟩ := NumberField.exists_eq_discr_mul_sq _ hi (hd'.trans (smallDiscr i))
  exact ⟨q^2,hq⟩

end Beal.Quintic

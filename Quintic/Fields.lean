module
public import EllipticCurves.Mathlib.Basic

/-! The two quintic trace fields. Both of the original trace polynomials
are Eisenstein at 5, even though their power bases are not integral bases. -/

@[expose] public section
noncomputable section
open Polynomial NumberField

namespace Beal.Quintic

inductive Case where
  | p31
  | p71
deriving DecidableEq

open Case

def prime : Case → ℕ
  | p31 => 31
  | p71 => 71

def poly : Case → ℤ[X]
  | p31 => X^5 - C 20 * X^3 + C 80 * X + C 60
  | p71 => X^5 - C 80 * X^3 + C 1280 * X - C 1480

variable (i : Case)

theorem leading : (poly i).coeff 5 = 1 := by
  cases i <;> norm_num [poly, coeff_add, coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]

theorem degree : (poly i).natDegree = 5 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [leading]; decide)
  cases i <;> rw [poly] <;> compute_degree!

theorem monic : (poly i).Monic := by
  rw [Monic.def, leadingCoeff, degree, leading]

theorem irreducible : Irreducible (poly i) := by
  have hP : (Ideal.span {(5 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (5 : ℤ) ≠ 0)).mpr (by norm_num)
  apply irreducible_of_eisenstein_criterion hP _ _ _ _ (monic i).isPrimitive
  · rw [(monic i).leadingCoeff, Ideal.mem_span_singleton]; norm_num
  · intro n hn
    rw [coe_lt_degree, degree] at hn
    rw [Ideal.mem_span_singleton]
    cases i <;> interval_cases n <;>
      norm_num [poly, coeff_add, coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]
  · rw [← natDegree_pos_iff_degree_pos, degree]; decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    cases i <;> norm_num [poly]

def g := (poly i).map (algebraMap ℤ ℚ)

instance : Fact (Irreducible (g i)) :=
  ⟨(monic i).isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp (irreducible i)⟩

abbrev K := AdjoinRoot (g i)

instance : NumberField (K i) where

def xi : K i := AdjoinRoot.root _

theorem dim : Module.finrank ℚ (K i) = 5 := by
  rw [AdjoinRoot.finrank_eq_natDegree (Fact.out : Irreducible (g i)).ne_zero,
    g, (monic i).natDegree_map, degree]

theorem relation : aeval (xi i) (poly i) = 0 := by
  rw [← aeval_map_algebraMap ℚ]
  exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self

theorem integral : IsIntegral ℤ (xi i) := ⟨poly i, monic i, relation i⟩

theorem eq31 : xi p31 ^ 5 - 20*xi p31 ^ 3 + 80*xi p31 + 60 = 0 := by
  simpa only [poly, map_add, map_sub, map_pow, map_mul, aeval_C, aeval_X, map_ofNat, pow_one] using relation p31

theorem eq71 : xi p71 ^ 5 - 80*xi p71 ^ 3 + 1280*xi p71 - 1480 = 0 := by
  simpa only [poly, map_add, map_sub, map_pow, map_mul, aeval_C, aeval_X, map_ofNat, pow_one] using relation p71

end Beal.Quintic

namespace Beal.Quintic

def theta (i : Case) : 𝓞 (K i) := ⟨xi i, integral i⟩

private theorem small {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

/-- A simple root of the trace polynomial modulo p determines a residue
map on the entire ring of integers, without any power basis assumption. -/
theorem residue (i : Case) (p : ℕ) [Fact p.Prime] (r : ℕ)
    (hz : aeval (r : ZMod p) (poly i) = 0)
    (hd : aeval (r : ZMod p) (derivative (poly i)) ≠ 0) :
    ∃ ρ : 𝓞 (K i) →+* ZMod p, ρ (theta i) = r := by
  have red (f : ℤ[X]) : PadicInt.toZMod (aeval (r : ℤ_[p]) f) = aeval (r : ZMod p) f := by
    simpa using (Polynomial.aeval_algHom_apply (PadicInt.toZMod (p := p)).toIntAlgHom (r : ℤ_[p]) f).symm
  have h1 : ‖aeval (r : ℤ_[p]) (poly i)‖ < 1 := (small _).mpr ((red _).trans hz)
  have h2 : ‖aeval (r : ℤ_[p]) (derivative (poly i))‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    exact le_of_not_gt fun h => hd ((red _).symm.trans ((small _).mp h))
  obtain ⟨b,hb,hr,_⟩ := hensels_lemma (F := poly i) (a := (r : ℤ_[p]))
    (by rw [h2, one_pow]; exact h1)
  rw [h2, small, map_sub, map_natCast, sub_eq_zero] at hr
  let incl := algebraMap ℤ_[p] ℚ_[p]
  have rel : eval₂ (algebraMap ℚ ℚ_[p]) (incl b) (g i) = 0 := by
    rw [g, eval₂_map, RingHom.ext_int ((algebraMap ℚ ℚ_[p]).comp (algebraMap ℤ ℚ)) (algebraMap ℤ ℚ_[p]), ← aeval_def]
    exact (aeval_algebraMap_apply ℚ_[p] b _).trans (by rw [hb, map_zero])
  let σ : K i →+* ℚ_[p] := AdjoinRoot.lift _ _ rel
  have pre (x : 𝓞 (K i)) : ∃ y : ℤ_[p], incl y = σ x := by
    apply IsIntegrallyClosed.algebraMap_eq_of_integral
    exact IsIntegral.map_of_comp_eq (algebraMap ℤ ℤ_[p]) σ (RingHom.ext_int _ _) x.property
  choose f hf using pre
  have inj := IsFractionRing.injective ℤ_[p] ℚ_[p]
  let ψ : 𝓞 (K i) →+* ℤ_[p] :=
    { toFun := f
      map_zero' := inj (by rw [hf, map_zero]; simp)
      map_one' := inj (by rw [hf, map_one]; simp)
      map_add' := fun a b => inj (by rw [hf, map_add, hf, hf]; simp)
      map_mul' := fun a b => inj (by rw [hf, map_mul, hf, hf]; simp) }
  refine ⟨PadicInt.toZMod.comp ψ, ?_⟩
  have hfθ : f (theta i) = b := inj ((hf _).trans (AdjoinRoot.lift_root rel))
  change PadicInt.toZMod (f (theta i)) = _
  rw [hfθ, hr]

end Beal.Quintic

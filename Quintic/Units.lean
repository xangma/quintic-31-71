module
public import Quintic.Fields
public import EllipticCurves.Mathlib.SelmerGroup

/-! Certificates for the units used in the two rank-three descents.
The small-prime reductions separate all 32 products. Dirichlet's upper
bound then supplies completeness without a regulator calculation. -/
@[expose] public section
noncomputable section

open Polynomial NumberField
namespace Beal.Quintic
open Case

def denom : Case → ℕ
  | p31 => 2
  | p71 => 84

def column {R : Type*} [CommRing R] (i : Case) (j : Fin 4) (x : R) : R :=
  match i with
  | p31 => ![-2*x-2, -x^4+3*x^3+20*x^2-46*x-58,
              -x^4-4*x^3+12*x^2+38*x+22, 2*x^4+4*x^3-26*x^2-40*x+2] j
  | p71 => ![2*x^3+8*x^2-12*x-4, -x^4+6*x^3+46*x^2-268*x+484,
              -45*x^4-164*x^3+3022*x^2+10956*x-18596,
              -6*x^4-22*x^3+338*x^2+672*x-4876] j

def entry (i : Case) (j : Fin 4) := column i j (xi i) / (denom i : K i)

private theorem getUnit {i : Case} (x : K i) (a b c d e : ℤ) (he : e*e=1)
    (hx : x^5 + (a:K i)*x^4 + (b:K i)*x^3 + (c:K i)*x^2 + (d:K i)*x + (e:K i) = 0) :
    ∃ u : (𝓞 (K i))ˣ, ((u.val : 𝓞 (K i)) : K i) = x := by
  have hi : IsIntegral ℤ x := by
    refine ⟨X^5 + (C a*X^4 + C b*X^3 + C c*X^2 + C d*X + C e),
      monic_X_pow_add (by compute_degree!), ?_⟩
    rw [← aeval_def]
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X , show ∀ v : ℤ, algebraMap ℤ (K i) v = v from fun v => by simp]
    linear_combination hx
  let y : 𝓞 (K i) := ⟨x, hi⟩
  let v : 𝓞 (K i) := -e * (y^4 + a*y^3 + b*y^2 + c*y + d)
  have h : y * v = 1 := by
    apply RingOfIntegers.ext
    have h1 : (e : K i) * e = 1 := by exact_mod_cast he
    change algebraMap (𝓞 (K i)) (K i) (y * v) = algebraMap (𝓞 (K i)) (K i) 1
    have hy : algebraMap (𝓞 (K i)) (K i) y = x := rfl
    simp only [v, map_one, map_mul, map_add, map_neg, map_intCast, map_pow, hy]
    linear_combination -(e : K i)*hx + h1
  exact ⟨Units.mkOfMulEqOne y v h,rfl⟩

set_option maxHeartbeats 1200000 in
theorem entries (i : Case) (j : Fin 4) :
    ∃ u : (𝓞 (K i))ˣ, (u.val : K i) = entry i j := by
  cases i <;> fin_cases j
  · apply getUnit _ (5) (-10) (-50) (25) (1) (by decide)
    have := eq31
    norm_num [entry, column, denom]
    grind only
  · apply getUnit _ (-15) (-120) (140) (-35) (-1) (by decide)
    have := eq31
    norm_num [entry, column, denom]
    grind only
  · apply getUnit _ (-55) (740) (120) (-65) (-1) (by decide)
    have := eq31
    norm_num [entry, column, denom]
    grind only
  · apply getUnit _ (35) (-110) (-1490) (365) (-1) (by decide)
    have := eq31
    norm_num [entry, column, denom]
    grind only
  · apply getUnit _ (-15) (-30) (70) (45) (1) (by decide)
    have := eq71
    norm_num [entry, column, denom]
    grind only
  · apply getUnit _ (-25) (170) (-450) (415) (-1) (by decide)
    have := eq71
    norm_num [entry, column, denom]
    grind only
  · apply getUnit _ (-535) (860) (1380) (-575) (-1) (by decide)
    have := eq71
    norm_num [entry, column, denom]
    grind only
  · apply getUnit _ (195) (6600) (7980) (-465) (-1) (by decide)
    have := eq71
    norm_num [entry, column, denom]
    grind only
end Beal.Quintic

namespace Beal.Quintic

def baseUnit (i : Case) (j : Fin 4) := (entries i j).choose

theorem column_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (i : Case) (j : Fin 4) (x : R) : f (column i j x) = column i j (f x) := by
  cases i <;> fin_cases j <;> simp [column, map_ofNat]

theorem base_spec (i : Case) (j : Fin 4) :
    (denom i : 𝓞 (K i)) * (baseUnit i j).val = column i j (theta i) := by
  have hden : (denom i : K i) ≠ 0 := by cases i <;> norm_num [denom]
  apply IsFractionRing.injective (𝓞 (K i)) (K i)
  rw [map_mul, map_natCast, column_map]
  change (denom i : K i) * ((baseUnit i j).val : K i) = column i j (xi i)
  rw [baseUnit, (entries i j).choose_spec, entry, mul_div_cancel₀ _ hden]

def select {M : Type*} [Monoid M] (m : Fin 32) (s : M) (u : Fin 4 → M) :=
  (if m.val.testBit 0 then s else 1) *
  (if m.val.testBit 1 then u 0 else 1) *
  (if m.val.testBit 2 then u 1 else 1) *
  (if m.val.testBit 3 then u 2 else 1) *
  (if m.val.testBit 4 then u 3 else 1)

def unitOf (i : Case) (m : Fin 32) : (𝓞 (K i))ˣ :=
  select m (-1) (baseUnit i)

def cls (i : Case) (m : Fin 32) : Units.modPow (𝓞 (K i)) 2 :=
  QuotientGroup.mk (unitOf i m)

def testBitAt (i : Case) (p : ℕ) [NeZero p] (r d : ℕ) (m : Fin 32) : Bool :=
  let b := select m (-1 : ZMod p) (fun j => d * column i j (r : ZMod p))
  decide (b ^ ((p-1)/2) = 1)

theorem consistent (i : Case) (p : ℕ) [Fact p.Prime] (r d : ℕ)
    (hz : aeval (r : ZMod p) (poly i) = 0)
    (hd : aeval (r : ZMod p) (derivative (poly i)) ≠ 0)
    (hi : (d : ZMod p) * denom i = 1) (hp : 2*((p-1)/2) = p-1)
    {m n : Fin 32} (h : cls i m = cls i n) :
    testBitAt i p r d m = testBitAt i p r d n := by
  obtain ⟨ρ,hr⟩ := residue i p r hz hd
  have hu (j : Fin 4) : ρ (baseUnit i j).val = d * column i j (r : ZMod p) := by
    have he := congrArg ρ (base_spec i j)
    rw [map_mul, map_natCast, column_map, hr] at he
    rw [← he, ← mul_assoc, hi, one_mul]
  have hu' (k : Fin 32) : ρ (unitOf i k).val =
      select k (-1 : ZMod p) (fun j => d * column i j (r : ZMod p)) := by
    unfold unitOf select
    split_ifs <;> simp only [Units.val_mul, Units.val_one, Units.val_neg,
      map_mul, map_one, map_neg, hu]
  obtain ⟨w,hw⟩ := (Units.modPow.mk_eq_mk_iff 2).mp h
  have hw' : ρ w.val ≠ 0 := (w.isUnit.map ρ).ne_zero
  unfold testBitAt
  dsimp only
  rw [← hu' m, ← hu' n, hw, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow,
    mul_pow, ← pow_mul, hp, ZMod.pow_card_sub_one_eq_one hw', mul_one]

theorem card_bound (i : Case) : Nat.card (Units.modPow (𝓞 (K i)) 2) ≤ 32 := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank (K i)
  rw [dim] at h
  rw [Units.card_modPow_two _ (by simp), NumberField.Units.finrank_eq,
    NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show _ ≤ 5 by omega))

end Beal.Quintic

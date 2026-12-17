module
public import Quintic.Units
@[expose] public section
noncomputable section
open Polynomial NumberField

namespace Beal.Quintic
open Case

def signature (i : Case) (m : Fin 32) : Bool × Bool × Bool × Bool × Bool :=
  match i with
  | p31 => (testBitAt i 3 0 2 m, testBitAt i 7 5 4 m, testBitAt i 11 1 6 m,
            testBitAt i 13 10 7 m, testBitAt i 17 11 9 m)
  | p71 => (testBitAt i 11 9 8 m, testBitAt i 13 11 11 m, testBitAt i 17 5 16 m,
            testBitAt i 19 4 12 m, testBitAt i 29 10 19 m)

private theorem sep (i : Case) : ∀ a b : Fin 32, signature i a = signature i b → a = b := by
  cases i <;> decide +kernel

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

set_option maxHeartbeats 800000 in
theorem cls_injective (i : Case) : Function.Injective (cls i) := by
  intro a b h
  apply sep i
  cases i <;> simp only [signature, Prod.mk.injEq] <;> refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    refine consistent _ _ _ _ ?_ ?_ (by decide) (by decide) h
    all_goals
      simp only [poly, derivative_ofNat, derivative_mul,
        derivative_X_pow, derivative_X, map_mul, map_add, map_sub, map_pow,
        aeval_X, map_natCast, map_ofNat, map_zero, map_one]
      decide +kernel

theorem cls_bijective (i : Case) : Function.Bijective (cls i) := by
  have : Finite (Units.modPow (𝓞 (K i)) 2) := Nat.finite_of_card_ne_zero (by
    rw [Units.card_modPow_two _ (by simp)]; positivity)
  rw [Nat.bijective_iff_injective_and_card]
  exact ⟨cls_injective i, le_antisymm (Nat.card_le_card_of_injective _ (cls_injective i))
    (by simpa using card_bound i)⟩

/-- Every global unit has exactly one of the 32 square classes listed in the manuscript. -/
theorem unit_classes (i : Case) (u : (𝓞 (K i))ˣ) :
    ∃! m : Fin 32, ∃ w : (𝓞 (K i))ˣ, u = unitOf i m * w^2 := by
  simp only [← Units.modPow.mk_eq_mk_iff]
  exact (cls_bijective i).existsUnique _

theorem totally_real (i : Case) : IsTotallyReal (K i) := by
  have cnt := Nat.card_congr (Equiv.ofBijective (cls i) (cls_bijective i))
  rw [Nat.card_fin, Units.card_modPow_two _ (by simp), NumberField.Units.finrank_eq,
    NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces] at cnt
  have eq := InfinitePlace.card_add_two_mul_card_eq_rank (K i)
  rw [dim] at eq
  apply nrComplexPlaces_eq_zero_iff.mp
  by_contra h
  have hsmall := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show InfinitePlace.nrRealPlaces (K i) + InfinitePlace.nrComplexPlaces (K i) - 1 + 1 ≤ 4 by omega)
  omega

end Beal.Quintic

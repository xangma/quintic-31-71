module
public import Quintic.DyadicData

/-! A sieve in the ring of integers modulo four. Put π⁵ = 2c and
r = π³b. Then 2t = u r² gives t = πs with s = cub². Substitute in
the Dickson equation, divide by two, and use that V² is 1 modulo four. -/
@[expose] public section
namespace Beal.Quintic
open NumberField Case

def candidate (i : Case) (m : Fin 32) (j : Fin 4) : Prop :=
  match i with
  | p31 => (m = 0 ∧ j = 0) ∨ (m = 3 ∧ j = 2) ∨ (m = 24 ∧ j = 1) ∨ (m = 27 ∧ j = 3)
  | p71 => (m = 0 ∧ j = 0) ∨ (m = 3 ∧ j = 1) ∨ (m = 20 ∧ j = 0) ∨ (m = 23 ∧ j = 1)

instance (i : Case) (m : Fin 32) (j : Fin 4) : Decidable (candidate i m j) := by
  cases i <;> unfold candidate <;> infer_instance

def testVec (i : Case) (m n : Fin 32) (j : Fin 4) : Vec :=
  let a := piVec i
  let c := cVec i
  let s := mulV i (mulV i c (unitVec i m)) (mulV i (bits n) (bits n))
  let t := mulV i a s
  let s2 := mulV i s s
  let s5 := mulV i (mulV i s2 s2) s
  let t3 := mulV i (mulV i t t) t
  Vec.axpy (-5*j) t3 (Vec.axpy (10*(j:ℤ)^2) t ((mulV i c s5).sub Vec.one))

def testMask (i : Case) (m : Fin 32) : Prop :=
  ∀ (n : Fin 32) (j : Fin 4), (testVec i m n j).vanishes 4 → candidate i m j

instance (i : Case) (m : Fin 32) : Decidable (testMask i m) := by
  unfold testMask; infer_instance

set_option maxHeartbeats 5000000 in
theorem testMasks (i : Case) (m : Fin 32) : testMask i m := by
  cases i <;> fin_cases m <;> decide +kernel

end Beal.Quintic

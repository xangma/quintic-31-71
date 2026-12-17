module
public import Quintic.Minor

/-! Both fourth-order minors must vanish. These tests recompute the
two simultaneous congruences without computing the inverse minor. -/
@[expose] public section
namespace Beal.Quintic.Log
open Case

def rows : Case → Fin 3 → Row ℕ
  | p31 => ![![380,797,887,538,585], ![226,860,446,856,267], ![485,250,435,586,913]]
  | p71 => ![![2842,1521,3786,4880,3615], ![1083,1499,4681,371,977], ![585,248,3094,40,4728]]

def lin : Case → Row ℕ
  | p31 => ![22,14,21,7,8]
  | p71 => ![5,4,62,59,64]

def quad : Case → Row ℕ
  | p31 => ![0,0,4,0,16]
  | p71 => ![0,0,48,0,30]

def third : Row ℕ := ![849,405,149,1,474]

variable {R : Type*} [CommRing R]

def signed (a b : Bool) (x : Row R) : Row R :=
  ![x 0, if a then -(x 1) else x 1, if a then -(x 2) else x 2,
    if b then -(x 3) else x 3, if b then -(x 4) else x 4]

def lift (R : Type*) [CommRing R] (x : Row ℕ) : Row R := fun k => (x k : R)

def data (i : Case) (R : Type*) [CommRing R] := fun j => lift R (rows i j)

def approx (i : Case) (t : R) :=
  lift R (rows i 0) + t • (lift R (lin i) + t • lift R (quad i))

def nextDigit (t : ZMod (31^2)) :=
  lift (ZMod (31^2)) third + (31*t) • (lift (ZMod (31^2)) (lin p31) + (6 : ZMod (31^2)) • lift (ZMod (31^2)) (quad p31))

def hits (i : Case) (a b : Bool) (t : ZMod (prime i)) : Prop :=
  (a = false ∧ b = false ∧ t = 0) ∨
  (i = p31 ∧ a = true ∧ b = true ∧ t = 3)

instance (i : Case) (a b : Bool) (t : ZMod (prime i)) : Decidable (hits i a b t) := by
  unfold hits; infer_instance

set_option maxHeartbeats 1200000 in
theorem first_digit (i : Case) : ∀ (a b : Bool) (t : Fin (prime i)),
    Pass (data i (ZMod (prime i))) (signed a b (approx i (t.val : ZMod (prime i)))) → hits i a b t.val := by
  cases i <;> decide +kernel

theorem derivative (i : Case) :
    ¬ Pass (data i (ZMod (prime i))) (lift _ (lin i)) := by
  cases i <;> decide +kernel

theorem no_lift : ∀ k : Fin 31,
    ¬ Pass (data p31 _) (signed true true (nextDigit k.val)) := by decide +kernel

noncomputable section

instance (i : Case) : Fact (prime i).Prime := ⟨prime_prime i⟩
abbrev Zp (i : Case) := ℤ_[prime i]

theorem map_signed {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : Bool)
    (x : Row R) : φ ∘ signed a b x = signed a b (φ ∘ x) := by
  ext j; fin_cases j <;> cases a <;> cases b <;> simp [signed]

theorem rem31 (x : Zp p31) : ∃ (k : Fin 31) (t : Zp p31), x = k.val + 31*t := by
  let z := PadicInt.toZMod x
  have hz : PadicInt.toZMod (x - (z.val : Zp p31)) = 0 := by
    rw [map_sub,map_natCast]; exact sub_eq_zero.mpr (ZMod.natCast_zmod_val z).symm
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at hz
  obtain ⟨t,ht⟩ := hz
  have hp : ((prime p31 : ℕ) : Zp p31) = 31 := by norm_num [prime]
  rw [hp] at ht
  exact ⟨⟨z.val,ZMod.val_lt z⟩,t,by dsimp; linear_combination ht⟩

end
end Beal.Quintic.Log

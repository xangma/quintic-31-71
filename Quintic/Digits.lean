module
public import Quintic.Embeddings

/-! Residues of the three images of the original generator, in the
basis 1,s with s² = -p. -/
@[expose] public section
namespace Beal.Quintic.Local
open Case PadicInt QuadraticAlgebra

variable (i : Case)
abbrev R (n : ℕ) := QuadraticAlgebra (ZMod (prime i ^ n)) (-(prime i : ZMod (prime i ^ n))) 0
def VInv : Case → ℕ
  | p31 => 750792637805731381
  | p71 => 15240721472873844855689

def digits : Case → Fin 3 → ℕ × ℕ
  | p31 => ![(492701615926002717,0),
    (709215878744198629,72009252144758291),(225927488975624654,720484996778510575)]
  | p71 => ![(14115985197010161811642,0),
    (14158912591535520467212,6063116062821922082242),
    (11602460291241020895449,6057774475906000640562)]

def num (n : ℕ) (d : ℕ × ℕ) : R i n := ⟨d.1,d.2⟩

noncomputable section
def reduce (n : ℕ) : O i →+* R i n where
  toFun x := ⟨toZModPow n x.re,toZModPow n x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp

theorem reduce_zero (n : ℕ) (x : O i) :
    reduce i n x = 0 ↔ (prime i : O i)^n ∣ x := by
  constructor
  · intro h
    have a : toZModPow n x.re = 0 := congrArg QuadraticAlgebra.re h
    have b : toZModPow n x.im = 0 := congrArg QuadraticAlgebra.im h
    rw [← RingHom.mem_ker,ker_toZModPow,Ideal.mem_span_singleton] at a b
    obtain ⟨r,hr⟩ := a
    obtain ⟨s,hs⟩ := b
    refine ⟨⟨r,s⟩,?_⟩
    rw [← map_natCast (C i) (prime i),← map_pow]
    change x = (⟨(prime i : Log.Zp i)^n,0⟩ : O i)*⟨r,s⟩
    apply QuadraticAlgebra.ext
    · rw [re_mul]; simp only [hr]; simp
    · rw [im_mul]; simp only [hs]; simp
  · rintro ⟨z,rfl⟩
    rw [map_mul,map_pow,map_natCast,← Nat.cast_pow]
    have h : (↑(prime i ^ n) : R i n) = 0 := by apply QuadraticAlgebra.ext <;> simp only [re_natCast,im_natCast,ZMod.natCast_self,re_zero,im_zero]
    rw [h,zero_mul]

theorem red_t : reduce i precision (C i (t i)) = rootT i := by
  have h : toZModPow precision (t i) = rootT i := (get_t i).choose_spec.2
  ext <;> simp [reduce,C,h]

theorem red_zeta : reduce i precision (C i (ζ i)) = rootZ i := by
  have h : toZModPow precision (ζ i) = rootZ i := (get_zeta i).choose_spec.2
  ext <;> simp [reduce,C,h]

theorem red_v : reduce i precision (v i : O i) = VInv i := by
  have he : reduce i precision (V i) * VInv i = 1 := by
    rw [V,map_add,map_one,map_mul,map_natCast,map_pow,red_t]
    cases i <;> ext <;> decide +kernel
  have h := congrArg (reduce i precision) (invV i)
  rw [map_mul,map_one] at h
  exact ((v.unitsV i).map (reduce i precision)).mul_left_cancel (h.trans he.symm)

theorem red_s : reduce i precision (s i) = omega := by ext <;> simp [s,reduce]

theorem root_digits (j : Fin 3) :
    reduce i precision (root i j) = num i precision (digits i j) := by
  simp only [root,β,γ,U,U',map_mul,map_pow,map_add,map_sub,map_one,map_natCast,
    red_zeta,red_s,red_v,red_t]
  cases i <;> fin_cases j <;> ext <;> decide +kernel

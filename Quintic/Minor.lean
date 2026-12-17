module
public import Quintic.Orientation

/-! The rank-three constraint via four-row minors. Working in the
integral domain before reducing allows an arbitrary nonzero denominator. -/
@[expose] public section
namespace Beal.Quintic.Log
open Matrix Case

abbrev Row (R : Type*) := Fin 5 → R
variable {R S : Type*} [CommRing R] [CommRing S]

def cut (b : Bool) (r : Row R) : Fin 4 → R :=
  ![r 0, r 1, r 3, if b then r 4 else r 2]

def block (b : Bool) (f : Fin 3 → Row R) (x : Row R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of (Fin.cons (cut b x) (fun j => cut b (f j)))

def Dep (f : Fin 3 → Row R) (x : Row R) := ∀ b, (block b f x).det = 0

theorem map_dep (φ : R →+* S) {f : Fin 3 → Row R} {x : Row R} (h : Dep f x) :
    Dep (fun j => φ ∘ f j) (φ ∘ x) := by
  intro b
  have he := congrArg φ (h b)
  rw [RingHom.map_det,map_zero] at he
  convert he using 2
  ext j k
  fin_cases j <;> fin_cases k <;> cases b <;> rfl

theorem dep_cancel [IsDomain R] {f : Fin 3 → Row R} {x : Row R} {t : R}
    (ht : t ≠ 0) (h : Dep f (t • x)) : Dep f x := by
  intro b
  have h' := h b
  have he : block b f (t • x) = (block b f x).updateRow 0 (t • block b f x 0) := by
    ext j k
    fin_cases j <;> fin_cases k <;> cases b <;> rfl
  rw [he,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self] at h'
  exact (mul_eq_zero.mp h').resolve_left ht

theorem rank_dep [IsDomain R] [CharZero R] {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    (hr : Module.finrank ℤ G ≤ 3) (F : G →+ Row R) (P : Fin 3 → G) (Q : G) :
    Dep (F ∘ P) (F Q) := by
  intro b
  by_contra hn
  let L : G →+ Fin 4 → R := {
    toFun := fun g => cut b (F g)
    map_zero' := by ext k; fin_cases k <;> cases b <;> simp [cut]
    map_add' := by intros; ext k; fin_cases k <;> cases b <;> simp [cut] }
  let v : Fin 4 → G := Fin.cons Q P
  have he : (block b (F ∘ P) (F Q)).row = L.toIntLinearMap ∘ v := by
    ext j k
    fin_cases j <;> rfl
  have hi := Matrix.linearIndependent_rows_of_det_ne_zero hn
  rw [he] at hi
  have hz : LinearIndependent ℤ (L.toIntLinearMap ∘ v) :=
    hi.restrict_scalars (by
      intro a c h
      simp only [zsmul_eq_mul,mul_one] at h
      exact Int.cast_injective h)
  have hc := (hz.of_comp L.toIntLinearMap).fintype_card_le_finrank
  rw [Fintype.card_fin] at hc
  omega

def det3' (x y z : Fin 3 → R) :=
  x 0*y 1*z 2-x 0*y 2*z 1-x 1*y 0*z 2+x 1*y 2*z 0+x 2*y 0*z 1-x 2*y 1*z 0

def dropCol (v : Fin 4 → R) (j : Fin 4) : Fin 3 → R :=
  fun k => v (j.succAbove k)

def cof (b : Bool) (f : Fin 3 → Row R) (j : Fin 4) :=
  det3' (dropCol (cut b (f 0)) j) (dropCol (cut b (f 1)) j) (dropCol (cut b (f 2)) j)

def minorVal (b : Bool) (f : Fin 3 → Row R) (x : Row R) :=
  let v := cut b x
  v 0*cof b f 0 - v 1*cof b f 1 + v 2*cof b f 2 - v 3*cof b f 3

def Pass (f : Fin 3 → Row R) (x : Row R) :=
  minorVal false f x = 0 ∧ minorVal true f x = 0

instance [DecidableEq R] (f : Fin 3 → Row R) (x : Row R) : Decidable (Pass f x) := by
  unfold Pass; infer_instance

theorem minor_eq (b : Bool) (f : Fin 3 → Row R) (x : Row R) :
    (block b f x).det = minorVal b f x := by
  rw [Matrix.det_succ_row_zero]
  have hm (j : Fin 4) : ((block b f x).submatrix Fin.succ j.succAbove).det = cof b f j := by
    rw [Matrix.det_fin_three]; rfl
  have hh (j : Fin 4) : block b f x 0 j = cut b x j := rfl
  simp only [hm,hh]
  simp [Fin.sum_univ_succ,minorVal]
  ring

theorem pass {f : Fin 3 → Row R} {x : Row R} (h : Dep f x) : Pass f x := by
  unfold Pass; rw [← minor_eq, ← minor_eq]; exact ⟨h _,h _⟩

end Beal.Quintic.Log

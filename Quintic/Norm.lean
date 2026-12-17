module
public import Quintic.Discriminant

/-! Integer arithmetic in the small power basis. The determinant is computed
on a rational basis, so there is no assumption about the index of the order. -/
@[expose] public section
namespace Beal.Quintic
open Case NumberField Module
structure Vec where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq

variable {R : Type*} [CommRing R]

def Vec.atRoot (v : Vec) (x : R) : R :=
  v.a + v.b*x + v.c*x^2 + v.d*x^3 + v.e*x^4

theorem Vec.map_atRoot {S : Type*} [CommRing S] (v : Vec) (x : R) (φ : R →+* S) :
    φ (v.atRoot x) = v.atRoot (φ x) := by simp [atRoot]

def Vec.X : Vec := ⟨0,1,0,0,0⟩
def Vec.one : Vec := ⟨1,0,0,0,0⟩

def rel : Case → Vec
  | p31 => ⟨2,-20,0,10,0⟩
  | p71 => ⟨426,710,400,80,0⟩

def shift (i : Case) (v : Vec) : Vec :=
  let r := rel i
  ⟨r.a*v.e, v.a+r.b*v.e, v.b+r.c*v.e, v.c+r.d*v.e, v.d⟩

theorem eval_shift {i : Case} {x : R} (hx : x^5 = (rel i).atRoot x) (v : Vec) :
    (shift i v).atRoot x = v.atRoot x * x := by
  cases i <;> simp [Vec.atRoot, shift, rel] at hx ⊢ <;> linear_combination -v.e * hx

def col (i : Case) (v : Vec) : ℕ → Vec
  | 0 => v
  | n+1 => shift i (col i v n)

def Vec.get (v : Vec) (j : Fin 5) : ℤ := ![v.a,v.b,v.c,v.d,v.e] j

def mat (i : Case) (v : Vec) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun j k => (col i v k).get j

noncomputable section
variable (i : Case)

def rootInt : 𝓞 (L i) := ⟨α i, _, smallMonic i, alpha_rel i⟩
theorem root_rel : α i ^ 5 = (rel i).atRoot (α i) := by
  have e := alpha_rel i
  cases i <;> simp [smallPoly, rel, Vec.atRoot, map_ofNat] at e ⊢ <;> linear_combination e

theorem rootInt_rel : rootInt i ^ 5 = (rel i).atRoot (rootInt i) := by
  apply IsFractionRing.injective (𝓞 (L i)) (L i)
  rw [Vec.map_atRoot, map_pow]
  exact root_rel i

def basis : Basis (Fin 5) ℚ (L i) :=
  (AdjoinRoot.powerBasis (hm i).ne_zero).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis_dim, hd]))

theorem basis_eq (j : Fin 5) : basis i j = α i ^ (j : ℕ) := by
  rw [basis, Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
  rfl

theorem col_eq (v : Vec) (k : ℕ) :
    (col i v k).atRoot (α i) = v.atRoot (α i) * α i ^ k := by
  induction k with
  | zero => simp [col]
  | succ k ih => rw [col, eval_shift (root_rel i), ih, pow_succ, mul_assoc]

theorem repr_eq (v : Vec) (j : Fin 5) :
    (basis i).repr (v.atRoot (α i)) j = (v.get j : ℚ) := by
  have h : v.atRoot (α i) = (basis i).equivFun.symm (fun l => (v.get l : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    simp [Fin.sum_univ_succ, basis_eq, Vec.get, Vec.atRoot, Algebra.smul_def, add_assoc]
  rw [h]
  exact congrFun ((basis i).equivFun.apply_symm_apply _) j

theorem norm_det (v : Vec) :
    Algebra.norm ℤ (v.atRoot (rootInt i)) = (mat i v).det := by
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  change Algebra.norm ℚ (algebraMap (𝓞 (L i)) (L i) (v.atRoot (rootInt i))) = Int.castRingHom ℚ (mat i v).det
  rw [Vec.map_atRoot, Algebra.norm_eq_matrix_det (basis i), RingHom.map_det]
  congr 1
  ext j k
  rw [Algebra.leftMulMatrix_eq_repr_mul, basis_eq]
  change (basis i).repr (v.atRoot (α i) * α i ^ (k : ℕ)) j = _
  rw [← col_eq, repr_eq]
  rfl
end

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def det3 (m : Sq 3) : ℤ :=
  m 0 0 * m 1 1 * m 2 2 - m 0 0 * m 1 2 * m 2 1 - m 0 1 * m 1 0 * m 2 2 +
  m 0 1 * m 1 2 * m 2 0 + m 0 2 * m 1 0 * m 2 1 - m 0 2 * m 1 1 * m 2 0

def minor {n : ℕ} (m : Sq (n+1)) (j : Fin (n+1)) : Sq n :=
  m.submatrix Fin.succ j.succAbove

def det4 (m : Sq 4) : ℤ :=
  m 0 0 * det3 (minor m 0) - m 0 1 * det3 (minor m 1) +
  m 0 2 * det3 (minor m 2) - m 0 3 * det3 (minor m 3)

def det5 (m : Sq 5) : ℤ :=
  m 0 0 * det4 (minor m 0) - m 0 1 * det4 (minor m 1) +
  m 0 2 * det4 (minor m 2) - m 0 3 * det4 (minor m 3) + m 0 4 * det4 (minor m 4)

theorem det3_eq (m : Sq 3) : m.det = det3 m := Matrix.det_fin_three _

theorem det4_eq (m : Sq 4) : m.det = det4 m := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, det3_eq]
  simp [det4, minor]
  ring

theorem det5_eq (m : Sq 5) : m.det = det5 m := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, det4_eq]
  simp [det5, minor]
  ring

def norm (i : Case) (v : Vec) : ℕ := (det5 (mat i v)).natAbs

theorem norm_eq (i : Case) (v : Vec) :
    Ideal.absNorm (Ideal.span {v.atRoot (rootInt i)}) = norm i v := by
  rw [Ideal.absNorm_span_singleton, norm_det, det5_eq]; rfl

example : norm p31 Vec.X = 2 := by decide +kernel
end Beal.Quintic

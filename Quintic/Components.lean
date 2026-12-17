module
public import Quintic.Secant
public import Quintic.Rank

/-! Restrict to points whose indicated multiples belong to the three integral charts. Normalize
the logarithms by the unit 15N. The rank bound passes to this subgroup, which contains all
the points used in the determinant argument. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Local
open Case Log QuadraticAlgebra
variable (i : Case) (j : Fin 3)

open Jac

def G : AddSubgroup (Points i) := ⨅ j, (H i j).comap (nsmulAddMonoidHom (α:=Points i) (Jac.N i j))

theorem G_mem {P : Points i} : P ∈ G i ↔ ∀ j, Jac.N i j • P ∈ H i j :=
  by unfold G; rw [AddSubgroup.mem_iInf]; rfl

def basis (k : Fin 3) : G i :=
  ⟨triple i k, (G_mem i).mpr fun j => (multiple i j k).property⟩

theorem G_rank : Module.finrank ℤ (G i) ≤ 3 := by
  have : IsAddFG (Points i) := mordell_weil i false
  exact (AddSubgroup.toIntSubmodule (G i)).finrank_le.trans (Descent.rank_bound i)

instance : Module.Finite ℤ (G i) := by
  have : IsAddFG (Points i) := mordell_weil i false
  change Module.Finite ℤ (AddSubgroup.toIntSubmodule (G i))
  infer_instance

lemma N_unit : IsUnit (Jac.N i j:O i) := by
  rw [unit_iff,map_natCast]; cases i <;> fin_cases j <;> decide +kernel

lemma const_unit : IsUnit (15:O i) := by
  rw [unit_iff,map_ofNat]; cases i <;> decide

def mulPoint : G i →+ H i j where
  toFun P := ⟨Jac.N i j • P.val,(G_mem i).mp P.property j⟩
  map_zero' := by ext; simp
  map_add' P Q := by apply Subtype.ext; exact nsmul_add _ _ _

def component : G i →+ O i where
  toFun P := ↑((const_unit i).mul (N_unit i j)).unit⁻¹ * integralLog i j (mulPoint i j P)
  map_zero' := by simp
  map_add' P Q := by simp [mul_add]

lemma component_eq (P : G i) :
    (15*(Jac.N i j:O i))*component i j P = integralLog i j (mulPoint i j P) := by
  let u := ((const_unit i).mul (N_unit i j)).unit
  change (u:O i)*(↑u⁻¹ * _) = _
  rw [← mul_assoc,Units.mul_inv,one_mul]

lemma component_row (k : Fin 3) :
    reduce i 2 (component i j (basis i k)) = num i 2 (getRow j (rows i k)) := by
  apply (((const_unit i).mul (N_unit i j)).map (reduce i 2)).mul_left_cancel
  rw [← map_mul,component_eq,map_mul,map_ofNat,map_natCast]
  exact log_row i j k

variable {i j}
lemma candidate_mem {P : Points i} {a : Bool} (h : sign a P - triple i 0 ∈ H i j) :
    Jac.N i j • P ∈ H i j := by
  have he := (H i j).add_mem ((H i j).nsmul_mem h (Jac.N i j)) (multiple i j 0).property
  change Jac.N i j • (sign a P - triple i 0) + Jac.N i j • triple i 0 ∈ H i j at he
  have es : Jac.N i j • (sign a P - triple i 0) = Jac.N i j • sign a P - Jac.N i j • triple i 0 := nsmul_sub (sign a P) (triple i 0) (Jac.N i j)
  rw [es,sub_add_cancel] at he
  cases a <;> simpa [sign] using he

lemma component_diff (P : G i) (a : Bool) (Q : H i j)
    (e : Q.val = sign a P.val - triple i 0) :
    15 * (sign a (component i j P) - component i j (basis i 0)) = integralLog i j Q := by
  apply (N_unit i j).mul_left_cancel
  have he : Jac.N i j • Q = sign a (mulPoint i j P) - mulPoint i j (basis i 0) := by
    apply Subtype.ext
    change Jac.N i j • Q.val = _
    rw [e,nsmul_sub]
    cases a <;> simp [sign,mulPoint,basis]
  rw [← nsmul_eq_mul (Jac.N i j) (integralLog i j Q),← map_nsmul,he,map_sub]
  have hs : integralLog i j (sign a (mulPoint i j P)) =
      sign a (integralLog i j (mulPoint i j P)) := by cases a <;> simp [sign]
  rw [hs,← component_eq,← component_eq]
  cases a <;> simp only [sign,ite_true,Bool.false_eq_true,ite_false] <;> ring

lemma normalize {t : Zp i} (hn : t ≠ 0) (P : G i) (a : Bool)
    {w : DSub i j} {T : O i}
    (hg : (model i j).graph (sign a P.val - triple i 0) w)
    (hw : ρ i j w = C i t*T) :
    ∃ L : O i, sign a (component i j P) = component i j (basis i 0) + C i t*L ∧
      reduce i 2 (15*L) = reduce i 2 (approxLog (prime i:O i) (u i j) (C i t) T) := by
  let Q : H i j := ⟨_,w,hg⟩
  obtain ⟨L,hl,el⟩ := log_secant hn Q hg hw
  obtain ⟨W,hW⟩ : (15:O i) ∣ L := (const_unit i).dvd
  refine ⟨W,?_,by rw [← hW,el]⟩
  apply (const_unit i).mul_left_cancel
  have e := component_diff P a Q rfl
  rw [hl,hW] at e
  linear_combination e

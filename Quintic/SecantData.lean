module
public import Quintic.Secant

/-! Finite witnesses for a, the normalized ordinate, f, E, T and the divided logarithm L. Each
entry is linear in the residue digit. The kernel checks the defining equations for every
digit modulo p and for every lift of 3 modulo 31². -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Local
open Case Log QuadraticAlgebra
variable (i : Case) (j : Fin 3)

variable (n : ℕ)

structure Cert (S : Type*) where
  a : S
  v : S
  f : S
  E : S
  T : S
  L : S

def witness (i : Case) (j : Fin 3) (n : ℕ) (t : R i n) : Cert (R i n) :=
  let term := fun x y => num i n x + t*num i n y
  match (i,j,n) with
  | (p31, 0, 1) => ⟨term (30,0) (0,0),
      term (10,0) (0,0),
      term (19,0) (0,0),
      term (22,0) (0,0),
      term (22,0) (0,0),
      term (22,0) (0,0)⟩
  | (p31, 1, 1) => ⟨term (6,24) (0,2),
      term (19,30) (0,21),
      term (15,26) (0,18),
      term (14,21) (0,4),
      term (14,21) (0,4),
      term (14,21) (0,4)⟩
  | (p31, 2, 1) => ⟨term (13,13) (0,14),
      term (29,28) (0,28),
      term (18,28) (0,11),
      term (7,8) (0,16),
      term (7,8) (0,16),
      term (7,8) (0,16)⟩
  | (p71, 0, 1) => ⟨term (70,0) (0,0),
      term (17,0) (0,0),
      term (14,0) (0,0),
      term (5,0) (0,0),
      term (5,0) (0,0),
      term (5,0) (0,0)⟩
  | (p71, 1, 1) => ⟨term (31,45) (0,3),
      term (23,58) (0,9),
      term (60,67) (0,9),
      term (4,62) (0,48),
      term (4,62) (0,48),
      term (4,62) (0,48)⟩
  | (p71, 2, 1) => ⟨term (28,11) (0,67),
      term (44,28) (0,35),
      term (16,25) (0,62),
      term (59,64) (0,30),
      term (59,64) (0,30),
      term (59,64) (0,30)⟩
  | (p31, 0, 2) => ⟨term (185,0) (0,0),
      term (320,0) (0,0),
      term (608,0) (0,0),
      term (115,0) (0,0),
      term (115,0) (0,0),
      term (797,0) (0,0)⟩
  | (p31, 1, 2) => ⟨term (316,805) (0,62),
      term (670,868) (0,651),
      term (387,390) (0,558),
      term (355,250) (0,124),
      term (789,126) (0,124),
      term (510,715) (0,124)⟩
  | (p31, 2, 2) => ⟨term (354,458) (0,434),
      term (370,360) (0,868),
      term (173,805) (0,341),
      term (100,304) (0,496),
      term (751,335) (0,496),
      term (782,924) (0,496)⟩
  | (_, _, _) => ⟨0,0,0,0,0,0⟩

def checkBranch (h : R i n) (w : Cert (R i n)) : Prop :=
  let d := num i n (d0 i j)
  let m := num i n (m0 i j)
  let r := num i n (r0 i j)
  let c := num i n (c0 i j)
  let v := num i n (v0 i j)
  let u := num i n (uDig i j)
  let p := (prime i:R i n)
  let a := w.a
  let v' := w.v
  let f := w.f
  let E := w.E
  let T := w.T
  let L := w.L
  let r' := r+p*h*a
  let c' := c+(r+r')*h*a
  let w := rad u c'
  let X := chordX p u r r' (h*E)
  let Y := chordY p u r r' (h*E) v'
  d*(d+m*h)*a = -4 ∧ v'^2 = w ∧ (v'.re.val : ZMod (prime i)) = (v.re.val : ZMod (prime i)) ∧
  (v'+v)*f = delta u a c' c ∧ (v+r'*h*f)*E = 5*u*a ∧ Y*T = E*X ∧
  approxLog p u h T = 15*L

instance (h : R i n) (L : Cert (R i n)) : Decidable (checkBranch i j n h L) := by
  unfold checkBranch; dsimp only; infer_instance

def slopePair (h : R i 1) :=
  num i 1 (getRow j (lin i)) + h*num i 1 (getRow j (quad i))

def liftPair (k : R p31 2) :=
  num p31 2 (getRow j third) + 31*k*(num p31 2 (getRow j (lin p31)) +
    6*num p31 2 (getRow j (quad p31)))

set_option maxHeartbeats 3000000 in
theorem check_digit : ∀ (a : Fin 3) (t : Fin (prime i)),
    checkBranch i a 1 t.val (witness i a 1 t.val) ∧
    (witness i a 1 t.val).L = slopePair i a t.val := by
  cases i <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem check_lift : ∀ (a : Fin 3) (k : Fin 31),
    checkBranch p31 a 2 (3+31*k.val) (witness p31 a 2 k.val) ∧
    num p31 2 (getRow a (rows p31 0))+(3+31*k.val)*(witness p31 a 2 k.val).L =
      liftPair a k.val := by decide +kernel

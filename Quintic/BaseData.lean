module
public import Quintic.Integral

/-! Integral residues for the point at the proposed slope. -/
@[expose] public section
namespace Beal.Quintic.Local
open Case Log QuadraticAlgebra

def l0 : Case → Fin 3 → Pair
  | p31 => ![(14820,0),(18953,2111),(3428,5709)]
  | p71 => ![(250916,0),(62772,257685),(169681,166845)]
def m0 : Case → Fin 3 → Pair
  | p31 => ![(13020,0),(7967,21200),(15314,10523)]
  | p71 => ![(35855,0),(289609,330037),(229330,161189)]
def z0 : Case → Fin 3 → Pair
  | p31 => ![(29790,0),(29790,0),(29790,0)]
  | p71 => ![(357035,0),(357035,0),(357035,0)]
def d0 : Case → Fin 3 → Pair
  | p31 => ![(1800,0),(10986,10702),(17905,24977)]
  | p71 => ![(338104,0),(124187,337361),(64672,340126)]
def rUnit : Case → Fin 3 → Pair
  | p31 => ![(10050,0),(25213,13387),(6125,26272)]
  | p71 => ![(302290,0),(251956,164239),(116998,185029)]
def yUnit : Case → Fin 3 → Pair
  | p31 => ![(3846,0),(8614,21061),(20403,3122)]
  | p71 => ![(342128,0),(52359,202109),(17196,114174)]
def v0 : Case → Fin 3 → Pair
  | p31 => ![(19137,0),(1817,1921),(6942,21201)]
  | p71 => ![(99630,0),(111777,349875),(80416,290063)]
def c0 : Case → Fin 3 → Pair
  | p31 => ![(13609,0),(4984,11198),(18400,173)]
  | p71 => ![(262345,0),(321882,262939),(213397,89875)]
def r0 : Case → Fin 3 → Pair
  | p31 => ![(16151,0),(2077,25213),(19716,6125)]
  | p71 => ![(12070,0),(150094,251956),(105648,116998)]

def tNum : Case → ℕ
  | p31 => 1
  | p71 => 373
def tDen : Case → ℕ
  | p31 => 1
  | p71 => 409

def e (j : Fin 3) : ℕ := if j = 0 then 2 else 1

variable (i : Case) (j : Fin 3)

def baseCheck : Prop :=
  let l := num i 3 (l0 i j)
  let m := num i 3 (m0 i j)
  let z := num i 3 (z0 i j)
  let d := num i 3 (d0 i j)
  let r := num i 3 (rUnit i j)
  let y := num i 3 (yUnit i j)
  let v := num i 2 (v0 i j)
  let a := num i 2 (rUnit i j)
  let X := num i 3 (digits i j)
  let w := (omega : R i 3)
  (ellNum i).atRoot X = denL i*l ∧ (muNum i).atRoot X = denM i*m ∧
  (tDen i:R i 3)*z = -(tNum i:R i 3) ∧
  l+m*z = d ∧ (d.re.val : ZMod (prime i)) ≠ 0 ∧ (m.re.val : ZMod (prime i)) = 0 ∧
  m-(prime i:R i 3)*l*z = w^(e j)*(r*d) ∧
  num i 3 (yDig i j 0) = w^(e j-1)*y ∧
  ((num i 2 (rUnit i j)).re.val : ZMod (prime i)) ≠ 0 ∧
  (v.re.val : ZMod (prime i)) ≠ 0 ∧
  a*v = -num i 2 (yUnit i j) ∧
  (omega : R i 2)^(e j)*a = num i 2 (r0 i j) ∧
  -((omega : R i 2)^(2*(e j-1))*a^2) = num i 2 (c0 i j)

instance : Decidable (baseCheck i j) := by unfold baseCheck; dsimp only; infer_instance

theorem base_ok : ∀ k, baseCheck i k := by cases i <;> decide +kernel

theorem base_den : (denL i : ZMod (prime i)) ≠ 0 ∧ (denM i : ZMod (prime i)) ≠ 0 ∧
    (tDen i : ZMod (prime i)) ≠ 0 := by cases i <;> decide

theorem base_x :
    Xp i 0 * (ell i + mu i * (target i : K i))^2 =
      5*twist i*(mu i-prime i*ell i*(target i : K i))^2 := by
  rw [ell_eq,mu_eq,twist_eq]
  cases i <;> norm_num [Xp,numX,denP,ellNum,muNum,unitNum,denL,denM,denU,Vec.atRoot,target,prime]
  · have := eq31
    grind only
  · have := eq71
    grind only

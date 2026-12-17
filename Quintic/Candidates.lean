module
public import Quintic.Real
public import Quintic.Odd
public import Quintic.CoverTwo

/-! Each pair differs by a class with no dyadic point. -/
@[expose] public section
namespace Beal.Quintic.Descent
open NumberField Case

abbrev Label := Fin 32 × Bool × Bool
def count (dual : Bool) := if dual then 8 else 4

def base (i : Case) (dual : Bool) (j : Fin (count dual)) : Label :=
  let m : Fin 32 := (match i, dual with
    | p31,false => ![0,9,17,24]
    | p31,true => ![0,3,9,10]
    | p71,false => ![0,5,18,23]
    | p71,true => ![0,7,18,21] : Fin 4 → Fin 32) ⟨j.val%4,by omega⟩
  (m,if dual then decide (j.val%4 ≥ 2) else decide (j.val%4 = 1 ∨ j.val%4 = 2),
    dual && decide (j.val ≥ 4))

def flipLabel (i : Case) (dual : Bool) (a : Label) : Label :=
  (⟨(a.1.val ^^^ (forbidden i dual).1.val)%32,by omega⟩,a.2.1,xor a.2.2 (forbidden i dual).2.2)

def candidate (i : Case) (dual : Bool) (j : Fin (count dual)) (b : Bool) : Label :=
  if b then flipLabel i dual (base i dual j) else base i dual j

def listed (i : Case) (dual : Bool) (a : Label) : Prop :=
  ∃ (j : Fin (count dual)) (b : Bool), a = candidate i dual j b

instance (i : Case) (dual : Bool) (a : Label) : Decidable (listed i dual a) := by
  unfold listed; infer_instance

set_option maxHeartbeats 5000000 in
theorem sieve (i : Case) (dual : Bool) :
    ∀ (m : Fin 32) (e f : Bool), realBad i dual (classVec i m e f) = false →
    oddOK i dual m e f → listed i dual (m,e,f) := by
  cases i <;> cases dual <;> decide +kernel

noncomputable section

def reprK (i : Case) (a : Label) : K i := rep i a.1 a.2.1 a.2.2

import Init
def Statement : Prop :=
  ∀ p v y z : Nat, p = 31 ∨ p = 71 → v > 0 → y > 0 → z > 0 →
  Nat.gcd v (p*y) = 1 → z % 2 = 0 →
  (v^4 + p * y^2 = z^5 ↔
    (p = 31 ∧ v = 1 ∧ y = 1 ∧ z = 2) ∨
    (p = 71 ∧ v = 44059 ∧ y = 1107503003 ∧ z = 9810))

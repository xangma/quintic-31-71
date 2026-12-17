module
public import Quintic.Units
public import EllipticCurves.MordellWeil
public import EllipticCurves.SelmerGroup

/-! The two models used in the paper, over the certified fields. -/
@[expose] public section
noncomputable section
open NumberField WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
namespace Beal.Quintic
open Case

def mask : Case → Fin 32
  | p31 => 24
  | p71 => 23

def twist (i : Case) : K i := (unitOf i (mask i)).val

theorem twist_ne (i : Case) : twist i ≠ 0 :=
  ((unitOf i (mask i)).isUnit.map (algebraMap (𝓞 (K i)) (K i))).ne_zero

def D (i : Case) := (prime i : K i) * twist i
theorem D_ne (i : Case) : D i ≠ 0 :=
  mul_ne_zero (by cases i <;> norm_num [prime]) (twist_ne i)

def curve (i : Case) (dual : Bool) : Affine (K i) :=
  ⟨0, (if dual then 5 else -10) * D i, 0, 5*(D i)^2, 0⟩

theorem disc (i : Case) (dual : Bool) :
    (curve i dual).Δ = (if dual then 2000 else 32000) * D i ^ 6 := by
  cases dual <;> simp [curve, Δ, b₂, b₄, b₆, b₈] <;> ring

instance (i : Case) (dual : Bool) : (curve i dual).IsElliptic := by
  rw [isElliptic_iff, disc, isUnit_iff_ne_zero]
  exact mul_ne_zero (by cases dual <;> norm_num) (pow_ne_zero _ (D_ne i))

theorem mordell_weil (i : Case) (dual : Bool) :
    IsAddFG (curve i dual).Point := fg_point_of_numberField

theorem on_curve (i : Case) {x y : K i}
    (h : y^2 = x*(x^2-10*D i*x + 5*D i^2)) :
    (curve i false).Nonsingular x y := by
  apply (curve i false).equation_iff_nonsingular.mp
  apply ((curve i false).equation_iff x y).mpr
  simp only [curve, Bool.false_eq_true, ite_false]
  linear_combination h

namespace TraceIdentities
variable {F : Type*} [Field F]

theorem rotation {W L M : F} (h : W*L^2 + M^2 = 4*W) (A B : F) :
    W*(L*A+M*B)^2 + (M*A-W*L*B)^2 = 4*W*(A^2+W*B^2) := by
  linear_combination (A^2+W*B^2)*h

/-- The square root of the omitted trace times the norm square root. -/
theorem quartic {t Z V u ρ W K : F} (ht : t ≠ 0)
    (hr : 2*t = u*ρ^2) (hk : K^2 = W*(4*Z-t^2))
    (hd : t^5 - 5*Z*t^3 + 5*Z^2*t = 2*V^2) :
    (4*W*V*u*ρ/t^3)^2 = u*(W^2 - 10*W*(K/t)^2 + 5*(K/t)^4) := by
  field_simp
  linear_combination -16*W^2*V^2*u*hr - 16*W^2*u*t*hd +
    5*u*t^2*(2*W*t^2-K^2-W*(4*Z-t^2))*hk

theorem elliptic {x v W u : F} (h : v^2 = u*(W^2 - 10*W*x^2 + 5*x^4)) :
    (5*u*x*v)^2 = (5*u*x^2)*((5*u*x^2)^2 - 10*(W*u)*(5*u*x^2) + 5*(W*u)^2) := by
  linear_combination 25*u^2*x^2*h
end TraceIdentities

/-- From the trace square and Dickson identities to a genuine point
of the elliptic curve. Here A,B are the unscaled coefficients. -/
theorem descent_point (i : Case) {A B L M V ρ : K i}
    (hrot : (prime i : K i) * L^2 + M^2 = 4*prime i)
    (ht : L*A+M*B ≠ 0)
    (hu : 2*(L*A+M*B) = twist i * ρ^2)
    (hd : (L*A+M*B)^5 - 5*(A^2+prime i*B^2)*(L*A+M*B)^3 +
      5*(A^2+prime i*B^2)^2*(L*A+M*B) = 2*V^2) :
    ∃ y, (curve i false).Nonsingular
      (5*twist i*((M*A-prime i*L*B)/(L*A+M*B))^2) y := by
  have hk : (M*A-prime i*L*B)^2 =
      prime i*(4*(A^2+prime i*B^2)-(L*A+M*B)^2) := by
    linear_combination TraceIdentities.rotation hrot A B
  exact ⟨_, on_curve i (TraceIdentities.elliptic (TraceIdentities.quartic ht hu hk hd))⟩

end Beal.Quintic

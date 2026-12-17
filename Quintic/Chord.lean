module
public import Quintic.Formal

/-! Chords on the original model. Write t = -x/y and u = 1/x.
For integral u and t, the sum has integral u and t, and the chord
slope in the (t,-1/y) chart reduces to t₁² + t₁t₂ + t₂². -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Log
open WeierstrassCurve WeierstrassCurve.Affine

section Field
variable {F : Type*} [Field F]

structure Line (a b x y X Y z Z l r : F) : Prop where
  first : y = l*x+r
  second : Y = l*X+r
  third : Z = -(l*z+r)
  sum : a = l^2-x-X-z
  pair : b = x*X+(x+X)*z+2*l*r
  prod : x*X*z = r^2

namespace Line
variable {a b x y X Y z Z l r : F} (h : Line a b x y X Y z Z l r)
include h

theorem ratio :
    r*(x*X*(x+X+a)+y*Y) = -l*x*X*(x*X-b) := by
  rw [h.first,h.second,h.sum,h.pair]
  linear_combination -(l*x+l*X+r)*h.prod

theorem reciprocal :
    (x*X-b)^2 = z*(X*(x^2+a*x+b)+x*(X^2+a*X+b)+2*y*Y) := by
  rw [h.first,h.second,h.sum,h.pair]
  linear_combination 2*(z-2*l^2)*h.prod

theorem parameter :
    z*(r*y*Y+(a*r-2*b*l)*x*X) = r*(x*Y+X*y)*Z := by
  rw [h.first,h.second,h.third,h.sum,h.pair]
  linear_combination -(2*l*x*X+2*l*x*z+2*l*X*z+r*x+r*X+r*z)*h.prod

end Line

theorem find_line (W : Affine F) [DecidableEq F]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (h₆ : W.a₆ = 0)
    {x y X Y : F} (h : W.Equation x y) (H : W.Equation X Y)
    (hxy : ¬(x = X ∧ y = W.negY X Y)) :
    let l := W.slope x X y Y
    Line W.a₂ W.a₄ x y X Y (W.addX x X l) (W.addY x X y l) l (y-l*x) := by
  have he := addPolynomial_slope h H hxy
  rw [addPolynomial_eq,neg_inj,Cubic.prod_X_sub_C_eq,Cubic.toPoly_injective] at he
  have hc := congrArg Cubic.c he
  have hd := congrArg Cubic.d he
  simp only [h₁,h₃,h₆] at hc hd
  constructor
  · ring
  · by_cases hx : x = X
    · have hy : y ≠ W.negY X Y := fun hh => hxy ⟨hx,hh⟩
      have hy' := Y_eq_of_Y_ne h H hx hy
      rw [← hx,← hy']; ring
    rw [slope_of_X_ne hx]
    have hs := sub_ne_zero.mpr hx
    field_simp; ring
  · simp [addY,negY,negAddY,h₁,h₃]; ring
  · simp [addX,h₁]
  · linear_combination hc
  · linear_combination hd

end Field

variable {F : Type*} [Field F] {p : ℕ}

structure Model (p : ℕ) (W : Affine F) where
  R : Subring F
  a : R
  b : R
  units : ∀ x : R, IsUnit (1+(p:R)*x)
  a₁ : W.a₁ = 0
  a₂ : W.a₂ = p*(a : F)
  a₃ : W.a₃ = 0
  a₄ : W.a₄ = (p:F)^2*(b : F)
  a₆ : W.a₆ = 0

namespace Model
variable {W : Affine F} (M : Model p W)

def A : M.R := p*M.a
def B : M.R := (p:M.R)^2*M.b
def d (u : M.R) := 1 + M.A*u + M.B*u^2

structure Chart (x y : F) where
  u : M.R
  t : M.R
  inv : x*u = 1
  param : y*t = -x
  eqn : y^2 = x*(x^2+(M.A:F)*x+(M.B:F))

variable {M} {x y X Y z Z l r : F}
namespace Chart
variable (P : M.Chart x y)
include P

theorem xn : x ≠ 0 := left_ne_zero_of_mul_eq_one P.inv
theorem yn : y ≠ 0 := by
  intro h
  apply P.xn; linear_combination P.param - (P.t:F)*h

theorem inv_eq : (P.u : F) = 1/x := (eq_div_iff P.xn).mpr ((mul_comm _ _).trans P.inv)
theorem t_eq : (P.t : F) = -x/y := (eq_div_iff P.yn).mpr ((mul_comm _ _).trans P.param)

theorem ds : (M.d P.u : F) = (x^2+(M.A:F)*x+(M.B:F))/x^2 := by
  simp only [d,Subring.coe_add,Subring.coe_mul,Subring.coe_pow,Subring.coe_one,P.inv_eq]
  have hn := P.xn
  field_simp

theorem yinv : (-P.t*M.d P.u : F) = y/x^2 := by
  rw [P.t_eq,P.ds]
  have hn := P.xn
  have hy := P.yn
  field_simp
  linear_combination -P.eqn

theorem u_eq : P.u = P.t^2*M.d P.u := by
  apply Subtype.ext
  change (P.u:F) = (P.t:F)^2*(M.d P.u:F)
  rw [P.inv_eq,P.t_eq,P.ds]
  have hn := P.xn
  have hy := P.yn
  field_simp
  linear_combination P.eqn

end Chart

variable (P : M.Chart x y) (Q : M.Chart X Y)

def denom := 1-M.B*P.u*Q.u
lemma denom_unit : IsUnit (denom P Q) := by
  convert M.units (-(p:M.R)*M.b*P.u*Q.u) using 1
  unfold denom B; ring

def num := P.u + Q.u + M.A*P.u*Q.u + (-P.t*M.d P.u)*(-Q.t*M.d Q.u)
def numU := Q.u*M.d P.u+P.u*M.d Q.u+2*(-P.t*M.d P.u)*(-Q.t*M.d Q.u)

lemma denom_val : (denom P Q : F) = (x*X-M.B)/(x*X) := by
  change 1-(M.B:F)*P.u*Q.u = _
  rw [P.inv_eq,Q.inv_eq]
  have hx := P.xn
  have hX := Q.xn
  field_simp

lemma num_val : (num P Q : F) = (x*X*(x+X+M.A)+y*Y)/(x*X)^2 := by
  simp only [num,Subring.coe_add,Subring.coe_mul,Subring.coe_neg,P.yinv,Q.yinv,P.inv_eq,Q.inv_eq]
  have hx := P.xn
  have hX := Q.xn
  field_simp; ring

lemma numU_val : (numU P Q : F) =
    (X*(x^2+(M.A:F)*x+M.B)+x*(X^2+(M.A:F)*X+M.B)+2*y*Y)/(x*X)^2 := by
  change (M.R.subtype (numU P Q)) = _
  simp only [numU,map_add,map_mul,map_neg,map_ofNat,Subring.subtype_apply]
  rw [P.yinv,Q.yinv,P.inv_eq,Q.inv_eq,P.ds,Q.ds]
  have hx := P.xn
  have hX := Q.xn
  field_simp

lemma ratio_mod {m : M.R} (h : m*denom P Q = num P Q) :
    (p:M.R) ∣ m-(P.t^2+P.t*Q.t+Q.t^2) := by
  let φ := Ideal.Quotient.mk (Ideal.span {(p:M.R)})
  have hp : φ (p:M.R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h₁ := congrArg φ P.u_eq
  have h₂ := congrArg φ Q.u_eq
  have h₃ := congrArg φ h
  simp [num,denom,d,A,B,hp] at h₁ h₂ h₃
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ _ = 0
  rw [map_sub,map_add,map_add,map_pow,map_pow,map_mul,h₃,h₁,h₂]
  ring

theorem chord_data (H : Line (M.A:F) (M.B:F) x y X Y z Z l r) :
    ∃ (m u t : M.R), (p:M.R) ∣ m-(P.t^2+P.t*Q.t+Q.t^2) ∧
      z*u = 1 ∧ Z*t = -z ∧ t-P.t-Q.t = -(M.A+2*M.B*m)*P.t*Q.t*t := by
  have hn : (denom P Q : F) ≠ 0 := ((denom_unit P Q).map M.R.subtype).ne_zero
  have hx := P.xn
  have hX := Q.xn
  have hy := P.yn
  have hY := Q.yn
  obtain ⟨m,hm⟩ : denom P Q ∣ num P Q := (denom_unit P Q).dvd
  obtain ⟨u,hu⟩ : (denom P Q)^2 ∣ numU P Q := ((denom_unit P Q).pow 2).dvd
  have hm' := congrArg M.R.subtype hm
  have hu' := congrArg M.R.subtype hu
  rw [map_mul,Subring.subtype_apply,Subring.subtype_apply,Subring.subtype_apply,num_val] at hm'
  rw [map_mul,map_pow,Subring.subtype_apply,Subring.subtype_apply,Subring.subtype_apply,numU_val] at hu'
  have hzu : z*(u:F) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [← mul_assoc,mul_comm _ z,mul_assoc,← hu',denom_val,mul_one,div_pow,← mul_div_assoc,← H.reciprocal]
  have hz := left_ne_zero_of_mul_eq_one hzu
  have hr : r ≠ 0 := by
    intro he; have h := H.prod
    rw [he,zero_pow (by decide : 2 ≠ 0)] at h
    exact mul_ne_zero (mul_ne_zero hx hX) hz h
  have hmr : r*(m:F) = -l := by
    apply mul_left_cancel₀ hn
    rw [← mul_assoc,mul_comm _ r,mul_assoc,← hm',denom_val]
    field_simp
    linear_combination H.ratio
  let k := 1+(M.A+2*M.B*m)*P.t*Q.t
  have hk : IsUnit k := by
    convert M.units ((M.a+2*p*M.b*m)*P.t*Q.t) using 1
    unfold k A B; ring
  obtain ⟨t,ht⟩ : k ∣ P.t+Q.t := hk.dvd
  refine ⟨m,u,t,ratio_mod P Q ((mul_comm _ _).trans hm.symm),hzu,?_,?_⟩
  · have hk' : (k:F) ≠ 0 := (hk.map M.R.subtype).ne_zero
    apply mul_left_cancel₀ hk'
    rw [← mul_assoc,mul_comm _ Z,mul_assoc]
    have ht' : (P.t:F)+Q.t = (k:F)*t := congrArg M.R.subtype ht
    rw [← ht']
    change Z*((P.t:F)+Q.t) = (1+((M.A:F)+2*M.B*m)*P.t*Q.t)* -z
    rw [P.t_eq,Q.t_eq]
    field_simp
    apply mul_left_cancel₀ hr
    linear_combination H.parameter + 2*(M.B:F)*x*X*z*hmr
  · unfold k at ht
    linear_combination -ht

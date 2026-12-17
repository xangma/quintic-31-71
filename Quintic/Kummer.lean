module
public import Quintic.Candidates

/-! The abscissa map into the square-class group. Compare the
constant and linear coefficients of the cubic on the chord. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Descent
open WeierstrassCurve WeierstrassCurve.Affine NumberField
open scoped Classical

section Field
variable {F : Type*} [Field F]

abbrev SC (F : Type*) [Field F] := Units.modPow F 2

def sc (x : F) : SC F := if h : IsUnit x then QuotientGroup.mk h.unit else 1

theorem sc_unit {x : F} (h : x ≠ 0) :
    sc x = QuotientGroup.mk (isUnit_iff_ne_zero.mpr h).unit := dite_eq_left (isUnit_iff_ne_zero.mpr h)

theorem sc_one : sc (1 : F) = 1 := by
  rw [sc_unit one_ne_zero,Units.modPow.unit_eq_one_iff]; exact ⟨1,one_pow _⟩

theorem sc_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : sc (x*y) = sc x * sc y := by
  rw [sc_unit (mul_ne_zero hx hy),sc_unit hx,sc_unit hy,← QuotientGroup.mk_mul]
  congr 1; exact Units.ext rfl

theorem sc_eq {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    sc x = sc y ↔ ∃ z : F, y = x*z^2 := by
  rw [sc_unit hx,sc_unit hy,Units.modPow.mk_eq_mk_iff]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,congrArg Units.val hw⟩
  · rintro ⟨z,hz⟩
    have hn : z ≠ 0 := by intro h; rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero] at hz; contradiction
    exact ⟨(isUnit_iff_ne_zero.mpr hn).unit,Units.ext hz⟩

theorem sc_self (x : SC F) : x*x = 1 := by rw [← sq,Units.modPow.pow_eq_one]

def safe (b x : F) := if x = 0 then b else x

theorem safe_ne {b : F} (hb : b ≠ 0) (x : F) : safe b x ≠ 0 := by
  unfold safe; split <;> assumption

lemma chord_prod {b x y z r m : F} (hb : b ≠ 0)
    (hd : x*y*z = r^2) (hc : x*y+x*z+y*z = b+2*m*r) :
    ∃ u : F, u^2 = safe b x * safe b y * safe b z := by
  by_cases h : x*y*z = 0
  · have hr : r = 0 := by by_contra hn; exact pow_ne_zero _ hn (hd.symm.trans h)
    rw [hr,mul_zero,add_zero] at hc
    refine ⟨b,?_⟩
    simp only [mul_eq_zero] at h
    rcases h with (h|h)|h
    · subst x; simp only [zero_mul,zero_add] at hc
      have hn := mul_ne_zero_iff.mp (hc ▸ hb : y*z ≠ 0)
      rw [← hc]; simp [safe,hn.1,hn.2]; ring
    · subst y; simp only [zero_mul,mul_zero,zero_add,add_zero] at hc
      have hn := mul_ne_zero_iff.mp (hc ▸ hb : x*z ≠ 0)
      rw [← hc]; simp [safe,hn.1,hn.2]; ring
    · subst z; simp only [mul_zero,add_zero] at hc
      have hn := mul_ne_zero_iff.mp (hc ▸ hb : x*y ≠ 0)
      rw [← hc]; simp [safe,hn.1,hn.2]; ring
  · simp only [mul_ne_zero_iff] at h
    exact ⟨r,by simp only [safe,h.1.1,h.1.2,h.2,ite_false]; exact hd.symm⟩

end Field

variable (i : Case) (dual : Bool)
abbrev E := (curve i dual).Point
def B (i : Case) := 5*D i^2
theorem B_ne : B i ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (D_ne i))

def abscissa : E i dual → K i
  | .zero => 1
  | .some x _ _ => safe (B i) x

theorem abscissa_ne (P : E i dual) : abscissa i dual P ≠ 0 := by
  cases P
  · exact one_ne_zero
  · exact safe_ne (B_ne i) _

theorem chord {x y u v : K i}
    (h₁ : (curve i dual).Nonsingular x y) (h₂ : (curve i dual).Nonsingular u v)
    (hxy : ¬ (x = u ∧ y = (curve i dual).negY u v)) :
    let z := (curve i dual).addX x u ((curve i dual).slope x u y v)
    ∃ w : K i, w^2 = safe (B i) x * safe (B i) u * safe (B i) z := by
  have he := addPolynomial_slope h₁.1 h₂.1 hxy
  rw [addPolynomial_eq,neg_inj,Cubic.prod_X_sub_C_eq,Cubic.toPoly_injective] at he
  have hd := congrArg Cubic.d he
  have hc := congrArg Cubic.c he
  let m := (curve i dual).slope x u y v
  apply chord_prod (r := x*m-y) (m := m) (B_ne i)
  · simp only [show (curve i dual).a₃ = 0 from rfl,
      show (curve i dual).a₆ = 0 from rfl] at hd
    unfold m; linear_combination hd
  · simp only [show (curve i dual).a₁ = 0 from rfl,
      show (curve i dual).a₃ = 0 from rfl,show (curve i dual).a₄ = B i from rfl] at hc
    unfold m; linear_combination -hc

theorem sc_add (P Q : E i dual) :
    sc (abscissa i dual (P+Q)) = sc (abscissa i dual P)*sc (abscissa i dual Q) := by
  have hz : sc (abscissa i dual 0) = 1 := sc_one
  rcases P with _|⟨x,y,h₁⟩
  · rw [show (Point.zero : E i dual) = 0 from rfl,hz,one_mul]; rfl
  rcases Q with _|⟨u,v,h₂⟩
  · rw [show (Point.zero : E i dual) = 0 from rfl,hz,mul_one]; rfl
  by_cases hxy : x = u ∧ y = (curve i dual).negY u v
  · rw [Point.add_of_Y_eq hxy.1 hxy.2,hz]
    simp only [abscissa,hxy.1,sc_self]
  rw [Point.add_some hxy]
  simp only [abscissa]
  have ht := chord i dual h₁ h₂ hxy
  have h := (Units.modPow.unit_mul_unit_mul_unit_eq_one_iff
    (isUnit_iff_ne_zero.mpr (safe_ne (B_ne i) x))
    (isUnit_iff_ne_zero.mpr (safe_ne (B_ne i) u))
    (isUnit_iff_ne_zero.mpr (safe_ne (B_ne i) _)) 2).mpr ht
  simp only [sc_unit (safe_ne (B_ne i) _)]
  apply mul_left_cancel (a := (QuotientGroup.mk (isUnit_iff_ne_zero.mpr (safe_ne (B_ne i) x)).unit : SC (K i)) * QuotientGroup.mk (isUnit_iff_ne_zero.mpr (safe_ne (B_ne i) u)).unit)
  exact h.trans (sc_self _).symm

def χ : E i dual →+ Additive (SC (K i)) where
  toFun P := Additive.ofMul (sc (abscissa i dual P))
  map_zero' := congrArg Additive.ofMul sc_one
  map_add' P Q := congrArg Additive.ofMul (sc_add i dual P Q)

module
public import Quintic.Base

/-! Write the variable slope as the reference slope plus h. The rotation identity makes the
change in r exactly ph times an integral factor. One ramified place suffices to distinguish
the two global abscissas. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Local
open Case Log QuadraticAlgebra
variable (i : Case) (j : Fin 3)

lemma pn : (prime i : O i) ≠ 0 := by
  rw [show (prime i : O i) = -s i^2 by rw [s_sq,neg_neg]]
  exact neg_ne_zero.mpr (pow_ne_zero _ (s_ne i))

lemma cc {h : Zp i} (hn : h ≠ 0) : C i h ≠ 0 := by
  intro e
  exact hn (by simpa [C] using congrArg QuadraticAlgebra.re e)

lemma add_unit {x y : O i} (hx : IsUnit x) (hy : red i y = 0) : IsUnit (x+y) := by
  rw [unit_iff,map_add,hy,add_zero]; exact (unit_iff i).mp hx

lemma Base.rot (b : Base i j) : (prime i:O i)*b.l^2+b.m^2 = 4*prime i := by
  apply inj i
  have e := congrArg (embed i j) (rotation_eq i)
  simp only [map_add,map_mul,map_natCast,map_pow,map_ofNat,b.hl,b.hm] at e ⊢
  exact e

structure Move (b : Base i j) (h : O i) where
  a : O i
  r : O i
  c : O i
  ha : b.d*(b.d+b.m*h)*a = -4
  hr : r = b.r+prime i*h*a
  hc : c = b.c+(b.r+r)*h*a

variable {i j} {b : Base i j} {h : O i}
def move (b : Base i j) (h : O i) : Move i j b h :=
  let u := b.ud.mul (add_unit i b.ud (y:=b.m*h) (by rw [map_mul,b.mv,zero_mul]))
  let a := (show b.d*(b.d+b.m*h) ∣ -4 from u.dvd).choose
  let r := b.r+prime i*h*a
  ⟨a,r,b.c+(b.r+r)*h*a,(show b.d*(b.d+b.m*h) ∣ -4 from u.dvd).choose_spec.symm,rfl,rfl⟩

namespace Move
variable (M : Move i j b h)
include M

lemma rsq : M.r^2 = (prime i:O i)*M.c := by
  rw [M.hc,M.hr]; linear_combination b.hc

lemma rv : red i M.r = 0 := by
  rw [M.hr,map_add,map_mul,map_mul,red_p,b.rv]; ring

lemma cv : red i M.c = red i b.c := by
  rw [M.hc,map_add,map_mul,map_mul,map_add,b.rv,M.rv]; ring

lemma frac : b.m-prime i*b.l*(b.z+h) = (b.d+b.m*h)*M.r := by
  have e : (prime i:O i)*b.l*b.d+b.m*(b.d*b.r) = 4*prime i := by
    rw [← b.hr,← b.hd]; linear_combination b.rot i j
  apply mul_left_cancel₀ b.ud.ne_zero
  rw [M.hr]
  linear_combination b.d*b.hr - h*e - prime i*h*M.ha

lemma hx {z : ℚ} (hz : embed i j (z:K i) = incl i (b.z+h)) :
    embed i j (abscissa i z) = incl i (5*u i j*M.r^2) := by
  have hu := add_unit i b.ud (y:=b.m*h) (by rw [map_mul,b.mv,zero_mul])
  have ed : embed i j (ell i+mu i*z) = incl i (b.d+b.m*h) := by
    rw [map_add,map_mul,b.hl,b.hm,hz,← map_mul,← map_add,mul_add,← add_assoc,b.hd]
  have en : embed i j (mu i-prime i*ell i*z) = incl i ((b.d+b.m*h)*M.r) := by
    rw [← M.frac,map_sub,map_mul,map_mul,map_natCast,b.hm,b.hl,hz,map_sub,map_mul,map_mul,map_natCast]
  rw [abscissa,map_mul,map_mul,map_ofNat,twist_val,map_pow,map_div₀,ed,en,map_mul,
    mul_div_cancel_left₀ _ (hu.map (incl i)).ne_zero,map_mul,map_mul,map_ofNat,map_pow]

end Move

lemma different {b : Base i 1} (M : Move i 1 b h) (hh : h ≠ 0) :
    b.r ≠ 0 ∧ M.r ≠ 0 ∧ M.r^2 ≠ b.r^2 := by
  have hc : red i b.c ≠ 0 := by
    rw [red_val i (by decide : 0 < 2),b.dc]; cases i <;> decide +kernel
  have nz (x y : O i) (e : x^2 = prime i*y) (hy : red i y ≠ 0) : ¬ (prime i:O i) ∣ x := by
    rintro ⟨t,rfl⟩
    rw [mul_pow,sq (prime i:O i),mul_assoc] at e
    apply hy
    rw [← mul_left_cancel₀ (pn i) e,map_mul,red_p,zero_mul]
  have h0 := nz _ _ b.hc hc
  have h1 := nz _ _ M.rsq (by rw [M.cv]; exact hc)
  refine ⟨fun e => h0 (by rw [e]; simp),fun e => h1 (by rw [e]; simp),?_⟩
  intro er
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp er with ep|ep
  · have ha : M.a ≠ 0 := right_ne_zero_of_mul (M.ha.symm ▸
      (show (-4:O i) ≠ 0 by
        intro e; have hh := congrArg (red i) e
        rw [map_neg,map_ofNat,map_zero] at hh; revert hh; cases i <;> decide))
    rw [M.hr,add_eq_left] at ep
    exact mul_ne_zero (mul_ne_zero (pn i) hh) ha ep
  · have h2 : IsUnit (2:O i) := (unit_iff i).mpr (by rw [map_ofNat];exact p_odd i)
    obtain ⟨x,hx⟩ : (2:O i) ∣ -(h*M.a) := h2.dvd
    apply h0; refine ⟨x,h2.mul_left_cancel ?_⟩
    rw [M.hr] at ep
    linear_combination ep + (prime i:O i)*hx

lemma separates (i : Case) {z : ℚ} {t : Zp i} (hn : t ≠ 0)
    (ht : (t : ℚ_[prime i]) = ((z-target i:ℚ) : ℚ_[prime i])) :
    Xp i 0 ≠ 0 ∧ abscissa i z ≠ 0 ∧ abscissa i z ≠ Xp i 0 := by
  let b := base i 1
  let M := move b (C i t)
  have hz : embed i 1 (z:K i) = incl i (b.z+C i t) := by
    rw [map_add,← b.hz,← incl_cast i ht,← map_add,← Rat.cast_add,add_sub_cancel]
  obtain ⟨h0,h1,h2⟩ := different M (cc i hn)
  have h5 : (5:O i) ≠ 0 := by
    intro e; have hh := congrArg (red i) e
    rw [map_ofNat,map_zero] at hh; revert hh; cases i <;> decide
  have hu : u i 1 ≠ 0 := by
    intro e; have f := twist_val i 1
    rw [e,map_zero,map_eq_zero] at f
    exact twist_ne i f
  have h5u := mul_ne_zero h5 hu
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · have f := b.hx i 1
    rw [e,map_zero,eq_comm,map_eq_zero_iff _ (inj i)] at f
    exact mul_ne_zero h5u (pow_ne_zero _ h0) f
  · have f := M.hx hz
    rw [e,map_zero,eq_comm,map_eq_zero_iff _ (inj i)] at f
    exact mul_ne_zero h5u (pow_ne_zero _ h1) f
  · have f := M.hx hz
    rw [e,b.hx] at f
    exact h2 (mul_left_cancel₀ h5u (inj i f.symm))

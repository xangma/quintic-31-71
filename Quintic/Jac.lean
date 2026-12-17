module
public import Quintic.Digits
public import Quintic.Points

/-! Denominator-free operations for certifying reductions of fixed
multiples. All operations are related to the actual affine group law. -/
@[expose] public section
namespace Beal.Quintic.Local
open WeierstrassCurve WeierstrassCurve.Affine

structure Jac (R : Type*) where
  x : R
  y : R
  w : R
  deriving DecidableEq

namespace Jac
variable {R S : Type*} [CommRing R] [CommRing S]

def map (f : R →+* S) (P : Jac R) : Jac S := ⟨f P.x,f P.y,f P.w⟩

def chord (a w l x X y : R) : Jac R :=
  let z := l^2-a*w^2-x-X
  ⟨z,l*(x-z)-y,w⟩

def dbl (a b : R) (P : Jac R) : Jac R :=
  let x := 4*P.x*P.y^2
  chord a (2*P.y*P.w) (3*P.x^2+2*a*P.x*P.w^2+b*P.w^4) x x (8*P.y^4)

def add (a : R) (P Q : Jac R) : Jac R :=
  let h := P.x*Q.w^2-Q.x*P.w^2
  chord a (P.w*Q.w*h) (P.y*Q.w^3-Q.y*P.w^3)
    (P.x*Q.w^2*h^2) (Q.x*P.w^2*h^2) (P.y*Q.w^3*h^3)

theorem map_dbl (f : R →+* S) (a b : R) (P : Jac R) :
    map f (dbl a b P) = dbl (f a) (f b) (map f P) := by
  simp only [dbl,chord,map,map_mul,map_add,map_pow,map_sub,map_ofNat]

theorem map_add' (f : R →+* S) (a : R) (P Q : Jac R) :
    map f (add a P Q) = add (f a) (map f P) (map f Q) := by
  simp only [add,chord,map,map_mul,map_pow,map_sub]

end Jac

noncomputable section
namespace Jac
variable {K F : Type*} [Field K] [Field F] {W : Affine K} [DecidableEq K]

structure Scale (W : Affine K) (F : Type*) [Field F] where
  φ : K →+* F
  s : F
  a : F
  b : F
  hs : s ≠ 0
  a₁ : W.a₁ = 0
  a₂ : φ W.a₂ = s^2*a
  a₃ : W.a₃ = 0
  a₄ : φ W.a₄ = s^4*b

variable (M : Scale W F)

def Valid (P : W.Point) (J : Jac F) : Prop :=
  ∃ (x y : K) (h : W.Nonsingular x y), P = Point.some x y h ∧
    M.φ x*J.w^2 = M.s^2*J.x ∧ M.φ y*J.w^3 = M.s^3*J.y

theorem valid_chord {x y X Y : K} (h : W.Nonsingular x y) (H : W.Nonsingular X Y)
    (hn : ¬ (x = X ∧ y = W.negY X Y)) {w l u U v : F}
    (hl : M.φ (W.slope x X y Y)*w = M.s*l)
    (hx : M.φ x*w^2 = M.s^2*u) (hX : M.φ X*w^2 = M.s^2*U)
    (hy : M.φ y*w^3 = M.s^3*v) :
    Valid M (Point.some x y h + Point.some X Y H) (chord M.a w l u U v) := by
  let L := W.slope x X y Y
  have he : M.φ (W.addX x X L)*w^2 = M.s^2*(l^2-M.a*w^2-u-U) := by
    simp only [addX,map_add,map_mul,map_sub,map_pow,M.a₁,map_zero,M.a₂]
    change M.φ L * w = _ at hl
    linear_combination (M.φ L*w+M.s*l)*hl - hx - hX
  refine ⟨_,_,nonsingular_add h H hn,Point.add_some hn,he,?_⟩
  change M.φ (W.addY x X y L)*w^3 = M.s^3*(l*(u-(l^2-M.a*w^2-u-U))-v)
  simp only [addY,negY,negAddY,M.a₁,M.a₃,map_neg,map_add,map_mul,map_sub,map_zero]
  change M.φ L * w = _ at hl
  linear_combination (M.φ x-M.φ (W.addX x X L))*w^2*hl + M.s*l*(hx-he) - hy

variable {M} {P Q : W.Point} {J T : Jac F}

lemma Valid.dbl (h : Valid M P J) (hn : (dbl M.a M.b J).w ≠ 0) :
    Valid M (P+P) (dbl M.a M.b J) := by
  obtain ⟨x,y,h,rfl,hx,hy⟩ := h
  change 2*J.y*J.w ≠ 0 at hn
  have hw := right_ne_zero_of_mul hn
  have hs := M.hs
  have hv := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have h₂ := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hY : M.φ y ≠ 0 := left_ne_zero_of_mul (hy ▸ (mul_ne_zero (pow_ne_zero _ hs) hv) :
    M.φ y*J.w^3 ≠ 0)
  have hne : y ≠ W.negY x y := by
    intro he
    apply mul_ne_zero h₂ hY
    rw [negY,M.a₁,M.a₃,zero_mul,sub_zero,sub_zero] at he
    rw [two_mul,← map_add,show y+y = 0 by linear_combination he,map_zero]
  apply valid_chord M h h (fun e => hne e.2)
  · rw [slope_of_Y_ne rfl hne,negY,M.a₁,M.a₃,zero_mul,zero_mul,sub_zero,sub_zero,sub_zero,sub_neg_eq_add,
      ← two_mul]
    simp only [map_div₀,map_add,map_mul,map_pow,map_ofNat,M.a₂,M.a₄]
    field_simp
    apply mul_right_cancel₀ (pow_ne_zero 3 hw)
    linear_combination 3*J.y*(M.φ x*J.w^2+M.s^2*J.x)*hx +
      2*J.y*M.s^2*M.a*J.w^2*hx -
      M.s*(3*J.x^2+2*M.a*J.x*J.w^2+M.b*J.w^4)*hy
  · linear_combination 4*J.y^2*hx
  · linear_combination 4*J.y^2*hx
  · linear_combination 8*J.y^3*hy

lemma Valid.add (h : Valid M P J) (H : Valid M Q T) (hn : (add M.a J T).w ≠ 0) :
    Valid M (P+Q) (add M.a J T) := by
  obtain ⟨x,y,h,rfl,hx,hy⟩ := h
  obtain ⟨X,Y,H,rfl,hX,hY⟩ := H
  let c := J.x*T.w^2-T.x*J.w^2
  change J.w*T.w*c ≠ 0 at hn
  have hc := right_ne_zero_of_mul hn
  have hw := left_ne_zero_of_mul hn
  have hs := M.hs
  have hd : (M.φ x-M.φ X)*(J.w*T.w)^2 = M.s^2*c := by
    unfold c; linear_combination T.w^2*hx-J.w^2*hX
  have he : (M.φ y-M.φ Y)*(J.w*T.w)^3 = M.s^3*(J.y*T.w^3-T.y*J.w^3) := by
    linear_combination T.w^3*hy-J.w^3*hY
  have hu : M.φ x-M.φ X ≠ 0 := left_ne_zero_of_mul
    (hd ▸ (mul_ne_zero (pow_ne_zero _ hs) hc) : (M.φ x-M.φ X)*(J.w*T.w)^2 ≠ 0)
  have hne : x ≠ X := fun e => hu (sub_eq_zero.mpr (congrArg M.φ e))
  apply valid_chord M h H (fun e => hne e.1)
  · rw [slope_of_X_ne hne,map_div₀,map_sub,map_sub]
    change _ * (J.w*T.w*c) = _
    rw [div_mul_eq_mul_div,div_eq_iff hu]
    apply mul_right_cancel₀ (pow_ne_zero 2 hw)
    linear_combination c*he - M.s*(J.y*T.w^3-T.y*J.w^3)*hd
  · linear_combination T.w^2*c^2*hx
  · linear_combination J.w^2*c^2*hX
  · linear_combination T.w^3*c^3*hy

end Jac
end

namespace Jac
open Case
inductive Step
  | start
  | twice (t : Step)
  | plus (t : Step)

def length : Step → ℕ
  | .start => 1
  | .twice t => length t + length t
  | .plus t => length t + 1

def route : Case → Fin 3 → Step
  | p31,_ => .twice (.twice (.twice (.twice .start)))
  | p71,j => if j = 2 then .twice (.twice (.twice (.plus (.twice (.twice .start)))))
    else .twice (.twice (.twice .start))

def N (i : Case) (j : Fin 3) := length (route i j)
variable {R S : Type*} [CommRing R] [CommRing S]

def run (a b : R) (P : Jac R) : Step → Jac R
  | .start => P
  | .twice t => dbl a b (run a b P t)
  | .plus t => add a (run a b P t) P

theorem map_run (f : R →+* S) (a b : R) (P : Jac R) (t : Step) :
    map f (run a b P t) = run (f a) (f b) (map f P) t := by
  induction t with
  | start => rfl
  | twice t ih => rw [run,run,map_dbl,ih]
  | plus t ih => rw [run,run,map_add',ih]

theorem Valid.run_mul {K F : Type*} [Field K] [Field F] {W : Affine K} [DecidableEq K]
    {M : Scale W F} {P : W.Point} {J : Jac F} (h : Valid M P J) (t : Step)
    (hn : (run M.a M.b J t).w ≠ 0) :
    Valid M (length t • P) (run M.a M.b J t) := by
  induction t with
  | start => rw [length,one_smul]; exact h
  | twice t ih =>
    rw [length,add_smul,run]
    exact (ih (right_ne_zero_of_mul (show 2*(run M.a M.b J t).y*(run M.a M.b J t).w ≠ 0 from hn))).dbl hn
  | plus t ih =>
    rw [length,add_smul,one_smul,run]
    have h' := left_ne_zero_of_mul (left_ne_zero_of_mul (show (run M.a M.b J t).w*J.w*
      ((run M.a M.b J t).x*J.w^2-J.x*(run M.a M.b J t).w^2) ≠ 0 from hn))
    exact (ih h').add h hn

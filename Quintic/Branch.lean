module
public import Quintic.Move

/-! Choose the sign of the ordinate locally so that the normalized ordinate reduces to the
reference value. The reciprocal of the chord slope is hE. After clearing powers of hE the
chord coordinates are units. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Local
open Case Log QuadraticAlgebra
variable (i : Case) (j : Fin 3)

open WeierstrassCurve.Affine
def rad {S : Type*} [CommRing S] (u c : S) := 25*u^3*(5*c^2-10*c+1)

lemma ordinate {x y : K i} (hy : (curve i false).Nonsingular x y)
    {r c : O i} (hx : embed i j x = incl i (5*u i j*r^2)) (hc : r^2 = prime i*c) :
    (embed i j y)^2 = incl i (prime i*r)^2 * incl i (rad (u i j) c) := by
  have e := congrArg (embed i j) (((curve i false).equation_iff x y).mp hy.1)
  simp only [curve,D,Bool.false_eq_true,ite_false,zero_mul,add_zero,map_add,map_mul,map_pow,
    map_neg,map_ofNat,map_natCast,twist_val,hx] at e
  rw [e]
  simp only [rad,map_mul,map_add,map_pow,map_sub,map_ofNat,map_natCast,map_one]
  rw [mul_pow (prime i:F i),← map_pow (incl i) r,hc,map_mul,map_natCast]
  rw [mul_pow (prime i:F i) (incl i r),← map_pow (incl i) r,hc,map_mul,map_natCast]; ring

lemma rad_base (b : Base i j) (h0 : Xp i 0 ≠ 0) : b.v^2 = rad (u i j) b.c := by
  have hn : b.r ≠ 0 := by
    intro e
    have f := b.hx i j
    simp [e,h0] at f
  have e := ordinate i j (point_on_curve i 0) (b.hx i j) b.hc
  rw [b.hy,map_mul _ _ b.v,mul_pow] at e
  apply inj i
  rw [map_pow]
  exact mul_left_cancel₀ (pow_ne_zero _ ((map_ne_zero_iff _ (inj i)).mpr
    (mul_ne_zero (pn i) hn))) e

def sign {G : Type*} [AddGroup G] (a : Bool) (P : G) := if a then -P else P

variable {i j} {b : Base i j} {h : O i} (M : Move i j b h)

theorem orient {x y : K i} (hy : (curve i false).Nonsingular x y)
    (hx : embed i j x = incl i (5*u i j*M.r^2)) (hn : x ≠ 0) (h0 : Xp i 0 ≠ 0) :
    ∃ (a : Bool) (Y : K i) (H : (curve i false).Nonsingular x Y) (v : O i),
      sign a (Point.some _ _ hy) = Point.some _ _ H ∧
      embed i j Y = incl i (prime i*M.r*v) ∧ v^2 = rad (u i j) M.c ∧ red i v = red i b.v := by
  have hr : M.r ≠ 0 := by intro e; simp [e,hn] at hx
  have hp := (map_ne_zero_iff (incl i) (inj i)).mpr (mul_ne_zero (pn i) hr)
  have e : (embed i j y / incl i (prime i*M.r))^2 = incl i (rad (u i j) M.c) := by
    rw [div_pow,ordinate i j hy hx M.rsq,mul_div_cancel_left₀ _ (pow_ne_zero _ hp)]
  obtain ⟨v,hv⟩ := integral_sq i e
  rw [← hv,← map_pow] at e
  have es := inj i e
  rw [eq_div_iff hp,mul_comm,← map_mul] at hv
  have ev : red i v ^ 2 = red i b.v ^ 2 := by
    rw [← map_pow,← map_pow,es,rad_base i j b h0]
    simp only [rad,map_mul,map_pow,map_add,map_sub,M.cv]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ev with h'|h'
  · exact ⟨false,y,hy,v,rfl,hv.symm,es,h'⟩
  · refine ⟨true,_,(nonsingular_neg ..).mpr hy,-v,Point.neg_some _,?_,by rw [neg_sq,es],?_⟩
    · simp [negY,curve,← hv]
    · rw [map_neg,h',neg_neg]

def delta {S : Type*} [CommRing S] (u a c d : S) := 125*u^3*a*(c+d-2)
def chordX {S : Type*} [CommRing S] (p u r R H : S) :=
  1-H^2*(5*u*R^2+5*u*r^2-10*p*u)
def chordY {S : Type*} [CommRing S] (p u r R H v : S) :=
  chordX p u r R H-H^2*(5*u*R^2)+H^3*p*R*v

structure Branch where
  v : O i
  f : O i
  E : O i
  T : O i
  sqv : v^2 = rad (u i j) M.c
  rv : red i v = red i b.v
  hf : (v+b.v)*f = delta (u i j) M.a M.c b.c
  he : (b.v+M.r*h*f)*E = 5*u i j*M.a
  ht : chordY (prime i:O i) (u i j) b.r M.r (h*E) v*T = E*chordX (prime i:O i) (u i j) b.r M.r (h*E)

lemma sum_unit {v : O i} (hv : red i v = red i b.v) : IsUnit (v+b.v) := by
  rw [unit_iff,map_add,hv,← two_mul]
  exact mul_ne_zero (p_odd i) ((unit_iff i).mp b.uv)

lemma den_unit (f : O i) : IsUnit (b.v+M.r*h*f) :=
  add_unit i b.uv (by rw [map_mul,map_mul,M.rv];ring)

lemma U_unit (H : O i) : IsUnit (chordX (prime i:O i) (u i j) b.r M.r H) := by
  rw [unit_iff]
  simp [chordX,M.rv,b.rv]

lemma V_unit (H v : O i) : IsUnit (chordY (prime i:O i) (u i j) b.r M.r H v) := by
  rw [unit_iff]
  simp [chordY,chordX,M.rv,b.rv]

lemma branch_exists {v : O i} (es : v^2 = rad (u i j) M.c) (hv : red i v = red i b.v) :
    ∃ B : Branch M, B.v = v := by
  obtain ⟨f,hf⟩ : v+b.v ∣ delta (u i j) M.a M.c b.c := (sum_unit hv).dvd
  obtain ⟨E,he⟩ : b.v+M.r*h*f ∣ 5*u i j*M.a := (den_unit M f).dvd
  obtain ⟨T,ht⟩ : chordY (prime i:O i) (u i j) b.r M.r (h*E) v ∣
      E*chordX (prime i:O i) (u i j) b.r M.r (h*E) := (V_unit M _ _).dvd
  exact ⟨⟨v,f,E,T,es,hv,hf.symm,he.symm,ht.symm⟩,rfl⟩

lemma secant_id (B : Branch M) (h0 : Xp i 0 ≠ 0) :
    (prime i*M.r*B.v+prime i*b.r*b.v)*(h*B.E) =
      5*u i j*M.r^2-5*u i j*b.r^2 := by
  have ev : B.v-b.v = (b.r+M.r)*h*B.f := by
    apply (sum_unit B.rv).mul_left_cancel
    rw [show (B.v+b.v)*(B.v-b.v) = B.v^2-b.v^2 by ring,B.sqv,rad_base i j b h0,
      mul_left_comm _ _ B.f,B.hf]
    unfold rad delta
    linear_combination 125*u i j^3*(M.c+b.c-2)*M.hc
  have ey : M.r*B.v+b.r*b.v = (M.r+b.r)*(b.v+M.r*h*B.f) := by
    linear_combination M.r*ev
  rw [mul_assoc (prime i:O i),mul_assoc (prime i:O i) b.r,← mul_add (prime i : O i),ey]
  linear_combination (prime i:O i)*(M.r+b.r)*h*B.he - 5*u i j*(M.r+b.r)*M.hr

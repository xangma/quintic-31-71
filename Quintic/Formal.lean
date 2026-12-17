module
public import Quintic.Limit

/-! A polynomial approximation to the logarithm in the unscaled
parameter t = -x/y on y² = x³ + pa x² + p²b x. -/
@[expose] public section
namespace Beal.Quintic.Log

section Ring
variable {R : Type*} [CommRing R]

def series (p a b x : R) :=
  15*x + 5*p*a*x^3 + 3*p^2*(a^2+2*b)*x^5

lemma series_bound {p a b x y z m : R} (c : R)
    (hx : c ∣ x) (hy : c ∣ y) (hz : c ∣ z)
    (hm : p ∣ m-(x^2+x*y+y^2))
    (he : z-x-y = -(p*a+2*p^2*b*m)*x*y*z) :
    p^3*c^3 ∣ series p a b z - (series p a b x + series p a b y) := by
  let s := x+y
  let M := x^2+x*y+y^2
  let d := z-s
  let H := z^4+z^3*s+z^2*s^2+z*s^3+s^4
  have hd : d = -(p*a+2*p^2*b*m)*x*y*z := by unfold d s; rw [← sub_sub]; exact he
  have hd' : p*c^3 ∣ d := by
    rw [hd,show -(p*a+2*p^2*b*m)*x*y*z = p*(x*y*z)*(-(a+2*p*b*m)) by ring]
    apply dvd_mul_of_dvd_left
    rw [show c^3 = c*c*c by ring]
    exact mul_dvd_mul (dvd_refl p) (mul_dvd_mul (mul_dvd_mul hx hy) hz)
  have h₁ (u : R) : p^3*c^3 ∣ p^2*d*u := by
    rw [show p^3*c^3 = p^2*(p*c^3) by ring]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hd') _
  have h₂ (u : R) : p^3*c^3 ∣ p^3*(x*y*z)*u := by
    rw [show c^3 = c*c*c by ring]
    exact dvd_mul_of_dvd_left
      (mul_dvd_mul (dvd_refl (p^3)) (mul_dvd_mul (mul_dvd_mul hx hy) hz)) _
  obtain ⟨e,hm'⟩ : p ∣ m-M := hm
  have h₃ : p^3*c^3 ∣ p^2*d*(-15*a^2*M*x*y-30*b*x*y*M+3*(a^2+2*b)*H) +
      p^3*(x*y*z)*(-30*a*b*M*m-30*b*e) +
      p^2*d*(-5*a*(a+2*p*b*m)*x*y*z*(z+2*s)) :=
    dvd_add (dvd_add (h₁ _) (h₂ _)) (h₁ _)
  convert h₃ using 1
  unfold series H d M s
  unfold d s at hd; unfold M at hm'
  linear_combination (15 + 15*a*p*(x^2+x*y+y^2) + 5*a*p*(z-(x+y))*(z+2*(x+y))) * hd -
    30*b*p^2*x*y*z * hm'

end Ring

structure Parameter (p : ℕ) (R G : Type*) [CommRing R] [AddCommGroup G] where
  a : R
  b : R
  t : G → R
  zero : t 0 = 0
  chord : ∀ P Q, ∃ m : R,
    (p : R) ∣ m - ((t P)^2+t P*t Q+(t Q)^2) ∧
    t (P+Q) - t P - t Q = -((p : R)*a + 2*(p : R)^2*b*m)*t P*t Q*t (P+Q)

noncomputable section
namespace Parameter
variable {p : ℕ} {R G : Type*} [CommRing R] [AddCommGroup G] (u : Parameter p R G)

theorem next {P : G} {k : ℕ} (Q : G) (h : (p : R)^k ∣ u.t P) :
    (p : R)^(k+1) ∣ u.t (P+Q) - (u.t P + u.t Q) := by
  obtain ⟨m,_,he⟩ := u.chord P Q
  rw [← sub_sub,he,pow_succ']
  rw [show -((p:R)*u.a+2*(p:R)^2*u.b*m)*u.t P*u.t Q*u.t (P+Q) =
      (p:R)*u.t P * (-(u.a+2*p*u.b*m)*u.t Q*u.t (P+Q)) by ring]
  exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ h) _

lemma closed {P Q : G} {k : ℕ} (h : (p:R)^k ∣ u.t P) (h' : (p:R)^k ∣ u.t Q) :
    (p:R)^k ∣ u.t (P+Q) := by
  have he := (pow_dvd_pow _ (Nat.le_succ k)).trans (u.next Q h)
  simpa using dvd_add he (dvd_add h h')

lemma step {P : G} {k : ℕ} (h : (p:R)^k ∣ u.t P) : (p:R)^(k+1) ∣ u.t (p • P) := by
  have aux (n : ℕ) : (p:R)^(k+1) ∣ u.t (n • P) - (n:R)*u.t P := by
    induction n with
    | zero => simp [u.zero]
    | succ n ih =>
      rw [succ_nsmul',Nat.cast_succ]
      convert dvd_add (u.next (n • P) h) ih using 1
      ring
  simpa using dvd_add (aux p) (show (p:R)^(k+1) ∣ (p:R)*u.t P by
    rw [pow_succ']; exact mul_dvd_mul_left _ h)

variable [Fact p.Prime] (π : R →+ ℤ_[p])

def approx : Approx p G where
  f P := π (series p u.a u.b (u.t P))
  zero := by simp [u.zero,series]
  good P k := (p : R)^k ∣ u.t P
  all _ := by simp
  origin _ := by simp [u.zero]
  add := u.closed
  step := u.step
  error := by
    intro P Q k h h'
    obtain ⟨m,hm,he⟩ := u.chord P Q
    have hv := series_bound _ h h' (u.closed h h') hm he
    rw [← pow_mul,← pow_add] at hv
    obtain ⟨z,hz⟩ := (pow_dvd_pow (p:R) (show 2*k+3 ≤ 3+k*3 by omega)).trans hv
    rw [← map_add,← map_sub,hz,show (p:R)^(2*k+3)*z = p^(2*k+3) • z by
      rw [nsmul_eq_mul,Nat.cast_pow],map_nsmul,nsmul_eq_mul,Nat.cast_pow]
    exact dvd_mul_right _ _

def log : G →+ ℤ_[p] := (u.approx π).hom

theorem log_precision {P : G} {k : ℕ} (h : (p:R)^k ∣ u.t P) :
    (p : ℤ_[p])^(2*k+2) ∣ u.log π P - π (series p u.a u.b (u.t P)) :=
  (u.approx π).precision (k := k) h

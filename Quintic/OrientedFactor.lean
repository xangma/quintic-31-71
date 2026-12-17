module
public import Quintic.Fifth

/-! Choose the sign by parity, then remove the factor above two before
extracting a fifth root. This works throughout with integral ideals. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Quadratic
open Case
def w : (i : Case) → R i
  | p31 => ⟨0,1⟩
  | p71 => ⟨10,1⟩

def d : Case → ℕ
  | p31 => 1
  | p71 => 21

variable (i : Case)
def wb := (d i : R i) - w i
def s := w i - wb i

theorem s_sq : s i ^ 2 = -(prime i : R i) := by cases i <;> decide +kernel
theorem w_mul : w i * wb i = 2^j i := by cases i <;> decide +kernel

private theorem coprime_pair {S : Type*} [CommRing S] {x y : S}
    (hh : IsCoprime (x+y) (x*y)) : IsCoprime x y := by
  have h := hh.of_mul_right_right
  exact IsCoprime.of_add_mul_right_left (by simpa using h : IsCoprime (x + 1*y) y)

theorem coprime_w : IsCoprime (w i) (wb i) := by
  apply coprime_pair
  rw [w_mul,show w i + wb i = (d i : R i) by unfold wb; ring]
  apply IsCoprime.pow_right
  simpa using coprime_cast (R := R i) (show (d i).Coprime 2 by cases i <;> decide)

private theorem sign {V Y : ℕ} (hv : Odd V) (hy : Odd Y) :
    ∃ x y : ℤ, Odd x ∧ y^2 = (Y : ℤ)^2 ∧ 2*x+y*d i = (V : ℤ)^2 := by
  have h1 : Odd ((V : ℤ)^2) := (by exact_mod_cast hv : Odd (V : ℤ)).pow
  have h2 : Odd ((Y : ℤ)*d i) := (by exact_mod_cast hy : Odd (Y : ℤ)).mul
    (by cases i <;> decide)
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  by_cases h : Even (a-b)
  · obtain ⟨k,hk⟩ := h
    refine ⟨a+b+1,-(Y : ℤ),⟨k+b,by omega⟩,by ring,?_⟩
    rw [neg_mul]; omega
  · exact ⟨a-b,Y,Int.not_even_iff_odd.mp h,rfl,by omega⟩

theorem oriented_factor {V Y Z : ℕ} (hp : Primitive i V Y Z) :
    ∃ (y : ℤ) (u : R i), y^2 = (Y : ℤ)^2 ∧
      2^j i * (V^2 + y*s i : R i)^j i = (w i)^2*u^5 := by
  obtain ⟨_,_,_,hc,hz,he⟩ := hp
  obtain ⟨hv,hvz,_⟩ := elementary i hc hz he
  have hy : Odd Y := by
    by_contra hn
    have heY : 2 ∣ prime i * Y^2 :=
      dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hn))
        (by decide : 2 ≠ 0)) _
    exact hv.not_two_dvd_nat (Nat.prime_two.dvd_of_dvd_pow
      ((Nat.dvd_add_left heY).mp (he ▸ dvd_pow (even_iff_two_dvd.mp hz) (by decide : 5 ≠ 0) :
        2 ∣ V^4 + prime i * Y^2)))
  obtain ⟨x,y,hx,hy',he'⟩ := sign i hv hy
  let F : R i := x + y*w i
  let G : R i := x + y*wb i
  have hsum : F+G = (V : R i)^2 := by
    have h : 2*(x:R i)+y*d i = (V : R i)^2 := by exact_mod_cast he'
    unfold F G wb; linear_combination h
  have hdiff : F-G = y*s i := by unfold F G s; ring
  have hF : (V^2 + y*s i : R i) = 2*F := by linear_combination -hsum - hdiff
  have hprod : 4*(F*G) = (Z : R i)^5 := by
    have h1 : (F+G)^2 = (V:R i)^4 := by rw [hsum]; ring
    have h2 : (F-G)^2 = -(prime i : R i)*(Y:R i)^2 := by
      rw [hdiff,mul_pow,s_sq,show (y:R i)^2 = (Y:R i)^2 by exact_mod_cast hy',mul_comm]
    have h3 : (V:R i)^4 + prime i*(Y:R i)^2 = (Z:R i)^5 := by exact_mod_cast he
    linear_combination h1 - h2 + h3
  have hfg : IsCoprime F G := by
    apply coprime_pair
    rw [hsum]
    exact ((coprime_cast (R := R i) hvz).pow_left.pow_right (n := 5)).of_isCoprime_of_dvd_right
      ⟨4,by rw [← hprod,mul_comm]⟩
  have odd_coprime : IsCoprime (x : R i) (2^j i) := by
    apply IsCoprime.pow_right
    obtain ⟨k,rfl⟩ := hx
    refine ⟨1,-k,?_⟩; push_cast; ring
  have hfw : IsCoprime F (w i) :=
    (odd_coprime.of_isCoprime_of_dvd_right ⟨_,(w_mul i).symm⟩).add_mul_right_left _
  have hgw : IsCoprime G (wb i) :=
    (odd_coprime.of_isCoprime_of_dvd_right ⟨w i, by rw [mul_comm,w_mul]⟩).add_mul_right_left _
  have hcop : IsCoprime (F^j i * wb i^2) (G^j i * w i^2) :=
    (hfg.pow_left.pow_right.mul_right hfw.pow_left.pow_right).mul_left
      (hgw.symm.pow_left.pow_right.mul_right (coprime_w i).symm.pow_left.pow_right)
  have heq : (F^j i * wb i^2) * (G^j i * w i^2) = ((Z:R i)^j i)^5 := by
    calc
      _ = (F*G)^j i * (w i * wb i)^2 := by rw [mul_pow,mul_pow]; ring
      _ = (4*(F*G))^j i := by rw [w_mul, mul_pow, mul_comm, ← pow_mul, mul_comm (j i), pow_mul]; norm_num [mul_pow]
      _ = _ := by rw [hprod, ← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨u,hu⟩ := fifth_root hcop heq
  refine ⟨y,u,hy',?_⟩
  rw [hF,mul_pow,hu]
  -- F^j * wb² = (2F)^j / λ since 2^j = w * wb.
  rw [← w_mul]
  ring

end Beal.Quintic.Quadratic

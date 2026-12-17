module
public import Quintic.Param

/-! Integrality of the slope and recovery of the primitive integer triples. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic
open Case

theorem prime_prime (i : Case) : (prime i).Prime := by cases i <;> decide

theorem slope_integral {p Z : ℕ} {A B : ℚ} (hp : p.Prime) (hz : 0 < Z) (hc : ¬ p ∣ Z)
    (he : A^2 + p*B^2 = (Z : ℚ)) : A ≠ 0 ∧ 0 ≤ padicValRat p (B/A) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz' : (Z : ℚ) ≠ 0 := by positivity
  have vz : padicValRat p (Z : ℚ) = 0 := by
    rw [padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd hc]; rfl
  by_cases hb : B = 0
  · subst B; simp at he; exact ⟨fun ha => hz' (he.symm.trans (by rw [ha]; norm_num)), by simp⟩
  have val : padicValRat p (p*B^2) = 1 + 2 * padicValRat p B := by
    rw [padicValRat.mul hp' (pow_ne_zero 2 hb),padicValRat.self hp.one_lt,padicValRat.pow]
    norm_num
  have ha : A ≠ 0 := by
    intro ha; rw [ha,zero_pow (by decide : 2 ≠ 0),zero_add] at he
    rw [he,vz] at val; omega
  have va : padicValRat p (A^2) = 2*padicValRat p A := by rw [padicValRat.pow]; norm_num
  have h := padicValRat.add_eq_min (p := p) (he ▸ hz' : A^2+p*B^2 ≠ 0)
    (pow_ne_zero 2 ha) (mul_ne_zero hp' (pow_ne_zero 2 hb)) (by rw [va,val]; omega)
  rw [he,vz,va,val] at h
  exact ⟨ha,by rw [padicValRat.div hb ha]; omega⟩

variable (i : Case)
def ImagEq (A B : ℚ) (Y : ℕ) : Prop :=
  (re i * imagPart (prime i : ℚ) A B + im i * realPart (prime i : ℚ) A B)^2 = (Y : ℚ)^2

def Primitive (V Y Z : ℕ) : Prop :=
  0 < V ∧ 0 < Y ∧ 0 < Z ∧ V.Coprime (prime i*Y) ∧ Even Z ∧ V^4+prime i*Y^2 = Z^5

def Orientation : Prop :=
  ∀ V Y Z, Primitive i V Y Z → ∃ A B : ℚ,
    RealEq i A B V ∧ ImagEq i A B Y ∧ A^2+prime i*B^2 = (Z : ℚ)

def target : Case → ℚ
  | p31 => -1
  | p71 => -373/409

def SlopeUniqueness : Prop :=
  ∀ z : ℚ, 0 ≤ padicValRat (prime i) z → ell i + mu i*z ≠ 0 →
    (∃ y, (curve i false).Nonsingular (abscissa i z) y) → z = target i

def listed : Case → ℕ → ℕ → ℕ → Prop
  | p31, V, Y, Z => V = 1 ∧ Y = 1 ∧ Z = 2
  | p71, V, Y, Z => V = 44059 ∧ Y = 1107503003 ∧ Z = 9810

theorem elementary {V Y Z : ℕ} (hc : V.Coprime (prime i*Y)) (hz : Even Z)
    (he : V^4+prime i*Y^2 = Z^5) : Odd V ∧ V.Coprime Z ∧ ¬ prime i ∣ Z := by
  obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_right.mp hc
  have h3 : V.Coprime Z := by
    apply Nat.Coprime.of_dvd_right (dvd_pow_self Z (by decide : 5 ≠ 0))
    rw [← he,pow_succ V, Nat.coprime_mul_right_add_right]
    exact Nat.coprime_mul_iff_right.mpr ⟨h1,h2.pow_right 2⟩
  have h4 : (prime i).Coprime Z := by
    apply Nat.Coprime.of_dvd_right (dvd_pow_self Z (by decide : 5 ≠ 0))
    rw [← he, Nat.coprime_add_mul_left_right]
    exact h1.symm.pow_right 4
  exact ⟨Nat.coprime_two_left.mp (h3.symm.of_dvd_left (even_iff_two_dvd.mp hz)),
    h3,(prime_prime i).coprime_iff_not_dvd.mp h4⟩

/-- A primitive ratio determines the two bases and then the target. -/
theorem recover {V Y Z v y z W : ℕ} (hc : V.Coprime Y) (hc' : v.Coprime y)
    (hr : V^2*y = v^2*Y) (he : V^4+W*Y^2 = Z^5) (he' : v^4+W*y^2 = z^5) :
    V = v ∧ Y = y ∧ Z = z := by
  have hv : V^2 = v^2 := Nat.dvd_antisymm
    ((hc.pow_left 2).dvd_of_dvd_mul_right (by rw [← hr]; exact dvd_mul_right _ _))
    ((hc'.pow_left 2).dvd_of_dvd_mul_right (by rw [hr]; exact dvd_mul_right _ _))
  have hy : Y = y := Nat.dvd_antisymm
    ((hc.pow_left 2).symm.dvd_of_dvd_mul_left (by rw [hr]; exact dvd_mul_left _ _))
    ((hc'.pow_left 2).symm.dvd_of_dvd_mul_left (by rw [← hr]; exact dvd_mul_left _ _))
  have h := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hv
  rw [h,hy,he'] at he
  exact ⟨h,hy,(Nat.pow_left_inj (by decide : 5 ≠ 0)).mp he.symm⟩

theorem recover_list {V Y Z : ℕ} {A B : ℚ} (hc : V.Coprime (prime i*Y))
    (he : V^4+prime i*Y^2 = Z^5) (ha : A ≠ 0) (hr : RealEq i A B V)
    (hi : ImagEq i A B Y) (hs : B/A = target i) : listed i V Y Z := by
  have hB := (div_eq_iff ha).mp hs
  subst B
  have hcy := (Nat.coprime_mul_iff_right.mp hc).2
  cases i <;> norm_num [RealEq,ImagEq,re,im,prime,realPart,imagPart,target] at hr hi
  · have hsq : ((V:ℚ)^2*1)^2 = (1^2*(Y:ℚ))^2 := by rw [← hr]; linear_combination hi
    have hn : (V^2*1)^2 = (1^2*Y)^2 := by exact_mod_cast hsq
    exact recover hcy (by decide : Nat.Coprime 1 1)
      (Nat.pow_left_injective (by decide : 2 ≠ 0) hn) he (by decide +kernel : 1^4+31*1^2 = (2:ℕ)^5)
  · have hsq : ((V:ℚ)^2*1107503003)^2 = (44059^2*(Y:ℚ))^2 := by
      rw [← hr]; linear_combination 44059^4*hi
    have hn : (V^2*1107503003)^2 = (44059^2*Y)^2 := by exact_mod_cast hsq
    exact recover hcy (by decide +kernel : Nat.Coprime 44059 1107503003)
      (Nat.pow_left_injective (by decide : 2 ≠ 0) hn) he
        (by decide +kernel : 44059^4+71*1107503003^2 = (9810:ℕ)^5)

theorem reduction (ho : Orientation i) (hu : SlopeUniqueness i) (V Y Z : ℕ) :
    Primitive i V Y Z ↔ listed i V Y Z := by
  constructor
  · intro h
    obtain ⟨A,B,hr,hi,hn⟩ := ho V Y Z h
    obtain ⟨_,_,hz,hc,heven,he⟩ := h
    obtain ⟨hv,hvz,hp⟩ := elementary i hc heven he
    obtain ⟨ha,hs⟩ := slope_integral (prime_prime i) hz hp hn
    obtain ⟨_,hd,hpt⟩ := param_point i hv heven hvz ha hr hn
    exact recover_list i hc he ha hr hi (hu _ hs hd hpt)
  · cases i <;> rintro ⟨rfl,rfl,rfl⟩ <;> unfold Primitive <;> rw [even_iff_two_dvd] <;> decide +kernel

end Beal.Quintic

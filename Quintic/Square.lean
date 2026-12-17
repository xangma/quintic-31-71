module
public import Quintic.Trace

/-! Square descent from the integral Dickson equation. We exclude 5 | V
by dividing out 5 and comparing norms, avoiding a local Newton polygon. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic
open NumberField Ideal

variable {V Z : ℕ} {i : Case}

theorem coprime_cast {R : Type*} [CommRing R] {a b : ℕ} (hc : a.Coprime b) :
    IsCoprime (a : R) (b : R) := by
  simpa using hc.isCoprime.map (algebraMap ℤ R)

theorem no_norm_factor {a : 𝓞 (K i)} {p : ℕ} (hp : p.Prime)
    (hc : IsCoprime (p : 𝓞 (K i)) a) : ¬ p ∣ N a := by
  intro hd
  obtain ⟨P,hP,hu,hdiv⟩ := exists_isMaximal_dvd_of_dvd_absNorm' hp _ hd
  have hm : (p : 𝓞 (K i)) ∈ P := by
    have : (p : ℤ) ∈ under ℤ P := by rw [hu]; exact subset_span (Set.mem_singleton _)
    simpa using (mem_under ℤ P).mp this
  exact Ideal.IsPrime.notMem_of_isCoprime_of_mem hc hm
    ((span_singleton_le_iff_mem P).mp (Ideal.dvd_iff_le.mp hdiv))

private theorem five_aux {t : 𝓞 (K i)} {w : ℕ}
    (hc : Nat.Coprime 5 Z) (he : TraceEq (5*w) Z t) :
    ∃ u : 𝓞 (K i), t*u = ↑(10*w^2 : ℕ) ∧ IsCoprime 5 u := by
  obtain ⟨a,ha,h5⟩ := five_ramified i
  unfold TraceEq at he
  push_cast at he
  let y := (Z : 𝓞 (K i))
  let b := (w : 𝓞 (K i))
  have et : t^5 = 5 * (5*(2*b^2) + t*(y*t^2-y^2)) := by
    unfold b y; linear_combination he
  have ad : a ∣ (5 : 𝓞 (K i)) := (dvd_pow_self _ (by decide : 5 ≠ 0)).trans h5.dvd
  have at' : a ∣ t := ha.dvd_of_dvd_pow (et ▸ dvd_mul_of_dvd_left ad _ : a ∣ t^5)
  have ax : a^5*a ∣ t^5 := by
    rw [et]
    exact mul_dvd_mul h5.dvd (dvd_add (dvd_mul_of_dvd_left ad _) (dvd_mul_of_dvd_left at' _))
  obtain ⟨r,hr⟩ := at'
  rw [hr, mul_pow, mul_dvd_mul_iff_left (pow_ne_zero _ ha.ne_zero)] at ax
  obtain ⟨s,hs⟩ := ha.dvd_of_dvd_pow ax
  have ht : t = a^2*s := by rw [hr, hs]; ring
  obtain ⟨d,hd⟩ := h5.symm.dvd
  let u := y^2 + (d*a^3*s^4 - y*(a^4*s^2))
  have ht4 : t^4 = 5*(d*a^3*s^4) := by
    rw [ht]
    linear_combination a^3*s^4*hd
  refine ⟨u,?_,?_⟩
  · apply mul_left_cancel₀ (show (5 : 𝓞 (K i)) ≠ 0 by norm_num)
    push_cast
    unfold u y
    have ht2 : t^2 = a^4*s^2 := by rw [ht]; ring
    rw [← ht2]
    linear_combination he - t * ht4
  · have hc' : IsCoprime (5 : 𝓞 (K i)) y := by simpa [y] using coprime_cast (R := 𝓞 (K i)) hc
    have hy : IsCoprime a (y^2) := (hc'.of_isCoprime_of_dvd_left ad).pow_right
    have hu : IsCoprime a u := by
      convert hy.add_mul_right_right (d*a^2*s^4-y*a^3*s^2) using 1
      unfold u; ring
    exact (hu.pow_left (m := 5)).of_isCoprime_of_dvd_left h5.symm.dvd

theorem five_not_dvd {t : 𝓞 (K i)} (hv : Odd V) (hz : Even Z) (hc : Nat.Coprime V Z)
    (he : TraceEq V Z t) : ¬5 ∣ V := by
  rintro ⟨w,rfl⟩
  have hw : 0 < w := by
    by_contra! h
    have : w = 0 := by omega
    simp [this] at hv
  obtain ⟨u,hu,hu5⟩ := five_aux (hc.of_dvd_left (dvd_mul_right 5 w)) he
  have hn := congrArg N hu
  rw [N_mul, trace_norm hv hz he, N_nat] at hn
  have eq : N u = 5 * (400*w^8) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*(5*w)^2 by positivity)
    rw [hn]; ring
  exact no_norm_factor Nat.prime_five (by simpa using hu5 : IsCoprime ((5 : ℕ) : 𝓞 (K i)) u)
    ⟨_,eq⟩

theorem square_class {t : 𝓞 (K i)} (hv : Odd V) (hz : Even Z) (hc : Nat.Coprime V Z)
    (he : TraceEq V Z t) :
    ∃ (m : Fin 32) (r : 𝓞 (K i)), 2*t = (unitOf i m).val*r^2 := by
  have h5 := five_not_dvd hv hz hc he
  obtain ⟨a,ha,h2⟩ := two_ramified i
  have ad : a ∣ (2 : 𝓞 (K i)) := (dvd_pow_self _ (by decide : 5 ≠ 0)).trans h2.dvd
  have hna : N a = 2 := by
    have e := Nat.dvd_antisymm (N_dvd h2.dvd) (N_dvd h2.symm.dvd)
    rw [N_pow, show N (2 : 𝓞 (K i)) = 2^5 from by simpa using N_nat i 2] at e
    exact Nat.pow_left_injective (by decide : 5 ≠ 0) e
  let z := (Z : 𝓞 (K i))
  let v := (V : 𝓞 (K i))
  have az : a ∣ z := by
    obtain ⟨k,hk⟩ := hz
    unfold z
    rw [hk, Nat.cast_add, ← two_mul]
    exact dvd_mul_of_dvd_left ad _
  have at' : a ∣ t := by
    apply ha.dvd_of_dvd_pow (n := 5)
    have et : t^5 = 2*v^2 + z*(5*t^3-5*z*t) := by
      unfold z v; unfold TraceEq at he; linear_combination he
    rw [et]; exact dvd_add (dvd_mul_of_dvd_left ad _) (dvd_mul_of_dvd_left az _)
  obtain ⟨b,hb⟩ := at'
  have hnb : N b = V^2 := by
    have h := trace_norm hv hz he
    rw [hb, N_mul, hna] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have hba : IsCoprime b a := by
    rw [isCoprime_comm, ha.coprime_iff_not_dvd]
    intro h
    have e := N_dvd h
    rw [hna,hnb] at e
    exact hv.not_two_dvd_nat (Nat.prime_two.dvd_of_dvd_pow e)
  have hb2 : IsCoprime b 2 :=
    (hba.pow_right (n := 5)).of_isCoprime_of_dvd_right h2.symm.dvd
  let H := 5*z^2 + (t^3-5*z*t)*t
  have prod : b*(a*H) = 2*v^2 := by
    rw [← mul_assoc, mul_comm b a, ← hb]
    unfold H v z; unfold TraceEq at he
    linear_combination he
  obtain ⟨c,eq⟩ := hb2.dvd_of_dvd_mul_left (show b ∣ 2*v^2 from ⟨_,prod.symm⟩)
  have cd : c ∣ a*H := by
    have hb0 : b ≠ 0 := by
      intro hb0
      have : N b = 0 := by rw [hb0, N]; simp
      have hv0 : V ≠ 0 := by rintro rfl; simp at hv
      exact hv0 (by rw [hnb] at this; simpa using this)
    refine ⟨2,?_⟩
    apply mul_left_cancel₀ hb0
    rw [prod, eq]; ring
  have hb5 : IsCoprime b 5 := by
    have h : IsCoprime v 5 := by
      simpa [v] using coprime_cast (R := 𝓞 (K i)) (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm
    exact (h.pow_left (m := 2)).of_isCoprime_of_dvd_left ⟨_,eq⟩
  have hbz : IsCoprime b z :=
    ((coprime_cast (R := 𝓞 (K i)) hc).pow_left (m := 2)).of_isCoprime_of_dvd_left ⟨_,eq⟩
  have hH : IsCoprime b H := by
    unfold H
    rw [hb, ← mul_assoc _ a b]
    exact (hb5.mul_right hbz.pow_right).add_mul_right_right _
  have hbc := (hba.mul_right hH).of_isCoprime_of_dvd_right cd
  obtain ⟨d,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hbc eq.symm
  obtain ⟨w,hw⟩ := h2
  obtain ⟨m,⟨e,he'⟩,_⟩ := unit_classes i (w*u)
  refine ⟨m,e.val*a^3*d,?_⟩
  have he'' := congrArg Units.val he'
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at he''
  rw [← hw, hb, ← hu]
  linear_combination a^6*d^2*he''

end Beal.Quintic

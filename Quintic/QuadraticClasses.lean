module
public import Quintic.Quadratic

/-! Bounding the exponent of the imaginary quadratic class groups suffices. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Quadratic
open NumberField Case Ideal
open scoped nonZeroDivisors

variable {i : Case}

private theorem principal_of_dvd (I : Ideal (𝓞 (E i))) (x : 𝓞 (E i))
    (hd : I ∣ span {x}) (hp : 0 < N x) (hle : N x ≤ I.absNorm) :
    Submodule.IsPrincipal I := by
  obtain ⟨J,hJ⟩ := hd
  unfold N at hp hle
  rw [hJ,map_mul] at hp hle
  have h := Nat.le_of_dvd hp (dvd_mul_right I.absNorm J.absNorm)
  have ha := Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le hp hle)
    ((le_antisymm hle h).trans (Nat.mul_one _).symm)
  rw [Ideal.absNorm_eq_one_iff.mp ha, Ideal.mul_top] at hJ
  exact ⟨_, hJ.symm⟩

private theorem split (P : Ideal (𝓞 (E i))) (hP : Prime P) (q : ℕ) (hq : 0 < q)
    (hm : (q : 𝓞 (E i)) ∈ P) (hle : q ≤ P.absNorm) (x y : R i) (t : ℕ)
    (hn : x.norm.natAbs = q^j i) (hn' : y.norm.natAbs = q^j i)
    (hxy : x*y = (q : R i)^j i) (hs : x+y = (t : R i)) (hc : q.Coprime t) :
    Submodule.IsPrincipal (P^j i) := by
  let X := equiv i x
  let Y := equiv i y
  have : P.IsPrime := (Ideal.prime_iff_isPrime hP.ne_zero).mp hP
  have hd : P^j i ∣ span {X}*span {Y} := by
    rw [Ideal.span_singleton_mul_span_singleton,show X*Y = (q : 𝓞 (E i))^j i by
      unfold X Y; rw [← map_mul,hxy,map_pow,map_natCast],← Ideal.span_singleton_pow]
    exact pow_dvd_pow_of_dvd (Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem P).mpr hm)) _
  have hx : N X = q^j i := (norm_int i x).trans hn
  have hy : N Y = q^j i := (norm_int i y).trans hn'
  have le : q^j i ≤ absNorm (P^j i) := by rw [map_pow]; exact Nat.pow_le_pow_left hle _
  by_cases hxP : P ∣ span {X}
  · have hyP : ¬P ∣ span {Y} := by
      simp only [Ideal.dvd_iff_le,span_singleton_le_iff_mem] at hxP ⊢
      intro h
      have hh := P.add_mem hxP h
      unfold X Y at hh
      rw [← map_add,hs,map_natCast] at hh
      exact Ideal.IsPrime.notMem_of_isCoprime_of_mem (coprime_cast hc) hm hh
    exact principal_of_dvd _ X (hP.pow_dvd_of_dvd_mul_right _ hyP hd)
      (hx.symm ▸ pow_pos hq _) (hx.trans_le le)
  · exact principal_of_dvd _ Y (hP.pow_dvd_of_dvd_mul_left _ hxP hd)
      (hy.symm ▸ pow_pos hq _) (hy.trans_le le)

private theorem inert (P : Ideal (𝓞 (E p31))) (hP : Prime P)
    (hn : P.absNorm = 3) : False := by
  have h : P.IsPrime := (Ideal.prime_iff_isPrime hP.ne_zero).mp hP
  have hm := h.isMaximal hP.ne_zero
  have : Finite (𝓞 (E p31) ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by omega)
  let _ := Fintype.ofFinite (𝓞 (E p31) ⧸ P)
  let _ := Ideal.Quotient.field P
  let φ := (Ideal.Quotient.mk P).comp (equiv p31).toRingHom
  let x := φ (⟨0,1⟩ : R p31)
  have hx : x^2 - x + 8 = 0 := by
    have hh : (⟨0,1⟩ : R p31)^2 - ⟨0,1⟩ + 8 = 0 := by decide +kernel
    simpa [x,map_ofNat] using congrArg φ hh
  have he := FiniteField.pow_card x
  rw [← Nat.card_eq_fintype_card,← absNorm_eq_natCard,hn] at he
  have h3 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem P)
  rw [hn,map_natCast] at h3
  norm_num at h3
  apply one_ne_zero (α := 𝓞 (E p31) ⧸ P)
  linear_combination 27*h3 - (8-(x-2)*(x+1))*hx - (x-2)*he

theorem small_prime (P : Ideal (𝓞 (E i))) (hP : Prime P) (hn : P.absNorm ≤ bound i) :
    Submodule.IsPrincipal (P^j i) := by
  have h : P.IsPrime := (Ideal.prime_iff_isPrime hP.ne_zero).mp hP
  have hl : 2 ≤ P.absNorm := by
    have h1 : P.absNorm ≠ 1 := fun e => h.ne_top (absNorm_eq_one_iff.mp e)
    have h0 : P.absNorm ≠ 0 := fun e => hP.ne_zero (absNorm_eq_zero_iff.mp e)
    omega
  have hm := Ideal.absNorm_mem P
  cases i <;> rw [bound] at hn <;> interval_cases e : P.absNorm
  · apply split P hP 2 (by decide) hm (by omega) ⟨0,1⟩ ⟨1,-1⟩ 1 <;> decide +kernel
  · exact (inert P hP e).elim
  · apply split P hP 2 (by decide) hm (by omega) ⟨10,1⟩ ⟨11,-1⟩ 21 <;> decide +kernel
  · apply split P hP 3 (by decide) hm (by omega) ⟨45,2⟩ ⟨47,-2⟩ 92 <;> decide +kernel
  · have h2 : ((2 : ℕ) : 𝓞 (E p71)) ∈ P := by
      apply (h.pow_mem_iff_mem 2 (by decide)).mp
      rw [← Nat.cast_pow]; exact hm
    apply split P hP 2 (by decide) h2 (by omega) ⟨10,1⟩ ⟨11,-1⟩ 21 <;> decide +kernel
  · apply split P hP 5 (by decide) hm (by omega) ⟨277,4⟩ ⟨281,-4⟩ 558 <;> decide +kernel

open UniqueFactorizationMonoid

theorem class_exponent (C : ClassGroup (𝓞 (E i))) : C ^ j i = 1 := by
  obtain ⟨I,rfl,hI⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  have hb := small_norm i _ hI
  rw [← map_pow]
  apply (ClassGroup.mk0_eq_one_iff (I^j i).property).mpr
  let S := (Ideal.isPrincipalSubmonoid (𝓞 (E i))).comap (powMonoidHom (j i))
  suffices h : (I : Ideal (𝓞 (E i))) ∈ S from Ideal.mem_isPrincipalSubmonoid_iff.mp h
  rw [← Ideal.prod_normalizedFactors_eq_self (nonZeroDivisors.coe_ne_zero I)]
  apply Submonoid.multiset_prod_mem
  intro P hP
  have hp := ((UniqueFactorizationMonoid.mem_normalizedFactors_iff (nonZeroDivisors.coe_ne_zero I)).mp hP).1
  have hd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
  have hn := (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I)
    (map_dvd Ideal.absNorm hd)).trans hb
  exact Ideal.mem_isPrincipalSubmonoid_iff.mpr (small_prime P hp hn)

theorem no_five_torsion (C : ClassGroup (𝓞 (E i))) (hc : C^5 = 1) : C = 1 := by
  have h := class_exponent C
  cases i
  · rw [j] at h
    calc
      C = C * C^5 := by rw [hc,mul_one]
      _ = (C^3)^2 := by rw [← pow_mul, mul_comm, ← pow_succ]
      _ = 1 := by rw [h,one_pow]
  · rw [j] at h
    calc
      C = C * (C^5)^4 := by rw [hc,one_pow,mul_one]
      _ = (C^7)^3 := by rw [← pow_mul, ← pow_mul, mul_comm, ← pow_succ]
      _ = 1 := by rw [h,one_pow]

end Beal.Quintic.Quadratic

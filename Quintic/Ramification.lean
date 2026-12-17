module
public import Quintic.Class31
public import Quintic.Class71

/-! Principal prime generators above two and five. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic
open NumberField Case Ideal

theorem class_one (i : Case) : classNumber (K i) = 1 := by
  cases i
  · exact classNumber31
  · exact classNumber71

instance (i : Case) : IsPrincipalIdealRing (𝓞 (K i)) :=
  classNumber_eq_one_iff.mp (class_one i)

def N {F : Type*} [Field F] [NumberField F] (a : 𝓞 F) := absNorm (span {a})

theorem N_mul {F : Type*} [Field F] [NumberField F] (a b : 𝓞 F) :
    N (a*b) = N a * N b := by
  rw [N, ← span_singleton_mul_span_singleton, map_mul]; rfl

theorem N_pow {F : Type*} [Field F] [NumberField F] (a : 𝓞 F) (n : ℕ) :
    N (a^n) = N a ^ n := by
  rw [N, ← span_singleton_pow, map_pow]; rfl

theorem N_nat (i : Case) (n : ℕ) : N (n : 𝓞 (K i)) = n ^ 5 := by
  rw [N, absNorm_span_natCast, NumberField.RingOfIntegers.rank, dim]

theorem N_dvd {F : Type*} [Field F] [NumberField F] {a b : 𝓞 F} (h : a ∣ b) :
    N a ∣ N b := by
  obtain ⟨c,rfl⟩ := h
  rw [N_mul]; exact dvd_mul_right _ _

private theorem vec_dvd (i : Case) (v : Vec) (p : ℕ) (h : v.vanishes p) :
    (p : 𝓞 (L i)) ∣ v.atRoot (rootInt i) := by
  simp only [Vec.vanishes, Bool.and_eq_true, beq_iff_eq, ← Int.dvd_iff_emod_eq_zero] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := h
  have cast {n : ℤ} (h : (p : ℤ) ∣ n) : (p : 𝓞 (L i)) ∣ n := by
    simpa using map_dvd (Int.castRingHom (𝓞 (L i))) h
  exact dvd_add (dvd_add (dvd_add (dvd_add (cast ha) (dvd_mul_of_dvd_left (cast hb) _))
    (dvd_mul_of_dvd_left (cast hc) _)) (dvd_mul_of_dvd_left (cast hd) _))
    (dvd_mul_of_dvd_left (cast he) _)

private theorem certify_ramified (i : Case) (p : ℕ) (hp : p.Prime) (v : Vec)
    (hn : norm i v = p) (hdiv : (prodV i [v,v,v,v,v]).vanishes p) :
    ∃ a : 𝓞 (K i), Prime a ∧ Associated (a^5) (p : 𝓞 (K i)) := by
  let a := v.atRoot (rootInt i)
  have ha : N a = p := (norm_eq i v).trans hn
  have hap : Prime a :=
    prime_of_irreducible_absNorm_span (show Irreducible (N a) by rw [ha]; exact hp)
  have hd : (p : 𝓞 (L i)) ∣ a^5 := by
    have he := vec_dvd i _ p hdiv
    simp only [prodV, eval_mulV (rootInt_rel i),
      show Vec.one.atRoot (rootInt i) = 1 by simp [Vec.one, Vec.atRoot]] at he
    convert he using 1
    unfold a; ring
  have h : Associated (a^5) (p : 𝓞 (L i)) := by
    obtain ⟨z,hz⟩ := hd
    have hn' := congrArg N hz
    rw [N_pow, ha, N_mul, N, absNorm_span_natCast, NumberField.RingOfIntegers.rank,
      AdjoinRoot.finrank_eq_natDegree (hm i).ne_zero, Beal.Quintic.hd] at hn'
    have hz' := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 5) (hn'.symm.trans (Nat.mul_one _).symm)
    exact (show Associated (p : 𝓞 (L i)) (a^5) from
      ⟨(Ideal.span_singleton_eq_top.mp (absNorm_eq_one_iff.mp hz')).unit,hz.symm⟩).symm
  let e := RingOfIntegers.mapRingEquiv (changeField i).symm.toRingEquiv
  exact ⟨e a,(MulEquiv.prime_iff e).mpr hap,by simpa using Associated.map e h⟩

theorem two_ramified (i : Case) : ∃ a : 𝓞 (K i), Prime a ∧ Associated (a^5) 2 := by
  change ∃ a : 𝓞 (K i), Prime a ∧ Associated (a^5) ((2 : ℕ) : 𝓞 (K i))
  cases i
  · exact certify_ramified p31 2 (by decide) ⟨0,1,0,0,0⟩ (by decide +kernel) (by decide +kernel)
  · exact certify_ramified p71 2 (by decide) ⟨2,1,0,0,0⟩ (by decide +kernel) (by decide +kernel)

theorem five_ramified (i : Case) : ∃ a : 𝓞 (K i), Prime a ∧ Associated (a^5) 5 := by
  change ∃ a : 𝓞 (K i), Prime a ∧ Associated (a^5) ((5 : ℕ) : 𝓞 (K i))
  cases i
  · exact certify_ramified p31 5 (by decide) ⟨-1,-8,-2,3,1⟩ (by decide +kernel) (by decide +kernel)
  · exact certify_ramified p71 5 (by decide) ⟨551,681,224,7,-3⟩ (by decide +kernel) (by decide +kernel)

end Beal.Quintic

module
public import Quintic.Cover

/-! Test the quartics at the degree-one prime above p. -/
@[expose] public section
namespace Beal.Quintic.Descent
open NumberField Case

section Local
variable {A F : Type*} [CommRing A] [IsDomain A] [Field F]
  {π : A} (φ : A →+* F) (hk : ∀ x, φ x = 0 ↔ π ∣ x)

lemma cancel_sq {x y : A} (hp : Prime π) (h : x^2 = π^2*y) :
    ∃ z, z^2 = y := by
  obtain ⟨z,hz⟩ := hp.dvd_of_dvd_pow (show π ∣ x^2 by rw [h,sq π,mul_assoc]; exact dvd_mul_right _ _)
  rw [hz,mul_pow] at h
  exact ⟨z,mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) h⟩

include hk in
theorem test_unit (hp : Prime π) (h0 : (5 : F) ≠ 0) (h5 : ∃ a : F, a^2 = 5) {dual : Bool} {u v : A}
    (hu : φ u ≠ 0) (hv : φ v ≠ 0) (h : Cover dual u (π*v)) :
    ∃ z : F, z^2 = φ u := by
  obtain ⟨r,s,w,hc,hw⟩ := h
  have hπ : φ π = 0 := (hk _).mpr (dvd_refl _)
  have aux (a y : F) (ha : a ≠ 0) (hy : y^2 = φ u*a^2) : ∃ z : F, z^2 = φ u :=
    ⟨y/a,by rw [div_pow,hy,mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]⟩
  by_cases hr : φ r = 0
  · have hs : φ s ≠ 0 := by
      intro hs; exact hp.not_isUnit (hc.isUnit_of_dvd' ((hk _).mp hr) ((hk _).mp hs))
    obtain ⟨b,hb⟩ := (hk _).mp hr
    have he : w^2 = π^2 * (u*((π*u*b^2)^2 +
        (if dual then 5 else -10)*(π*u*b^2)*(v*s^2)+5*(v*s^2)^2)) := by
      rw [hw,hb]; unfold quartic; ring
    obtain ⟨z,hz⟩ := cancel_sq hp he
    obtain ⟨a,ha⟩ := h5
    have ha0 : a ≠ 0 := by
      intro ha0; rw [ha0,zero_pow (by decide : 2 ≠ 0)] at ha
      exact h0 ha.symm
    apply aux (a*(φ v*φ s^2)) (φ z) (by exact mul_ne_zero ha0 (mul_ne_zero hv (pow_ne_zero _ hs)))
    rw [← map_pow,hz,mul_pow a,ha]
    simp only [map_pow,map_mul,map_add,map_ofNat,hπ,zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  · apply aux (φ u * φ r^2) (φ w) (mul_ne_zero hu (pow_ne_zero _ hr))
    rw [← map_pow,hw]
    simp [quartic,hπ,apply_ite φ]

include hk in
theorem test_div (hp : Prime π) {dual : Bool} {u v : A}
    (hu : φ u ≠ 0) (h : Cover dual (π*u) (π*v)) :
    ∃ z : F, (φ u*z^2)^2 + (if dual then 5 else -10)*(φ u*z^2)*φ v + 5*φ v^2 = 0 := by
  obtain ⟨r,s,w,hc,hw⟩ := h
  have he : w^2 = π^2*(π*quartic dual u v r s) := by rw [hw]; unfold quartic; ring
  obtain ⟨z,hz⟩ := cancel_sq hp he
  obtain ⟨a,ha⟩ := hp.dvd_of_dvd_pow (show π ∣ z^2 from ⟨_,hz⟩)
  rw [ha,mul_pow,sq π,mul_assoc] at hz
  have hf := congrArg φ (mul_left_cancel₀ hp.ne_zero hz)
  have hπ : φ π = 0 := (hk _).mpr (dvd_refl _)
  simp only [quartic,map_mul,hπ,zero_mul,map_add,map_pow,apply_ite φ,map_neg,map_ofNat] at hf
  have hg := (mul_eq_zero.mp hf.symm).resolve_left hu
  have hs : φ s ≠ 0 := by
    intro hs
    have hr : φ r ≠ 0 := fun hr => hp.not_isUnit (hc.isUnit_of_dvd' ((hk _).mp hr) ((hk _).mp hs))
    simp [hs,hu,hr] at hg
  refine ⟨φ r/φ s,?_⟩
  field_simp
  linear_combination hg

end Local

def rootP : Case → ℕ
  | p31 => 16
  | p71 => 15

variable (i : Case)

local instance : Fact (prime i).Prime := ⟨prime_prime i⟩

theorem only_root : ∀ a : Fin (prime i),
    (a.val : ZMod (prime i))^5 = (rel i).atRoot (a.val : ZMod (prime i)) →
    (pVec i).atRoot (a.val : ZMod (prime i)) = 0 → (a.val : ZMod (prime i)) = rootP i := by
  cases i <;> decide +kernel

theorem projection :
    ∃ φ : 𝓞 (L i) →+* ZMod (prime i), φ (rootInt i) = rootP i ∧
      ∀ x, φ x = 0 ↔ (pVec i).atRoot (rootInt i) ∣ x := by
  let P : Ideal (𝓞 (L i)) := Ideal.span {(pVec i).atRoot (rootInt i)}
  have he : P.absNorm = prime i := by
    unfold P; rw [norm_eq]; cases i <;> decide +kernel
  have : Finite (𝓞 (L i) ⧸ P) :=
    (Ideal.absNorm_ne_zero_iff P).mp (he.symm ▸ (prime_prime i).ne_zero)
  let _ := Fintype.ofFinite (𝓞 (L i) ⧸ P)
  have hn : Fintype.card (𝓞 (L i) ⧸ P) = prime i := by
    rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard]; exact he
  let e := (ZMod.ringEquivOfPrime _ (prime_prime i) hn).symm
  let φ := e.toRingHom.comp (Ideal.Quotient.mk P)
  have hk (x) : φ x = 0 ↔ (pVec i).atRoot (rootInt i) ∣ x := by
    change e (Ideal.Quotient.mk P x) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  refine ⟨φ,?_,hk⟩
  have ha := only_root i ⟨(φ (rootInt i)).val,ZMod.val_lt _⟩
  simp only [ZMod.natCast_zmod_val] at ha
  apply ha
  · rw [← map_pow,rootInt_rel,Vec.map_atRoot]
  · rw [← Vec.map_atRoot,hk]

def uVec (m : Fin 32) (e : Bool) : Vec := classVec i m e false

def res (v : Vec) := v.atRoot (rootP i : ZMod (prime i))

def oddOK (dual : Bool) (m : Fin 32) (e f : Bool) : Prop :=
  let u := res i (uVec i m e)
  let v := res i (unitVec i (mask i))
  ∃ z : Fin (prime i),
    let a := (z.val : ZMod (prime i))
    if f then (u*a^2)^2 + (if dual then 5 else -10)*(u*a^2)*v + 5*v^2 = 0
    else a^2 = u

instance (dual : Bool) (m : Fin 32) (e f : Bool) : Decidable (oddOK i dual m e f) := by
  unfold oddOK; dsimp only; infer_instance

theorem unramified_unit : ∀ (m : Fin 32) (e : Bool), res i (uVec i m e) ≠ 0 := by
  cases i <;> decide +kernel

theorem five_square : (5 : ZMod (prime i)) ≠ 0 ∧ ∃ a : ZMod (prime i), a^2 = 5 := by
  cases i
  · exact ⟨by decide,6,by decide⟩
  · exact ⟨by decide,17,by decide⟩

theorem odd_test {dual : Bool} {m : Fin 32} {e f : Bool}
    (hc : Cover dual ((classVec i m e f).atRoot (rootInt i)) ((dVec i).atRoot (rootInt i))) :
    oddOK i dual m e f := by
  let π := (pVec i).atRoot (rootInt i)
  let u := (uVec i m e).atRoot (rootInt i)
  let v := (unitVec i (mask i)).atRoot (rootInt i)
  obtain ⟨φ,hφ,hk⟩ := projection i
  have hp : Prime π := by
    apply Ideal.prime_of_irreducible_absNorm_span
    unfold π; rw [norm_eq]; cases i <;> decide +kernel
  have hu : φ u = res i (uVec i m e) := by unfold u; rw [Vec.map_atRoot,hφ]; rfl
  have hv : φ v = res i (unitVec i (mask i)) := by unfold v; rw [Vec.map_atRoot,hφ]; rfl
  have hn : φ u ≠ 0 := by rw [hu]; exact unramified_unit i m e
  have hn' : φ v ≠ 0 := by
    rw [hv]; cases i <;> decide +kernel
  rw [dVec,eval_mulV (rootInt_rel i)] at hc
  cases f
  · obtain ⟨z,hz⟩ := test_unit φ hk hp (five_square i).1 (five_square i).2 hn hn' hc
    refine ⟨⟨z.val,ZMod.val_lt z⟩,?_⟩
    simpa only [Bool.false_eq_true,ite_false,ZMod.natCast_zmod_val] using hz.trans hu
  · have ht : (classVec i m e true).atRoot (rootInt i) = π*u := by
      simp only [π,u,uVec,classVec,prodV,eval_mulV (rootInt_rel i),
        Bool.false_eq_true,ite_false,ite_true,
        show Vec.one.atRoot (rootInt i) = 1 by simp [Vec.one,Vec.atRoot]]
      ring
    rw [ht] at hc
    obtain ⟨z,hz⟩ := test_div φ hk hp hn hc
    refine ⟨⟨z.val,ZMod.val_lt z⟩,?_⟩
    rw [hu,hv] at hz
    simpa only [ite_true,ZMod.natCast_zmod_val] using hz

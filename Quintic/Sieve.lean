module
public import Quintic.Dyadic

/-! Soundness of the dyadic filter for arbitrary integral traces. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic
open NumberField Ideal

private theorem fifth_dvd_sq {R : Type*} [CommRing R] [IsDomain R] {a b : R}
    (hp : Prime a) (h : a^5 ∣ b^2) : a^3 ∣ b := by
  obtain ⟨d,rfl⟩ := hp.dvd_of_dvd_pow ((dvd_pow_self _ (by decide : 5 ≠ 0)).trans h)
  rw [show a^5 = a^2*a^3 by ring, mul_pow, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at h
  obtain ⟨e,rfl⟩ := hp.dvd_of_dvd_pow ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans h)
  rw [show a^3 = a^2*a by ring, mul_pow, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at h
  obtain ⟨f,rfl⟩ := hp.dvd_of_dvd_pow h
  exact ⟨f, by ring⟩

variable {i : Case} {V Z : ℕ}

private theorem normalized {u t r : 𝓞 (L i)} (hu : IsUnit u) (hs : 2*t = u*r^2) :
    ∃ b : 𝓞 (L i), t = uniformizer i * (dyadicUnit i * u * b^2) := by
  have hr : uniformizer i ^ 5 ∣ r^2 := by
    rw [piRelation]
    apply dvd_trans (show (2 : 𝓞 (L i)) * dyadicUnit i ∣ 2 from by
      simpa using mul_dvd_mul (dvd_refl (2 : 𝓞 (L i))) ((dyadicUnit_isUnit i).dvd : dyadicUnit i ∣ 1))
    apply hu.dvd_mul_left.mp
    rw [← hs]; exact dvd_mul_right _ _
  obtain ⟨b,hb⟩ := fifth_dvd_sq (piPrime i) hr
  refine ⟨b,?_⟩
  apply mul_left_cancel₀ (show (2 : 𝓞 (L i)) ≠ 0 by norm_num)
  rw [hs,hb]
  linear_combination uniformizer i * u * b^2 * piRelation i

def R4 (i : Case) := (𝓞 (L i)) ⧸ Ideal.span {(4 : 𝓞 (L i))}
instance (i : Case) : CommRing (R4 i) := inferInstanceAs
  (CommRing ((𝓞 (L i)) ⧸ Ideal.span {(4 : 𝓞 (L i))}))

def red (i : Case) : 𝓞 (L i) →+* R4 i := Ideal.Quotient.mk _

theorem red_zero (x : 𝓞 (L i)) : red i x = 0 ↔ 4 ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem red_sq {b c : 𝓞 (L i)} (h : 2 ∣ b-c) : red i b ^ 2 = red i c ^ 2 := by
  rw [← map_pow,← map_pow,← sub_eq_zero,← map_sub, red_zero]
  obtain ⟨d,hd⟩ := h
  rw [sub_eq_iff_eq_add.mp hd]
  exact ⟨d^2+d*c,by ring⟩

def testExpr {R : Type*} [CommRing R] (a c u b j : R) :=
  let s := c*u*b^2
  let t := a*s
  c*s^5 - 5*j*t^3 + 10*j^2*t - 1

theorem test_eval (i : Case) (m n : Fin 32) (j : Fin 4) :
    (testVec i m n j).atRoot (rootInt i) =
      testExpr (uniformizer i) (dyadicUnit i) (toSmall i (unitOf i m).val)
        ((bits n).atRoot (rootInt i)) j.val := by
  simp only [testVec, Vec.eval_axpy, Vec.eval_sub, eval_mulV (rootInt_rel i),
    testExpr, change_unit, uniformizer, dyadicUnit, Int.cast_mul, Int.cast_neg,
    Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
    show Vec.one.atRoot (rootInt i) = 1 by simp [Vec.one, Vec.atRoot]]
  ring

theorem dyadic_test {t : 𝓞 (K i)} {m : Fin 32} {r : 𝓞 (K i)} (hv : Odd V)
    (hz : Even Z) (he : TraceEq V Z t) (hs : 2*t = (unitOf i m).val*r^2) :
    ∃ j : Fin 4, Z % 8 = 2*j.val ∧ candidate i m j := by
  obtain ⟨k,hk⟩ := hz
  let j : Fin 4 := ⟨k%4,by omega⟩
  refine ⟨j,by dsimp [j]; omega,?_⟩
  have h := congrArg (toSmall i) hs
  rw [map_mul, map_ofNat, map_mul, map_pow] at h
  obtain ⟨b,hb⟩ := normalized ((unitOf i m).isUnit.map (toSmall i)) h
  obtain ⟨n,hn⟩ := mod_two i b
  apply testMasks i m n j
  apply four_coeff
  rw [test_eval, ← red_zero]
  have he' := congrArg (toSmall i) he
  rw [hk] at he'
  simp only [map_mul,map_pow,map_sub,map_add,map_natCast,map_ofNat,Nat.cast_add] at he'
  rw [hb] at he'
  let a := uniformizer i
  let c := dyadicUnit i
  let u := toSmall i (unitOf i m).val
  let s := c*u*b^2
  have e : testExpr a c u b (k : 𝓞 (L i)) = (V : 𝓞 (L i))^2-1 := by
    apply mul_left_cancel₀ (show (2 : 𝓞 (L i)) ≠ 0 by norm_num)
    unfold testExpr
    change (a*s)^5-5*((k : 𝓞 (L i))+k)*(a*s)^3+5*((k : 𝓞 (L i))+k)^2*(a*s) =
      2*(V : 𝓞 (L i))^2 at he'
    change 2*(c*s^5-5*k*(a*s)^3+10*(k : 𝓞 (L i))^2*(a*s)-1) = _
    have ha : a^5 = 2*c := piRelation i
    linear_combination he' - s^5*ha
  have he0 : red i (testExpr a c u b (k : 𝓞 (L i))) = 0 := by
    rw [e,red_zero]
    obtain ⟨v,hv⟩ := hv
    rw [hv]; push_cast
    exact ⟨(v : 𝓞 (L i))^2+v,by ring⟩
  have hj : red i (k : 𝓞 (L i)) = red i (j.val : 𝓞 (L i)) := by
    rw [← sub_eq_zero, ← map_sub,red_zero]
    refine ⟨↑(k/4),?_⟩
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (show k = 4*(k/4)+j.val by dsimp [j];omega)
  simp only [testExpr, map_add,map_sub,map_mul,map_pow] at he0 ⊢
  rw [hj,red_sq hn] at he0
  exact he0

end Beal.Quintic

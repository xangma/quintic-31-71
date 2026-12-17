module
public import Quintic.Square

/-! Coordinates at two in the small generator. -/
@[expose] public section
namespace Beal.Quintic
open NumberField Case Ideal

def piVec : Case → Vec
  | p31 => ⟨0,1,0,0,0⟩
  | p71 => ⟨2,1,0,0,0⟩

def cVec : Case → Vec
  | p31 => ⟨1,-10,0,5,0⟩
  | p71 => ⟨229,395,240,60,5⟩

def colVec : Case → Fin 4 → Vec
  | p31 => ![⟨3,0,-1,0,0⟩,⟨-1,9,7,-1,-1⟩,⟨31,2,-17,-1,2⟩,⟨1,-8,4,2,-1⟩]
  | p71 => ![⟨-317,-428,-148,-5,2⟩,⟨5,1,0,0,0⟩,
    ⟨-138013,-169843,-55532,-1704,743⟩,⟨-11543,-13903,-4493,-135,60⟩]

def bits (n : Fin 32) : Vec :=
  ⟨n.val%2,n.val/2%2,n.val/4%2,n.val/8%2,n.val/16%2⟩

def unitVec (i : Case) (m : Fin 32) : Vec :=
  prodV i [if m.val.testBit 0 then ⟨-1,0,0,0,0⟩ else Vec.one,
    if m.val.testBit 1 then colVec i 0 else Vec.one,
    if m.val.testBit 2 then colVec i 1 else Vec.one,
    if m.val.testBit 3 then colVec i 2 else Vec.one,
    if m.val.testBit 4 then colVec i 3 else Vec.one]

variable (i : Case)
noncomputable section
def toSmall := RingOfIntegers.mapRingEquiv (changeField i).toRingEquiv
def uniformizer := (piVec i).atRoot (rootInt i)
def dyadicUnit := (cVec i).atRoot (rootInt i)

theorem piNorm : N (uniformizer i) = 2 := by
  rw [N, uniformizer, norm_eq]; cases i <;> decide +kernel

theorem piPrime : Prime (uniformizer i) :=
  prime_of_irreducible_absNorm_span
    (show Irreducible (N (uniformizer i)) by rw [piNorm]; exact Nat.prime_two)

theorem piRelation : uniformizer i ^ 5 = 2*dyadicUnit i := by
  have h := rootInt_rel i
  cases i <;> simp [uniformizer, dyadicUnit, piVec, cVec, Vec.atRoot, rel] at h ⊢ <;>
    linear_combination h

theorem dyadicUnit_isUnit : IsUnit (dyadicUnit i) := by
  rw [← Ideal.span_singleton_eq_top, ← Ideal.absNorm_eq_one_iff, dyadicUnit, norm_eq]
  cases i <;> decide +kernel

theorem change_xi : changeField i (xi i) = original i := by
  exact AdjoinRoot.liftAlgHom_root (g i) (Algebra.ofId ℚ (L i)) (original i) (by
    change Polynomial.aeval (original i) (g i) = 0
    rw [g, Polynomial.aeval_map_algebraMap, original_rel])

private theorem vector_column (j : Fin 4) :
    (denom i : L i)*(colVec i j).atRoot (α i) = column i j (original i) := by
  have h := root_rel i
  cases i <;> fin_cases j <;>
    simp [denom, colVec, Vec.atRoot, column, original, rel] at h ⊢
  all_goals grind only

theorem change_base (j : Fin 4) :
    toSmall i (baseUnit i j).val = (colVec i j).atRoot (rootInt i) := by
  have h := congrArg (toSmall i) (base_spec i j)
  change (toSmall i).toRingHom ((denom i : 𝓞 (K i))*(baseUnit i j).val) = (toSmall i).toRingHom (column i j (theta i)) at h
  rw [map_mul, map_natCast, column_map] at h
  apply IsFractionRing.injective (𝓞 (L i)) (L i)
  apply mul_left_cancel₀ (show (denom i : L i) ≠ 0 by cases i <;> norm_num [denom])
  rw [Vec.map_atRoot]
  have hh := congrArg (algebraMap (𝓞 (L i)) (L i)) h
  rw [map_mul, map_natCast, column_map] at hh
  erw [hh, show algebraMap (𝓞 (L i)) (L i) ((toSmall i).toRingHom (theta i)) = original i from change_xi i]
  exact (vector_column i j).symm

theorem change_unit (m : Fin 32) :
    toSmall i (unitOf i m).val = (unitVec i m).atRoot (rootInt i) := by
  have iteVec (b : Bool) (u v : Vec) :
      (if b then u else v).atRoot (rootInt i) =
        if b then u.atRoot (rootInt i) else v.atRoot (rootInt i) := by cases b <;> rfl
  simp only [unitOf, select, unitVec, prodV, eval_mulV (rootInt_rel i),
    Units.val_mul, map_mul, iteVec, mul_assoc, apply_ite Units.val, apply_ite (toSmall i),
    change_base, Units.val_one, map_one,
    show Vec.one.atRoot (rootInt i) = 1 by simp [Vec.atRoot, Vec.one],
    show Vec.atRoot ⟨-1,0,0,0,0⟩ (rootInt i) = -1 by simp [Vec.atRoot],
    mul_one, Units.val_neg, map_neg]

def Vec.half (v : Vec) : Vec := ⟨v.a/2,v.b/2,v.c/2,v.d/2,v.e/2⟩
def Vec.par (v : Vec) : Vec := ⟨v.a%2,v.b%2,v.c%2,v.d%2,v.e%2⟩

theorem Vec.par_eval (v : Vec) {R : Type*} [CommRing R] (x : R) :
    v.par.atRoot x = v.atRoot x - 2*v.half.atRoot x := by
  simp only [Vec.atRoot, Vec.par, Vec.half, Int.emod_def, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  ring

theorem N_two : N (2 : 𝓞 (L i)) = 32 := by
  have h : N ((2:ℕ) : 𝓞 (L i)) = 32 := by
    rw [N, absNorm_span_natCast, NumberField.RingOfIntegers.rank,
      AdjoinRoot.finrank_eq_natDegree (hm i).ne_zero, hd]
    rfl
  simpa using h

private theorem bit_test : ∀ a b c d e : Fin 2,
    32 ∣ norm i ⟨a,b,c,d,e⟩ → (⟨a,b,c,d,e⟩ : Vec) = ⟨0,0,0,0,0⟩ := by
  cases i <;> decide +kernel

theorem two_coeff (v : Vec) (h : (2 : 𝓞 (L i)) ∣ v.atRoot (rootInt i)) :
    v.par = ⟨0,0,0,0,0⟩ := by
  have hv : (2 : 𝓞 (L i)) ∣ v.par.atRoot (rootInt i) := by
    rw [Vec.par_eval]; exact dvd_sub h (dvd_mul_right _ _)
  have hN := N_dvd hv
  rw [N_two, N, norm_eq] at hN
  let r (n : ℤ) : Fin 2 := ⟨(n%2).toNat,by omega⟩
  have hr (n : ℤ) : ((r n : ℕ) : ℤ) = n%2 := by unfold r; simp; omega
  have ht := bit_test i (r v.a) (r v.b) (r v.c) (r v.d) (r v.e)
  simp only [hr] at ht
  exact ht hN

theorem four_coeff (v : Vec) (h : (4 : 𝓞 (L i)) ∣ v.atRoot (rootInt i)) :
    v.vanishes 4 := by
  have hv := two_coeff i v (dvd_trans (⟨2,by norm_num⟩ : (2 : 𝓞 (L i)) ∣ 4) h)
  have he := v.par_eval (rootInt i)
  rw [hv,show Vec.atRoot ⟨0,0,0,0,0⟩ (rootInt i) = 0 by simp [Vec.atRoot],
    eq_comm,sub_eq_zero] at he
  rw [he,show (4 : 𝓞 (L i)) = 2*2 by norm_num, mul_dvd_mul_iff_left (by norm_num)] at h
  have h' := two_coeff i v.half h
  simp only [Vec.par,Vec.half,Vec.mk.injEq] at hv h'
  simp only [Vec.vanishes, Bool.and_eq_true, beq_iff_eq]
  norm_num; omega

private theorem separates :
    ∀ n m : Fin 32, ((bits n).sub (bits m)).par = ⟨0,0,0,0,0⟩ → n = m := by
  decide +kernel
theorem mod_two (r : 𝓞 (L i)) :
    ∃ n : Fin 32, (2 : 𝓞 (L i)) ∣ r - (bits n).atRoot (rootInt i) := by
  let I := Ideal.span {(2 : 𝓞 (L i))}
  let φ : Fin 32 → 𝓞 (L i) ⧸ I := fun n => Ideal.Quotient.mk I ((bits n).atRoot (rootInt i))
  have hn := N_two i
  have cnt : Nat.card (𝓞 (L i) ⧸ I) = 32 := by rw [← absNorm_eq_natCard]; exact hn
  have : Finite (𝓞 (L i) ⧸ I) := Nat.finite_of_card_ne_zero (by rw [cnt]; decide)
  have bij : Function.Bijective φ := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨?_,by rw [cnt,Nat.card_fin]⟩
    intro n m he
    have hdiv : (2 : 𝓞 (L i)) ∣ ((bits n).sub (bits m)).atRoot (rootInt i) := by
      rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, Vec.eval_sub,
        map_sub, sub_eq_zero]
      exact he
    exact separates n m (two_coeff i _ hdiv)
  obtain ⟨n,hn'⟩ := bij.2 (Ideal.Quotient.mk I r)
  refine ⟨n,?_⟩
  rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  exact hn'.symm

end
end Beal.Quintic

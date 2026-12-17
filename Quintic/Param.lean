module
public import Quintic.Forms
public import Quintic.Curves

/-! From the oriented rational parametrisation to the actual trace curve.
A and B denote the unscaled A₁ and B₁ in the paper. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic
open NumberField Case

def re : Case → ℚ
  | p31 => 97/128
  | p71 => -2761495/4194304

def im : Case → ℚ
  | p31 => -15/128
  | p71 => 374661/4194304

def realPart {R : Type*} [CommRing R] (p A B : R) :=
  A^5-10*p*A^3*B^2+5*p^2*A*B^4

def imagPart {R : Type*} [CommRing R] (p A B : R) :=
  5*A^4*B-10*p*A^2*B^3+p^2*B^5

variable (i : Case)

def ell := (changeField i).symm (left i)
def mu := (changeField i).symm (right i)
def tr (A B : ℚ) := ell i * (A : K i) + mu i * (B : K i)

set_option maxHeartbeats 1600000 in
theorem rotation_data :
    (prime i : L i)*left i^2 + right i^2 = 4*prime i ∧
    left i^5 - 5*left i^3 + 5*left i = 2*re i ∧
    right i*(left i^4-3*left i^2+1) = -2*prime i*(im i : L i) := by
  have h := root_rel i
  cases i <;> norm_num [prime, re, im, left, right, leftVec, rightVec, scale, Vec.atRoot, rel] at h ⊢
  all_goals grind only

theorem rotation_eq : (prime i : K i)*ell i^2 + mu i^2 = 4*prime i := by
  simpa [ell,mu,map_ofNat] using congrArg (changeField i).symm (rotation_data i).1

private theorem dickson {F : Type*} [Field F] (p l m A B : F)
    (h : p*l^2+m^2 = 4*p) :
    (l*A+m*B)^5-5*(A^2+p*B^2)*(l*A+m*B)^3+5*(A^2+p*B^2)^2*(l*A+m*B) =
      (l^5-5*l^3+5*l)*realPart p A B + m*(l^4-3*l^2+1)*imagPart p A B := by
  unfold realPart imagPart
  linear_combination (10*A^3*B^2*l^3 - 15*A^3*B^2*l + 10*A^2*B^3*l^2*m - 5*A^2*B^3*m - 5*A*B^4*l^3*p + 5*A*B^4*l*m^2 + 5*A*B^4*l*p - B^5*l^2*m*p + B^5*m^3 - B^5*m*p)*h

def RealEq (A B : ℚ) (V : ℕ) : Prop :=
  re i * realPart (prime i : ℚ) A B - prime i * im i * imagPart (prime i : ℚ) A B = (V : ℚ)^2

theorem trace_eq {A B : ℚ} {V Z : ℕ} (he : RealEq i A B V)
    (hn : A^2+prime i*B^2 = (Z : ℚ)) : TraceEq V Z (tr i A B) := by
  unfold RealEq realPart imagPart at he
  have h1 := congrArg (algebraMap ℚ (K i)) he
  have h2 := congrArg (algebraMap ℚ (K i)) hn
  have h3 := congrArg (changeField i).symm (rotation_data i).2.1
  have h4 := congrArg (changeField i).symm (rotation_data i).2.2
  simp [map_ofNat] at h1 h2 h3 h4
  unfold TraceEq tr
  rw [← h2,dickson _ _ _ _ _ (rotation_eq i),ell,mu,h3,h4]
  unfold realPart imagPart
  linear_combination 2*h1

theorem tr_ne {A B : ℚ} {V Z : ℕ} (hv : 0 < V) (he : TraceEq V Z (tr i A B)) :
    tr i A B ≠ 0 := by
  intro h
  unfold TraceEq at he
  rw [h] at he
  simp [hv.ne'] at he

theorem unit_sieve {A B : ℚ} {V Z : ℕ} (hv : Odd V) (hz : Even Z) (hc : V.Coprime Z)
    (he : TraceEq V Z (tr i A B)) :
    Z % 8 = 2 ∧ ∃ r : K i, 2*tr i A B = twist i * r^2 := by
  let t : 𝓞 (K i) := ⟨_, trace_integral he⟩
  have he' : TraceEq V Z t := by
    unfold TraceEq
    apply IsFractionRing.injective (𝓞 (K i)) (K i)
    simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,map_natCast]
    exact he
  obtain ⟨m,r,hs⟩ := square_class hv hz hc he'
  obtain ⟨j,hj,hd⟩ := dyadic_test hv hz he' hs
  have h : 2*tr i A B = ((unitOf i m).val : K i) * (r : K i)^2 := by
    have h := congrArg (algebraMap (𝓞 (K i)) (K i)) hs
    rw [map_mul,map_ofNat,map_mul,map_pow] at h
    exact h
  have hr : (r : K i) ≠ 0 := by
    intro hr
    have hv' : 0 < V := by obtain ⟨k,hk⟩ := hv; omega
    rw [hr] at h
    simp [tr_ne i hv' he] at h
  have hu : changeField i ((unitOf i m).val : K i) = (unitVec i m).atRoot (α i) := by
    have hu := congrArg (algebraMap (𝓞 (L i)) (L i)) (change_unit i m)
    rw [Vec.map_atRoot] at hu
    exact hu
  have h' := congrArg (changeField i) h
  simp only [tr,ell,mu,map_add,map_mul,map_ofNat,map_ratCast,map_pow,
    AlgEquiv.apply_symm_apply,hu] at h'
  obtain ⟨hm,rfl⟩ := select_unit i A B _ ((map_ne_zero (changeField i)).mpr hr) m j hd h'
  have hmask : m = mask i := by cases i <;> exact hm
  subst m
  exact ⟨hj,_,h⟩

def abscissa (z : ℚ) : K i :=
  5 * twist i * ((mu i - prime i * ell i * z) / (ell i + mu i * z))^2

theorem param_point {A B : ℚ} {V Z : ℕ} (hv : Odd V) (hz : Even Z) (hc : V.Coprime Z)
    (ha : A ≠ 0) (he : RealEq i A B V) (hn : A^2+prime i*B^2 = (Z : ℚ)) :
    Z % 8 = 2 ∧ ell i + mu i * ((B/A : ℚ) : K i) ≠ 0 ∧
    ∃ y, (curve i false).Nonsingular (abscissa i (B/A)) y := by
  have hv' : 0 < V := by obtain ⟨k,hk⟩ := hv; omega
  have ht := trace_eq i he hn
  have ht' := tr_ne i hv' ht
  obtain ⟨hz',r,hr⟩ := unit_sieve i hv hz hc ht
  have hn' : (A : K i)^2 + prime i*(B : K i)^2 = (Z : K i) := by exact_mod_cast hn
  have ha' : (A : K i) ≠ 0 := by exact_mod_cast ha
  have den : ell i + mu i * ((B/A : ℚ) : K i) = tr i A B / A := by
    rw [Rat.cast_div]; unfold tr; field_simp
  refine ⟨hz',by rw [den]; exact div_ne_zero ht' ha',?_⟩
  · unfold abscissa
    rw [den, show mu i - prime i*ell i*((B/A : ℚ) : K i) =
      (mu i * A - prime i*ell i*B) / A by rw [Rat.cast_div]; field_simp,
      div_div_div_cancel_right₀ ha']
    exact descent_point i (V := (V : K i)) (rotation_eq i) ht' hr (by rw [hn']; exact ht)

end Beal.Quintic

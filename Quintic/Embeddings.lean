module
public import Quintic.Hensel

/-! The three trace embeddings. Parametrize the fifth root of λ
by (1+st)/(1-st), so both Hensel lifts take place over ℤp. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Local
open Case

section Ring
variable {R : Type*} [CommRing R]

lemma fifth_param (p a s t : R) (hs : s^2 = -p)
    (ht : a*(5*t-10*p*t^3+p^2*t^5) - (1-10*p*t^2+5*p^2*t^4) = 0) :
    (a-s)*(1+s*t)^5 = (a+s)*(1-s*t)^5 := by
  linear_combination 2*s*ht +
    2*s*(10*a*t^3-10*t^2+(a*t^5-5*t^4)*(s^2-p))*hs

lemma dickson (d b c : R) (h : b*c = 1) :
    (d*(b+c))^5-5*d^2*(d*(b+c))^3+5*d^4*(d*(b+c)) = d^5*(b^5+c^5) := by
  linear_combination 5*d^5*(b+c)*(b^2+b*c+c^2-1)*h

end Ring

variable (i : Case)

instance : IsDomain (O i) := Function.Injective.isDomain (incl i) (inj i)

abbrev C : Log.Zp i →+* O i := algebraMap _ _
def t := (get_t i).choose
def ζ := (get_zeta i).choose

theorem zeta_pow : ζ i ^ 5 = 1 := by
  unfold ζ
  have hz := (get_zeta i).choose_spec.1
  simpa only [unityPoly,map_sub,map_pow,Polynomial.aeval_X,map_one,sub_eq_zero] using hz

theorem t_eq : (coeff i : O i)*(5*C i (t i)-10*prime i*C i (t i)^3+
    (prime i : O i)^2*C i (t i)^5) - (1-10*prime i*C i (t i)^2+
      5*(prime i : O i)^2*C i (t i)^4) = 0 := by
  have he : Polynomial.aeval (C i (t i)) (liftPoly i) = 0 := by
    refine (Polynomial.aeval_algHom_apply (C i).toIntAlgHom (t i) (liftPoly i)).trans ?_
    exact (congrArg (C i) (get_t i).choose_spec.1).trans (map_zero _)
  simp only [liftPoly,map_add,map_sub,map_mul,map_pow,
    Polynomial.aeval_X,map_ofNat,map_one,map_natCast] at he
  exact he

def V := 1+(prime i : O i)*(C i (t i))^2
def v := (unitsV i).unit⁻¹
where
  unitsV (i : Case) : IsUnit (V i) := by
    rw [unit_iff]; simp [V]

def U := 1+s i*C i (t i)
def U' := 1-s i*C i (t i)

theorem mult : U i*U' i = V i := by
  unfold U U' V; linear_combination -(C i (t i))^2*s_sq i
theorem invV : V i*(v i : O i) = 1 := (v.unitsV i).unit.mul_inv

def β := U i^2*(v i : O i)
def γ := U' i^2*(v i : O i)

theorem uv : β i * U' i = U i := by
  calc
    _ = U i * ((U i*U' i)*(v i : O i)) := by unfold β; ring
    _ = _ := by rw [mult,invV,mul_one]

theorem vu : γ i * U i = U' i := by
  calc
    _ = U' i * ((U i*U' i)*(v i : O i)) := by unfold γ; ring
    _ = _ := by rw [mult,invV,mul_one]

theorem pair : β i * γ i = 1 := by
  calc
    _ = ((U i*U' i)*(v i : O i))^2 := by unfold β γ; ring
    _ = _ := by rw [mult,invV,one_pow]

theorem fifth :
    ((coeff i : O i)-s i)*β i^5 = coeff i+s i ∧
    ((coeff i : O i)+s i)*γ i^5 = coeff i-s i := by
  have hn : U i*U' i ≠ 0 := by rw [mult]; exact (v.unitsV i).ne_zero
  have he := fifth_param _ _ _ _ (s_sq i) (t_eq i)
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 5 (right_ne_zero_of_mul hn))
    rw [mul_assoc,← mul_pow,uv]
    exact he
  · apply mul_right_cancel₀ (pow_ne_zero 5 (left_ne_zero_of_mul hn))
    rw [mul_assoc,← mul_pow,vu]
    exact he.symm

def root (j : Fin 3) : O i :=
  factor i*(β i*C i (ζ i)^j.val + γ i*(C i (ζ i)^4)^j.val)

theorem trace_eq (j : Fin 3) :
    Polynomial.aeval (root i j) (poly i) = 0 := by
  have hz : C i (ζ i)^5 = 1 := by rw [← map_pow,zeta_pow,map_one]
  have hb : (β i*C i (ζ i)^j.val)*(γ i*(C i (ζ i)^4)^j.val) = 1 := by
    rw [mul_mul_mul_comm,pair,one_mul,← mul_pow,← pow_succ',hz,one_pow]
  have hd := dickson (factor i : O i) _ _ hb
  change (root i j)^5-5*(factor i : O i)^2*root i j^3+5*(factor i : O i)^4*root i j = _ at hd
  rw [mul_pow (β i),mul_pow (γ i),pow_right_comm (C i (ζ i)) j.val 5,
    pow_right_comm (C i (ζ i)^4) j.val 5,pow_right_comm (C i (ζ i)) 4 5,hz,
    one_pow,one_pow,one_pow,mul_one,mul_one] at hd
  obtain ⟨he,hf⟩ := fifth i
  have hg := s_sq i
  cases i <;> simp only [poly,map_add,map_sub,map_pow,map_mul,map_ofNat,Polynomial.aeval_X] <;>
    norm_num [coeff,factor,prime] at he hf hg hd ⊢
  · linear_combination hd + (1+s p31)*he + (1-s p31)*hf + (β p31^5+γ p31^5+2)*hg
  · linear_combination hd + 2*(21+s p71)*he + 2*(21-s p71)*hf + 2*(β p71^5+γ p71^5+2)*hg

def embed (j : Fin 3) : K i →+* F i :=
  AdjoinRoot.lift (algebraMap ℚ _) (incl i (root i j)) (by
    rw [g,Polynomial.eval₂_map,RingHom.ext_int ((algebraMap ℚ (F i)).comp
      (algebraMap ℤ ℚ)) (algebraMap ℤ (F i)),← Polynomial.aeval_def]
    exact (Polynomial.aeval_algHom_apply (incl i).toIntAlgHom (root i j) _).trans
      (by rw [trace_eq,map_zero]))

theorem embed_xi (j : Fin 3) : embed i j (xi i) = incl i (root i j) :=
  AdjoinRoot.lift_root _

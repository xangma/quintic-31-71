module
public import Quintic.Image
public import EllipticCurves.SelmerGroup

/-! Compare the abscissa maps with Stoll's full 2-descent.
In the cubic algebra the idempotent e picks out the root zero. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Descent
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical

variable (i : Case)
abbrev W := curve i false
instance : (W i).IsCharNeTwoNF := ⟨rfl,rfl⟩

theorem no_five (z : K i) : z^2 ≠ 5 := by
  intro hz
  have he := congrArg (Algebra.norm ℚ) hz
  rw [map_pow,show (5 : K i) = ↑(5 : ℕ) from rfl, Algebra.norm_natCast,dim] at he
  have hn : ¬IsSquare ((5 : ℚ)^5) := by rw [Rat.isSquare_iff]; norm_num
  exact hn ((isSquare_iff_exists_sq _).mpr ⟨_,he.symm⟩)

theorem B_nonsq : sc (B i) ≠ 1 := by
  intro h
  rw [sc_unit (B_ne i),Units.modPow.unit_eq_one_iff] at h
  obtain ⟨z,hz⟩ := h
  apply no_five i (z/D i)
  rw [div_pow,hz,B,mul_div_cancel_right₀ _ (pow_ne_zero _ (D_ne i))]

theorem eval_ne {x : K i} (hx : x ≠ 0) : (W i).f.eval x ≠ 0 := by
  rw [eval_f]
  change x^3 + (-10*D i)*x^2 + 5*D i^2*x+0 ≠ 0
  intro h
  apply no_five i ((x-5*D i)/(2*D i))
  have hd := D_ne i
  field_simp
  apply mul_left_cancel₀ hx
  linear_combination h

abbrev A := (W i).A
abbrev ι : K i →+* A i := AdjoinRoot.of (W i).f
def T : A i := AdjoinRoot.root _
def q : A i := T i^2 - 10*ι i (D i)*T i + ι i (B i)
def e : A i := q i * ι i (B i)⁻¹

theorem Tq : T i * q i = 0 := by
  have h : AdjoinRoot.mk (W i).f (W i).f = 0 := AdjoinRoot.mk_self
  simp only [f,map_add,map_pow,map_mul,AdjoinRoot.mk_C] at h
  change T i^3+ι i (-10*D i)*T i^2+ι i (B i)*T i+ι i 0 = 0 at h
  rw [map_mul,map_neg,map_ofNat,map_zero] at h
  unfold q; linear_combination h

theorem Te : T i*e i = 0 := by rw [e,← mul_assoc,Tq,zero_mul]

theorem qe : q i * (1-e i) = 0 := by
  have h : q i*e i = ι i (B i)*e i := by
    unfold q
    linear_combination (T i-10*ι i (D i))*Te i
  rw [mul_sub,mul_one,h,e,mul_left_comm,← map_mul,mul_inv_cancel₀ (B_ne i),map_one,mul_one,
    sub_self]

theorem ee : e i * (1-e i) = 0 := by
  calc
    _ = q i * (1-e i) * ι i (B i)⁻¹ := by unfold e; ring
    _ = 0 := by rw [qe,zero_mul]

def glue (u v : A i) := e i*u + (1-e i)*v
theorem glue_mul (u v w z : A i) :
    glue i u v * glue i w z = glue i (u*w) (v*z) := by
  unfold glue
  linear_combination -(u-v)*(w-z)*ee i

theorem glue_sq (u v : A i) : glue i u v ^ 2 = glue i (u^2) (v^2) := by
  simp only [sq,glue_mul]

def J (t : K i) := glue i 1 (ι i t)
theorem J_mul (t u : K i) : J i (t*u) = J i t * J i u := by
  rw [J,J,J,glue_mul,map_mul,one_mul]

theorem J_one : J i 1 = 1 := by unfold J glue; rw [map_one]; ring

theorem J_unit {t : K i} (ht : t ≠ 0) : IsUnit (J i t) :=
  IsUnit.of_mul_eq_one (J i t⁻¹) (by rw [← J_mul,mul_inv_cancel₀ ht,J_one])

theorem J_B : ∃ z : A i, z^2 = J i (B i) := by
  refine ⟨glue i 1 ((T i-5*ι i (D i))*ι i (2:K i)⁻¹),?_⟩
  have h2 : 2 * ι i (2:K i)⁻¹ = 1 := by rw [← map_ofNat (ι i) (n := 2),← map_mul,
    mul_inv_cancel₀ (by norm_num),map_one]
  have hq := qe i
  rw [q,B,map_mul,map_ofNat,map_pow] at hq
  rw [glue_sq,J,one_pow,B,map_mul,map_ofNat,map_pow]
  unfold glue
  linear_combination (ι i (2:K i)⁻¹)^2 * hq +
    5*(ι i (D i))^2*(1-e i)*(2*ι i (2:K i)⁻¹+1)*h2

def tag (t : K i) (ht : t ≠ 0) : (W i).M := QuotientGroup.mk (J_unit i ht).unit

theorem tag_one : tag i 1 one_ne_zero = 1 := by
  rw [tag,Units.modPow.unit_eq_one_iff,J_one]; exact ⟨1,one_pow _⟩

theorem tag_mul {t u : K i} (ht : t ≠ 0) (hu : u ≠ 0) :
    tag i (t*u) (mul_ne_zero ht hu) = tag i t ht * tag i u hu := by
  unfold tag; rw [← QuotientGroup.mk_mul]; congr 1; exact Units.ext (J_mul i t u)

theorem tag_B : tag i (B i) (B_ne i) = 1 := by
  rw [tag,Units.modPow.unit_eq_one_iff]; exact J_B i

theorem tag_eq {t u : K i} (ht : t ≠ 0) (hu : u ≠ 0) (he : sc t = sc u) :
    tag i t ht = tag i u hu := by
  obtain ⟨z,rfl⟩ := (sc_eq ht hu).mp he
  have hn : z ≠ 0 := by intro h; rw [h,zero_pow (by decide : 2 ≠ 0),mul_zero] at hu; contradiction
  revert hu; rw [sq]; intro hu
  rw [tag_mul i ht (mul_ne_zero hn hn),tag_mul i hn hn,M.mul_self,mul_one]

lemma glue_point {x t r : K i} (hr : x = r^2)
    (he : 4*t*x = (2*t+5*D i)^2-5*D i^2) :
    ∃ z : A i, z^2 = J i t * AdjoinRoot.mk (W i).f (C x-X) := by
  let u := ι i (2:K i)⁻¹
  have h2 : 2*u = 1 := by unfold u; rw [← map_ofNat (ι i) (n := 2),← map_mul,
    mul_inv_cancel₀ (by norm_num),map_one]
  have hq := qe i
  rw [q,B,map_mul,map_ofNat,map_pow] at hq
  have hs := congrArg (ι i) he
  simp only [map_pow,map_mul,map_add,map_sub,map_ofNat] at hs
  refine ⟨glue i (ι i r) ((2*ι i t+5*ι i (D i)-T i)*u),?_⟩
  rw [glue_sq,J,map_sub,AdjoinRoot.mk_C]
  change glue i _ _ = _ * (ι i x - T i)
  rw [← map_pow,← hr]
  unfold glue
  linear_combination u^2*hq - u^2*(1-e i)*hs +
    (2*u+1)*(1-e i)*(ι i t)*(ι i x-T i)*h2 + Te i

theorem μ_tag {x y t r : K i} (h : (W i).Nonsingular x y) (hx : x ≠ 0)
    (ht : t ≠ 0) (hr : x = r^2) (he : 4*t*x = (2*t+5*D i)^2-5*D i^2) :
    (W i).μ₀ (.some x y h) = tag i t ht := by
  apply mul_left_cancel (a := tag i t ht)
  rw [M.mul_self,μ₀_some,μX_of_eval_f_ne_zero (eval_ne i hx),tag,← QuotientGroup.mk_mul,
    ← IsUnit.unit_mul,Units.modPow.unit_eq_one_iff]
  exact glue_point i hr he

def torsion (dual : Bool) : E i dual :=
  .some 0 0 (by
    apply (curve i dual).equation_iff_nonsingular.mp
    rw [equation_iff]; simp [curve])

theorem torsion_sc (dual : Bool) : (χ i dual (torsion i dual)).toMul = sc (B i) := by
  change sc (safe (B i) 0) = _
  simp [safe]

theorem dual_lift {x y r : K i} (h : (W i).Nonsingular x y) (hx : x ≠ 0) (hr : x = r^2) :
    ∃ (t : K i) (ht : t ≠ 0) (P : E i true),
      (χ i true P).toMul = sc t ∧ (W i).μ₀ (.some x y h) = tag i t ht := by
  have he := ((W i).equation_iff x y).mp h.1
  have h₁ : y^2 = x*(x^2-10*D i*x+5*D i^2) := by
    simp only [W,curve,Bool.false_eq_true,ite_false] at he
    linear_combination he
  have hn : r ≠ 0 := by intro h; rw [hr,h,zero_pow (by decide : 2 ≠ 0)] at hx; contradiction
  let t := (x-5*D i+y/r)/2
  have hs : (y/r)^2 = x^2-10*D i*x+5*D i^2 := by
    rw [div_pow,← hr,h₁,mul_div_cancel_left₀ _ hx]
  have ht : t*x = t^2+5*D i*t+5*D i^2 := by
    unfold t
    linear_combination -hs/4
  have ht0 : t ≠ 0 := by
    intro hz
    apply B_ne i
    unfold B
    rw [hz] at ht
    linear_combination -ht
  have hp : (curve i true).Nonsingular t (t*r) := by
    apply (curve i true).equation_iff_nonsingular.mp
    rw [equation_iff]
    simp only [curve,ite_true,mul_pow,← hr]
    linear_combination t*ht
  refine ⟨t,ht0,.some t (t*r) hp,?_,μ_tag i h hx ht0 hr ?_⟩
  · change sc (safe (B i) t) = sc t
    rw [safe,ite_eq_right ht0]
  · linear_combination 4*ht

theorem ker_lift (P : E i false) (h : χ i false P = 0) :
    ∃ (t : K i) (ht : t ≠ 0) (Q : E i true),
      (χ i true Q).toMul = sc t ∧ (W i).μ₀ P = tag i t ht := by
  rcases P with _|⟨x,y,hp⟩
  · exact ⟨1,one_ne_zero,0,rfl,(tag_one i).symm⟩
  change sc (safe (B i) x) = 1 at h
  by_cases hx : x = 0
  · rw [safe,ite_eq_left hx] at h; exact (B_nonsq i h).elim
  rw [safe,ite_eq_right hx,sc_unit hx,Units.modPow.unit_eq_one_iff] at h
  obtain ⟨r,hr⟩ := h
  exact dual_lift i hp hx hr.symm

theorem ker_pair (P : E i false) (h : χ i false P = 0) :
    ∃ (t : Bool → K i) (ht : ∀ b, t b ≠ 0) (Q : Bool → E i true),
      Function.Injective (fun b => χ i true (Q b)) ∧
      ∀ b, (χ i true (Q b)).toMul = sc (t b) ∧ (W i).μ₀ P = tag i (t b) (ht b) := by
  obtain ⟨u,hu,R,hR,he⟩ := ker_lift i P h
  have hd : χ i true (R + torsion i true) ≠ χ i true R := by
    rw [map_add]
    intro h
    have h' : χ i true (torsion i true) = 0 := add_left_cancel (h.trans (add_zero _).symm)
    apply B_nonsq i
    rw [← torsion_sc i true,h']; rfl
  refine ⟨(fun b => if b then u * B i else u),?_,
    (fun b => if b then R+torsion i true else R),?_,?_⟩
  · intro b; cases b
    · exact hu
    · exact mul_ne_zero hu (B_ne i)
  · intro a b; cases a <;> cases b
    · exact fun _ => rfl
    · exact fun h => (hd h.symm).elim
    · exact fun h => (hd h).elim
    · exact fun _ => rfl
  · intro b
    cases b
    · exact ⟨hR,he⟩
    · constructor
      · change (χ i true (R+torsion i true)).toMul = sc (u*B i)
        rw [map_add,sc_mul hu (B_ne i),← hR,← torsion_sc]; rfl
      · change _ = tag i (u*B i) (mul_ne_zero hu (B_ne i))
        rw [tag_mul i hu (B_ne i),tag_B,mul_one]; exact he

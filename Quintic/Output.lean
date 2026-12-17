module
public import Quintic.Input

/-! Recover the unscaled chart parameter and its residue from a
projective multiple, cancelling exactly one factor of s. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Local
open Log Jac QuadraticAlgebra
open scoped Classical

variable (i : Case) (j : Fin 3)
abbrev DSub := ints i (embed i j)
abbrev ρ := proj i (embed i j)

def twistInt : DSub i j := ⟨twist i,u i j,(twist_val i j).symm⟩
theorem twist_proj : ρ i j (twistInt i j) = u i j :=
  inj i ((proj_spec _ _ _).trans (twist_val i j))

def model : Model (prime i) (curve i false) where
  R := DSub i j
  a := -10*twistInt i j
  b := 5*twistInt i j^2
  units := units i _
  a₁ := rfl
  a₂ := by
    change -10*D i = (prime i : K i)*((-10*twistInt i j : DSub i j) : K i)
    rw [show ((-10*twistInt i j : DSub i j) : K i) = -10*twist i by
      change (DSub i j).subtype (-10*twistInt i j) = _; rw [map_mul,map_neg,map_ofNat]; rfl,D]
    ring
  a₃ := rfl
  a₄ := by
    change 5*D i^2 = (prime i : K i)^2*(↑(5*twistInt i j^2 : DSub i j))
    rw [show ((5*twistInt i j^2 : DSub i j) : K i) = 5*twist i^2 by
      change (DSub i j).subtype (5*twistInt i j^2) = _; rw [map_mul,map_ofNat,map_pow]; rfl,D]
    ring
  a₆ := rfl

theorem graph_of_projective {P : Points i} {J : Jac (O i)}
    (h : Valid (scale i j) P (Jac.map (incl i) J))
    (hx : IsUnit J.x) (hy : IsUnit J.y) {w : O i} (hw : s i*w = J.w) :
    ∃ t : DSub i j, (model i j).graph P t ∧ J.y * ρ i j t = -J.x*w := by
  obtain ⟨x,y,h,rfl,he,hf⟩ := h
  change embed i j x*incl i J.w^2 = incl i (s i)^2*incl i J.x at he
  change embed i j y*incl i J.w^3 = incl i (s i)^3*incl i J.y at hf
  have hs := (scale i j).hs
  change incl i (s i) ≠ 0 at hs
  rw [← hw,map_mul,mul_pow,mul_left_comm,mul_right_inj' (by exact pow_ne_zero 2 hs)] at he
  rw [← hw,map_mul,mul_pow,mul_left_comm,mul_right_inj' (by exact pow_ne_zero 3 hs)] at hf
  have hxn := (hx.map (incl i)).ne_zero
  have hyn := (hy.map (incl i)).ne_zero
  have hex := left_ne_zero_of_mul (he ▸ hxn : embed i j x * incl i w^2 ≠ 0)
  have hey := left_ne_zero_of_mul (hf ▸ hyn : embed i j y * incl i w^3 ≠ 0)
  have hn := right_ne_zero_of_mul (hf ▸ hyn : embed i j y * incl i w^3 ≠ 0)
  obtain ⟨v,hv⟩ : J.x ∣ w^2 := hx.dvd
  obtain ⟨t,ht⟩ : J.y ∣ -J.x*w := hy.dvd
  have ev : embed i j x * incl i v = 1 := by
    apply mul_left_cancel₀ hxn
    rw [mul_one,mul_left_comm,← map_mul,← hv,map_pow,he]
  have et : embed i j y * incl i t = -embed i j x := by
    apply mul_left_cancel₀ hn
    rw [← mul_assoc,mul_comm _ (embed i j y),hf,← map_mul,← ht,map_mul,map_neg,← he]; ring
  have hv' : incl i v = embed i j x⁻¹ := by rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right ev
  have ht' : incl i t = embed i j (-x/y) := by
    rw [map_div₀,map_neg,eq_div_iff hey,mul_comm]; exact et
  have h0 : x ≠ 0 := fun hx => hex (by rw [hx,map_zero])
  have h1 : y ≠ 0 := fun hy => hey (by rw [hy,map_zero])
  let T : DSub i j := ⟨-x/y,t,ht'⟩
  refine ⟨T,⟨⟨⟨x⁻¹,v,hv'⟩,T,mul_inv_cancel₀ h0,?_,(model i j).eqn h⟩,rfl⟩,?_⟩
  · exact mul_div_cancel₀ _ h1
  · have hv : ρ i j T = t := inj i ((proj_spec _ _ _).trans ht'.symm)
    rw [hv]; exact ht.symm

theorem chart_row (k : Fin 3) :
    ∃ t : DSub i j, (model i j).graph (Jac.N i j • triple i k) t ∧
      reduce i 2 (ρ i j t) = num i 2 (tDig i j k) := by
  obtain ⟨P,hP,he⟩ := finish_valid i j k
  obtain ⟨⟨hx,hy,_⟩,hw,ht,_⟩ := outputs_ok i j k
  rw [← he] at hx hy hw ht
  have hx' := unit_of_red i (by decide : 0 < 3) (x := P.x) hx
  have hy' := unit_of_red i (by decide : 0 < 3) (x := P.y) hy
  have ew : reduce i 3 P.w = reduce i 3 (s i ^ 1 * val i (wDig i j k)) := by
    rw [map_mul,pow_one,reduce_val,show reduce i 3 (s i) = omega by ext <;> simp [s,reduce]]
    exact hw
  obtain ⟨w,hw',hw''⟩ := solve i (by decide : 2 ≤ 3) (by decide) ew
  rw [pow_one] at hw'
  obtain ⟨t,hg,hv⟩ := graph_of_projective i j hP hx' hy' hw'
  refine ⟨t,hg,?_⟩
  apply (hy'.map (reduce i 2)).mul_left_cancel
  rw [← map_mul,hv,map_mul,map_neg,hw'',reduce_val]
  have e : reduce i 3 (P.y*val i (tDig i j k)) = reduce i 3 (-P.x*val i (wDig i j k)) := by
    simp only [map_mul,map_neg,reduce_val];exact ht
  have e' := lower i (by decide : 2 ≤ 3) e
  simp only [map_mul,map_neg,reduce_val] at e'
  exact e'.symm

def coord (b : Bool) : DSub i j →+ Zp i where
  toFun t := if b then (ρ i j t).im else (ρ i j t).re
  map_zero' := by simp
  map_add' a c := by cases b <;> simp

abbrev H := (model i j).subgroup

def integralLog : H i j →+ O i where
  toFun P := ⟨(model i j).param.log (coord i j false) P,(model i j).param.log (coord i j true) P⟩
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

lemma pow_coord {n : ℕ} {x y : O i}
    (hr : (prime i : Zp i)^n ∣ x.re-y.re) (hi : (prime i : Zp i)^n ∣ x.im-y.im) :
    (prime i : O i)^n ∣ x-y := by
  rw [← reduce_zero,map_sub,sub_eq_zero]
  rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero] at hr hi
  exact QuadraticAlgebra.ext hr hi

theorem log_estimate (P : H i j) {t : DSub i j} (h : (model i j).graph P.val t)
    {k : ℕ} (hk : (prime i : DSub i j)^k ∣ t) :
    (prime i:O i)^(2*k+2) ∣ integralLog i j P -
      series (prime i : O i) (-10*u i j) (5*u i j^2) (ρ i j t) := by
  have e : ρ i j (series (prime i : DSub i j) (-10*twistInt i j) (5*twistInt i j^2) t) =
      series (prime i : O i) (-10*u i j) (5*u i j^2) (ρ i j t) := by
    simp only [series,map_add,map_mul,map_pow,map_ofNat,map_neg,map_natCast,twist_proj]
  rw [← e]
  apply pow_coord
  · exact (model i j).precision (coord i j false) (P := P) h hk
  · exact (model i j).precision (coord i j true) (P := P) h hk

def multiple (k : Fin 3) : H i j :=
  ⟨Jac.N i j • triple i k,(chart_row i j k).choose,(chart_row i j k).choose_spec.1⟩

theorem log_row (k : Fin 3) :
    reduce i 2 (integralLog i j (multiple i j k)) =
    15*(Jac.N i j : R i 2)*num i 2 (getRow j (rows i k)) := by
  obtain ⟨t,h,h'⟩ := chart_row i j k
  have he := log_estimate i j (multiple i j k) h (k := 0) (by simp)
  rw [← reduce_zero,map_sub,sub_eq_zero] at he
  change reduce i 2 _ = reduce i 2 _ at he
  rw [he]
  have hs : ∀ (x y z a : O i), reduce i 2 (series x y z a) =
      series (reduce i 2 x) (reduce i 2 y) (reduce i 2 z) (reduce i 2 a) := by
    intros; simp only [series,map_add,map_mul,map_pow,map_ofNat]
  rw [hs,h',map_natCast,map_mul,map_neg,map_ofNat,map_mul,map_ofNat,map_pow,
    lower_num i (by decide : 2 ≤ 3) (u_red i j)]
  exact (outputs_ok i j k).2.2.2

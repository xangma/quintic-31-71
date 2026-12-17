module
public import Quintic.Branch

/-! Apply the projective chord formula to the signed difference from the reference point. Its
chart parameter is hT. The valuation-dependent precision bound allows division of the
logarithm by h even when h is very small. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Local
open Case Log QuadraticAlgebra
variable (i : Case) (j : Fin 3)

open WeierstrassCurve.Affine Jac
variable {i j} {b : Base i j} {h : O i} {M : Move i j b h} (B : Branch M)

lemma graph_secant {x y : K i} (hy : (curve i false).Nonsingular x y)
    (hx : embed i j x = incl i (5*u i j*M.r^2)) (hn : x ≠ Xp i 0) (h0 : Xp i 0 ≠ 0)
    (ey : embed i j y = incl i (prime i*M.r*B.v)) :
    ∃ t : DSub i j, (model i j).graph (Point.some _ _ hy - triple i 0) t ∧
      ρ i j t = h*B.T := by
  have H := point_on_curve i 0
  rw [triple,sub_eq_add_neg,Point.neg_some]
  let D := h*B.E
  let X := 5*u i j*M.r^2
  let X₀ := 5*u i j*b.r^2
  let Y := prime i*M.r*B.v
  let U := chordX (prime i:O i) (u i j) b.r M.r D
  let V := chordY (prime i:O i) (u i j) b.r M.r D B.v
  have hl : embed i j ((curve i false).slope x (Xp i 0) y
      ((curve i false).negY (Xp i 0) (Yp i 0)))*incl i D = 1 := by
    rw [slope_of_X_ne hn,map_div₀,div_mul_eq_mul_div,div_eq_iff
      ((map_ne_zero_iff _ (embed i j).injective).mpr (sub_ne_zero.mpr hn)),one_mul]
    rw [show (curve i false).negY (Xp i 0) (Yp i 0) = -Yp i 0 by simp [negY,curve],
      sub_neg_eq_add,map_add,ey,b.hy,map_sub,hx,b.hx,← map_add,← map_mul,← map_sub,secant_id M B h0]
  have hv : Valid (scale i j)
      (Point.some _ _ hy + Point.some _ _ ((nonsingular_neg ..).mpr H))
      (Jac.map (incl i) ⟨U,-V,s i*D⟩) := by
    have e : Jac.map (incl i) ⟨U,-V,s i*D⟩ =
        chord (scale i j).a (incl i (s i*D)) 1 (incl i (X*D^2))
          (incl i (X₀*D^2)) (incl i (Y*D^3)) := by
      have ex : U = 1^2-10*u i j*(s i*D)^2-X*D^2-X₀*D^2 := by
        unfold U chordX X X₀; rw [mul_pow (s i),s_sq]; ring
      have ev : -V = 1*(X*D^2-U)-Y*D^3 := by
        unfold V chordY X U Y; ring
      change (⟨incl i U,incl i (-V),incl i (s i*D)⟩ : Jac (F i)) =
        chord (incl i (10*u i j)) _ _ _ _ _
      rw [ev,ex]
      simp only [chord,map_mul,map_pow,map_sub,map_one]
    rw [e]
    apply valid_chord (scale i j) _ _ (fun h => hn h.1)
    · change embed i j _ * incl i (s i*D) = incl i (s i)*1
      rw [map_mul,mul_left_comm,hl]
    · change embed i j x * incl i (s i*D)^2 = incl i (s i)^2 * incl i (X*D^2)
      rw [hx]; simp only [X,map_mul,map_pow]; ring
    · change embed i j (Xp i 0) * incl i (s i*D)^2 = incl i (s i)^2 * incl i (X₀*D^2)
      rw [b.hx]; simp only [X₀,map_mul,map_pow]; ring
    · change embed i j y * incl i (s i*D)^3 = incl i (s i)^3 * incl i (Y*D^3)
      rw [ey]; simp only [Y,map_mul,map_pow]; ring
  have vu : IsUnit V := V_unit M D B.v
  obtain ⟨t,ht,et⟩ := graph_of_projective i j hv (U_unit M D) vu.neg (w:=D) rfl
  refine ⟨t,ht,vu.mul_left_cancel ?_⟩
  change -V*ρ i j t = -U*D at et
  have hh : V*B.T = B.E*U := B.ht
  rw [mul_left_comm V h,hh]
  unfold D at et
  linear_combination -et

lemma graph_candidate {z : ℚ} {t : Zp i} (hn : t ≠ 0)
    (ht : (t : ℚ_[prime i]) = ((z-target i:ℚ) : ℚ_[prime i]))
    {y : K i} (hy : (curve i false).Nonsingular (abscissa i z) y) (j : Fin 3) :
    ∃ (a : Bool) (B : Branch (move (base i j) (C i t))) (w : DSub i j),
      (model i j).graph (sign a (Point.some _ _ hy) - triple i 0) w ∧
      ρ i j w = C i t*B.T := by
  let b := base i j
  let M := move b (C i t)
  have hz : embed i j (z:K i) = incl i (b.z+C i t) := by
    rw [map_add,← b.hz,← incl_cast i ht,← map_add,← Rat.cast_add,add_sub_cancel]
  obtain ⟨h0,h1,h2⟩ := separates i hn ht
  obtain ⟨a,Y,H,v,he,ey,es,ev⟩ := orient M hy (M.hx hz) h1 h0
  obtain ⟨B,rfl⟩ := branch_exists M es ev
  refine ⟨a,B,?_⟩
  rw [he]; exact graph_secant B H (M.hx hz) h2 h0 ey

lemma dvd_proj (w : DSub i j) (k : ℕ) (hd : (prime i:O i)^k ∣ ρ i j w) :
    (prime i:DSub i j)^k ∣ w := by
  obtain ⟨x,hx⟩ := hd
  have hp : (prime i:K i)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast (prime_prime i).ne_zero)
  have e : incl i x = embed i j (w.val/(prime i:K i)^k) := by
    rw [map_div₀,eq_div_iff ((map_ne_zero_iff _ (embed i j).injective).mpr hp),
      ← proj_spec,hx,map_mul,map_pow,map_natCast,map_pow,map_natCast,mul_comm]
  refine ⟨⟨_,x,e⟩,?_⟩
  apply Subtype.ext
  change w.val = (DSub i j).subtype (_ * _)
  rw [map_mul,map_pow,map_natCast]
  exact (mul_div_cancel₀ _ hp).symm

def approxLog {S : Type*} [CommRing S] (p u h T : S) := 15*T+5*p*(-10*u)*h^2*T^3

lemma log_secant {t : Zp i} (hn : t ≠ 0) (P : H i j) {w : DSub i j} {T : O i}
    (hg : (model i j).graph P.val w) (hw : ρ i j w = C i t*T) :
    ∃ L : O i, integralLog i j P = C i t*L ∧
      reduce i 2 L = reduce i 2 (approxLog (prime i:O i) (u i j) (C i t) T) := by
  let k := t.valuation
  let a := C i (PadicInt.unitCoeff hn)
  have ea : C i t = (prime i:O i)^k*a := by
    have e := congrArg (C i) (PadicInt.unitCoeff_spec hn)
    rw [map_mul,map_pow,map_natCast,mul_comm] at e; exact e
  have ha : IsUnit a := (PadicInt.unitCoeff hn).isUnit.map _
  have hd := log_estimate i j P hg (dvd_proj w k (by rw [hw,ea,mul_assoc];exact dvd_mul_right _ _))
  rw [hw] at hd
  have he : C i t * (prime i:O i)^2 ∣ integralLog i j P -
      C i t * approxLog (prime i:O i) (u i j) (C i t) T := by
    rw [show integralLog i j P - C i t * approxLog (prime i:O i) (u i j) (C i t) T =
      (integralLog i j P - series (prime i:O i) (-10*u i j) (5*u i j^2) (C i t*T)) +
      (series (prime i:O i) (-10*u i j) (5*u i j^2) (C i t*T) -
      C i t * approxLog (prime i:O i) (u i j) (C i t) T) by abel]
    apply dvd_add
    · apply dvd_trans _ hd
      rw [ea,mul_right_comm,← pow_add]
      simpa only [mul_one] using mul_dvd_mul (pow_dvd_pow (prime i:O i) (show k+2 ≤ 2*k+2 by omega)) (ha.dvd : a ∣ 1)
    · refine ⟨3*((-10*u i j)^2+2*(5*u i j^2))*(C i t)^4*T^5,?_⟩
      unfold series approxLog; ring
  obtain ⟨q,hq⟩ := he
  refine ⟨approxLog (prime i:O i) (u i j) (C i t) T+(prime i:O i)^2*q,
    by linear_combination hq,?_⟩
  rw [← sub_eq_zero,← map_sub,reduce_zero,add_sub_cancel_left]
  exact dvd_mul_right _ _

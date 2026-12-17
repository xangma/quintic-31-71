module
public import Quintic.SecantData
public import Quintic.Components

/-! Identify the finite witnesses with the reductions of the actual local quantities. Matching
the real residue fixes the square root. The remaining equations have unit coefficients. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Local
open Case Log QuadraticAlgebra
variable (i : Case) (j : Fin 3)

lemma lift_R (n : ℕ) (x : R i n) : ∃ y : O i, reduce i n y = x := by
  refine ⟨val i (x.re.val,x.im.val),?_⟩
  rw [reduce_val]; ext <;> simp [num]

variable {i j} {n : ℕ} {b : Base i j} {h : O i} {M : Move i j b h} (B : Branch M)

lemma checked_v {x : R i n} (hn : 0 < n)
    (e : x^2 = reduce i n (rad (u i j) M.c))
    (ev : (x.re.val : ZMod (prime i)) = ((reduce i n b.v).re.val : ZMod (prime i))) :
    reduce i n B.v = x := by
  obtain ⟨y,rfl⟩ := lift_R i n x
  rw [← red_val i hn,← red_val i hn] at ev
  have hu : IsUnit (B.v+y) := by
    rw [unit_iff,map_add,ev,B.rv,← two_mul]
    exact mul_ne_zero (p_odd i) ((unit_iff i).mp b.uv)
  apply (hu.map (reduce i n)).mul_left_cancel
  rw [← sub_eq_zero,← mul_sub,← map_sub,← map_mul,
    show (B.v+y)*(B.v-y) = B.v^2-y^2 by ring,B.sqv,map_sub,map_pow,e,sub_self]

set_option maxHeartbeats 1600000 in
lemma checked_aux (hn : 0 < n) (hn' : n ≤ 2) {a v f E T L : R i n}
    (hc :
      let d := num i n (d0 i j)
      let m := num i n (m0 i j)
      let r := num i n (r0 i j)
      let c := num i n (c0 i j)
      let v₀ := num i n (v0 i j)
      let u := num i n (uDig i j)
      let p := (prime i:R i n)
      let H := reduce i n h
      let r' := r+p*H*a
      let c' := c+(r+r')*H*a
      d*(d+m*H)*a = -4 ∧ v^2 = rad u c' ∧ (v.re.val : ZMod (prime i)) = (v₀.re.val : ZMod (prime i)) ∧
      (v+v₀)*f = delta u a c' c ∧ (v₀+r'*H*f)*E = 5*u*a ∧
      chordY p u r r' (H*E) v*T = E*chordX p u r r' (H*E) ∧
      approxLog p u H T = 15*L) :
    reduce i n (approxLog (prime i:O i) (u i j) h B.T) = 15*L := by
  dsimp only at hc
  rw [← lower_num i hn' b.dd,← lower_num i hn' b.dm,← lower_num i hn' b.dr,
    ← lower_num i hn' b.dc,← lower_num i hn' b.dv,
    ← lower_num i (show n ≤ 3 by omega) (u_red i j),← map_natCast (reduce i n)] at hc
  have ea : a = reduce i n M.a := by
    have hu := b.ud.mul (add_unit i b.ud (y:=b.m*h) (by rw [map_mul,b.mv,zero_mul]))
    apply (hu.map (reduce i n)).mul_left_cancel
    rw [← map_mul _ _ M.a,M.ha,map_neg,map_ofNat,map_mul,map_add,map_mul]
    exact hc.1
  rw [ea,← map_mul _ (prime i:O i) h,← map_mul _ _ M.a,← map_add,← M.hr,
    ← map_add _ b.r M.r,← map_mul _ (b.r+M.r) h,← map_mul _ _ M.a,← map_add _ b.c,← M.hc] at hc
  obtain ⟨_,ev,ev',ef,ee,et,el⟩ := hc
  have hv := checked_v B hn (x:=v) (by
    simp only [rad,map_mul,map_pow,map_ofNat,map_add,map_sub,map_one] at ev ⊢;exact ev) ev'
  have hf : reduce i n B.f = f := by
    apply ((sum_unit B.rv).map (reduce i n)).mul_left_cancel
    rw [← map_mul,B.hf,map_add,hv]
    simp only [delta,map_mul,map_pow,map_ofNat,map_add,map_sub]
    exact ef.symm
  have he : reduce i n B.E = E := by
    apply ((den_unit M B.f).map (reduce i n)).mul_left_cancel
    rw [← map_mul,B.he]
    simp only [map_mul,map_ofNat,map_add,hf]
    exact ee.symm
  have ht : reduce i n B.T = T := by
    apply ((V_unit M (h*B.E) B.v).map (reduce i n)).mul_left_cancel
    rw [← map_mul,B.ht]
    simp only [chordY,chordX,map_mul,map_add,map_sub,map_pow,map_ofNat,map_one,hv,he] at et ⊢
    exact et.symm
  simp only [approxLog,map_add,map_mul,map_neg,map_ofNat,map_pow,ht]
  exact el

lemma checked (hn : 0 < n) (hn' : n ≤ 2) {w : Cert (R i n)}
    (hc : checkBranch i j n (reduce i n h) w) :
    reduce i n (approxLog (prime i:O i) (u i j) h B.T) = 15*w.L := by
  unfold checkBranch at hc
  extract_lets at hc
  exact checked_aux B hn hn' hc

lemma reduce_C {t : Zp i} {n k : ℕ} (ht : PadicInt.toZModPow n t = k) :
    reduce i n (C i t) = (k:R i n) := by
  rw [← map_natCast (reduce i n),← map_natCast (C i)]
  ext <;> simp [reduce,C,ht]

lemma digit_C (t : Zp i) :
    reduce i 1 (C i t) = ((PadicInt.toZMod t).val:R i 1) := by
  apply reduce_C
  rw [← map_natCast (PadicInt.toZModPow 1 : Zp i →+* _),← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton,pow_one,← zero_res,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]

lemma extra_C {t : Zp p31} (ht : PadicInt.toZMod t = 3) :
    ∃ k : Fin 31, reduce p31 2 (C p31 t) = 3+31*k.val := by
  have hd : PadicInt.toZMod (t-3) = 0 := by rw [map_sub,map_ofNat,ht,sub_self]
  obtain ⟨x,hx⟩ := (zero_res _).mp hd
  obtain ⟨k,t',ht'⟩ := rem31 x
  have hh : t = 3+31*(k.val:Zp p31)+(prime p31:Zp p31)^2*t' := by
    norm_num [prime] at hx ⊢
    rw [ht'] at hx; linear_combination hx
  refine ⟨k,?_⟩
  have hp : reduce p31 2 ((prime p31:O p31)^2 * C p31 t') = 0 :=
    (reduce_zero ..).mpr (dvd_mul_right _ _)
  rw [hh,map_add,map_mul (C p31) _ t',map_pow,map_natCast,map_add (reduce p31 2),hp,add_zero]
  simp only [map_add,map_mul,map_ofNat,map_natCast]

lemma digit_eq {t : Zp i} {B : Branch (move (base i j) (C i t))} {L : O i}
    (he : reduce i 2 (15*L) = reduce i 2 (approxLog (prime i:O i) (u i j) (C i t) B.T)) :
    reduce i 1 L = slopePair i j (reduce i 1 (C i t)) := by
  let k : Fin (prime i) := ⟨(PadicInt.toZMod t).val,ZMod.val_lt _⟩
  obtain ⟨hc,hl⟩ := check_digit i j k
  have h := checked B (by decide : 0 < 1) (by decide) (w:=witness i j 1 k.val)
    (by rw [digit_C];exact hc)
  apply ((const_unit i).map (reduce i 1)).mul_left_cancel
  rw [← map_mul,lower i (by decide : 1 ≤ 2) he,h,hl,map_ofNat,digit_C]

lemma extra_eq {t : Zp p31} {B : Branch (move (base p31 j) (C p31 t))} {L : O p31}
    (he : reduce p31 2 (15*L) =
      reduce p31 2 (approxLog (prime p31:O p31) (u p31 j) (C p31 t) B.T))
    {k : Fin 31} (hk : reduce p31 2 (C p31 t) = 3+31*k.val) :
    num p31 2 (getRow j (rows p31 0)) + reduce p31 2 (C p31 t)*reduce p31 2 L =
      liftPair j k.val := by
  obtain ⟨hc,hl⟩ := check_lift j k
  have h := checked B (by decide : 0 < 2) (by decide) (w:=witness p31 j 2 k.val)
    (by rw [hk];exact hc)
  have hv : reduce p31 2 L = (witness p31 j 2 k.val).L := by
    apply ((const_unit p31).map (reduce p31 2)).mul_left_cancel
    rw [← map_mul,he,h,map_ofNat]
  rw [hv,hk,hl]

module
public import Quintic.RowData

/-! Lift finite certificates to exact integral projective coordinates. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Local
open Case Jac PadicInt QuadraticAlgebra
variable (i : Case) (j : Fin 3)

def val (v : Pair) : O i := ⟨v.1,v.2⟩

theorem reduce_val (n : ℕ) (v : Pair) : reduce i n (val i v) = num i n v := by
  apply QuadraticAlgebra.ext <;> simp [val,reduce,num]

theorem lower {n m : ℕ} (hn : m ≤ n) {x y : O i} (he : reduce i n x = reduce i n y) :
    reduce i m x = reduce i m y := by
  rw [← sub_eq_zero,← map_sub,reduce_zero] at he ⊢
  exact (pow_dvd_pow _ hn).trans he

theorem lower_num {n m : ℕ} (hn : m ≤ n) {x : O i} {v : Pair}
    (he : reduce i n x = num i n v) : reduce i m x = num i m v := by
  rw [← reduce_val] at he ⊢
  exact lower i hn he

theorem unit_of_red {n : ℕ} (hn : 0 < n) {x : O i}
    (h : ((reduce i n x).re.val : ZMod (prime i)) ≠ 0) : IsUnit x := by
  rw [unit_iff]
  let t := (reduce i n x).re.val
  have he : toZModPow n (x.re-(t : Log.Zp i)) = 0 := by
    rw [map_sub,map_natCast,sub_eq_zero]
    exact (ZMod.natCast_zmod_val (reduce i n x).re).symm
  rw [← RingHom.mem_ker,ker_toZModPow,Ideal.mem_span_singleton] at he
  have hp := (zero_res _).mpr ((dvd_pow_self _ hn.ne').trans he)
  rw [map_sub,map_natCast,sub_eq_zero] at hp
  change toZMod x.re ≠ 0
  rw [hp]; exact h

theorem s_ne : s i ≠ 0 := by
  intro h
  have he : (1:Log.Zp i) = 0 := congrArg QuadraticAlgebra.im h
  exact one_ne_zero he

theorem s_dvd {e k : ℕ} (h : e ≤ 2*k) : s i ^ e ∣ (prime i : O i)^k := by
  apply (pow_dvd_pow _ h).trans
  rw [pow_mul,s_sq]
  exact pow_dvd_pow_of_dvd (by simp) k

theorem solve {x y : O i} {n m e : ℕ} (h : m ≤ n) (hd : e ≤ 2*(n-m))
    (he : reduce i n x = reduce i n (s i ^ e*y)) :
    ∃ z, s i^e*z = x ∧ reduce i m z = reduce i m y := by
  rw [← sub_eq_zero,← map_sub,reduce_zero] at he
  have hh := ((show s i^e*(prime i : O i)^m ∣ (prime i : O i)^n by
    conv_rhs => rw [← Nat.sub_add_cancel h,pow_add]
    exact mul_dvd_mul_right (s_dvd i hd) _)).trans he
  obtain ⟨a,ha⟩ := hh
  refine ⟨y+(prime i : O i)^m*a,by linear_combination -ha,?_⟩
  rw [← sub_eq_zero,← map_sub,reduce_zero,add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem eval_input (v : Vec) (d e : ℕ) (r : Pair)
    (hd : (d : ZMod (prime i)) ≠ 0) (he : e ≤ 3) (hc : inputCheck i j v d e r) :
    ∃ x : O i, embed i j (v.atRoot (xi i)/d) = incl i (s i ^ e*x) ∧
      reduce i 3 x = num i 3 r := by
  have hu : IsUnit (d:O i) := by rw [unit_iff,map_natCast]; exact hd
  obtain ⟨a,ha⟩ : (d:O i) ∣ v.atRoot (root i j) := hu.dvd
  have h : reduce i precision a = reduce i precision (s i ^ e*val i r) := by
    apply (hu.map (reduce i precision)).mul_left_cancel
    rw [← map_mul,← ha,Vec.map_atRoot,root_digits,map_natCast,map_mul,map_pow,red_s,
      reduce_val,← mul_assoc]
    exact hc
  obtain ⟨x,hx,hx'⟩ := solve i (by decide : 3 ≤ precision) (by unfold precision; omega) h
  refine ⟨x,?_,hx'.trans (reduce_val _ _ _)⟩
  rw [map_div₀,Vec.map_atRoot,embed_xi,← Vec.map_atRoot,ha,hx,map_mul,map_natCast,map_natCast]
  exact mul_div_cancel_left₀ _ (by simpa using (hu.map (incl i)).ne_zero)

theorem unit_coords : ∃ u : O i, embed i j (twist i) = incl i u ∧ reduce i 3 u = num i 3 (uDig i j) := by
  rw [twist_eq]
  simpa only [pow_zero,one_mul] using eval_input i j (unitNum i) (denU i) 0 (uDig i j)
    (by cases i <;> decide) (by decide) (inputs_ok i j 0).1

def u := (unit_coords i j).choose
theorem twist_val : embed i j (twist i) = incl i (u i j) := (unit_coords i j).choose_spec.1
theorem u_red : reduce i 3 (u i j) = num i 3 (uDig i j) := (unit_coords i j).choose_spec.2

def scale : Scale (curve i false) (F i) where
  φ := embed i j
  s := incl i (s i)
  a := incl i (10*u i j)
  b := incl i (5*u i j^2)
  hs := (map_ne_zero_iff _ (inj i)).mpr (s_ne i)
  a₁ := rfl
  a₂ := by
    simp only [curve,D,Bool.false_eq_true,ite_false,map_mul,map_neg,map_ofNat,map_natCast,
      twist_val,← map_pow,s_sq]; ring
  a₃ := rfl
  a₄ := by
    simp only [curve,D,map_mul,map_ofNat,map_pow,map_natCast,twist_val]
    rw [show (incl i (s i))^4 = ((incl i (s i))^2)^2 by ring,← map_pow (incl i) (s i),s_sq,map_neg,map_natCast]; ring

theorem init_valid (k : Fin 3) : ∃ P : Jac (O i),
    Valid (scale i j) (Log.triple i k) (Jac.map (incl i) P) ∧
    Jac.map (reduce i 3) P = init i j k := by
  have hd : (denP i k : ZMod (prime i)) ≠ 0 := by cases i <;> fin_cases k <;> decide +kernel
  obtain ⟨x,hx,hx'⟩ := eval_input i j _ _ _ _ hd (by split <;> decide) (inputs_ok i j k).2.1
  obtain ⟨y,hy,hy'⟩ := eval_input i j _ _ _ _ hd (by split <;> decide) (inputs_ok i j k).2.2
  have h := point_on_curve i k
  refine ⟨⟨x,y,startW j k (s i)⟩,⟨_,_,h,rfl,?_,?_⟩,?_⟩
  · change embed i j (Xp i k)*incl i (startW j k (s i))^2 = incl i (s i)^2*incl i x
    unfold Xp; rw [hx]; cases e : near j k <;> simp [e,startW,mul_comm]
  · change embed i j (Yp i k)*incl i (startW j k (s i))^3 = incl i (s i)^3*incl i y
    unfold Yp; rw [hy]; cases e : near j k <;> simp [e,startW,mul_comm]
  · have hs : reduce i 3 (s i) = omega := by ext <;> simp [s,reduce]
    simp only [Jac.map,hx',hy',init,startW,apply_ite (reduce i 3),hs,map_one]

theorem finish_valid (k : Fin 3) : ∃ P : Jac (O i),
    Valid (scale i j) (Jac.N i j • Log.triple i k) (Jac.map (incl i) P) ∧
    Jac.map (reduce i 3) P = finish i j k := by
  obtain ⟨P,hP,hp⟩ := init_valid i j k
  let Q := run (10*u i j) (5*u i j^2) P (route i j)
  have he : Jac.map (reduce i 3) Q = finish i j k := by
    unfold Q
    rw [map_run,hp,map_mul,map_mul,map_pow,map_ofNat,map_ofNat,u_red]; rfl
  have hn : Q.w ≠ 0 := by
    intro hz
    have h := (outputs_ok i j k).1.2.2
    rw [← he] at h
    exact h ((congrArg (reduce i 3) hz).trans (map_zero _))
  refine ⟨Q,?_,he⟩
  have hw : incl i Q.w ≠ 0 := (map_ne_zero_iff _ (inj i)).mpr hn
  change (Jac.map (incl i) Q).w ≠ 0 at hw
  unfold Q at hw ⊢
  rw [map_run] at hw ⊢
  exact hP.run_mul _ hw

module
public import Quintic.BaseData

/-! Lift the slope and the coordinates of the reference point. At the first place r is
divisible by s², at the other two by s. We track c = r²/p and v = y/(pr) through both
divisions. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Local
open Case Log QuadraticAlgebra
variable (i : Case) (j : Fin 3)

lemma red_val {n : ℕ} (hn : 0 < n) (x : O i) :
    red i x = ((reduce i n x).re.val : ZMod (prime i)) := by
  let t := (reduce i n x).re.val
  have he : PadicInt.toZModPow n (x.re-(t : Zp i)) = 0 := by
    rw [map_sub,map_natCast,sub_eq_zero]
    exact (ZMod.natCast_zmod_val (reduce i n x).re).symm
  rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at he
  have hp := (zero_res _).mpr ((dvd_pow_self _ hn.ne').trans he)
  rw [map_sub,map_natCast,sub_eq_zero] at hp
  exact hp

lemma reduce_s (n : ℕ) : reduce i n (s i) = omega := by ext <;> simp [s,reduce]

lemma red_p : red i (prime i) = 0 := by rw [map_natCast,ZMod.natCast_self]

lemma base_lift (v : Vec) (d : ℕ) (r : Pair) (hd : (d : ZMod (prime i)) ≠ 0)
    (hc : v.atRoot (num i 3 (digits i j)) = d*num i 3 r) :
    ∃ x : O i, embed i j (v.atRoot (xi i)/d) = incl i x ∧ reduce i 3 x = num i 3 r := by
  have hu : IsUnit (d:O i) := by rw [unit_iff,map_natCast]; exact hd
  obtain ⟨a,ha⟩ : (d:O i) ∣ v.atRoot (root i j) := hu.dvd
  refine ⟨a,?_,?_⟩
  · rw [map_div₀,Vec.map_atRoot,embed_xi,← Vec.map_atRoot,ha,map_mul,map_natCast,map_natCast]
    exact mul_div_cancel_left₀ _ (by simpa using (hu.map (incl i)).ne_zero)
  · apply (hu.map (reduce i 3)).mul_left_cancel
    rw [← map_mul,← ha,Vec.map_atRoot,lower_num i (by decide : 3 ≤ precision) (root_digits i j),
      map_natCast,hc]

structure Base where
  l : O i
  m : O i
  z : O i
  d : O i
  r : O i
  c : O i
  v : O i
  hl : embed i j (ell i) = incl i l
  hm : embed i j (mu i) = incl i m
  hz : embed i j (target i : K i) = incl i z
  hd : l + m*z = d
  hr : m - prime i*l*z = d*r
  hc : r^2 = prime i*c
  hy : embed i j (Yp i 0) = incl i (prime i*r*v)
  ud : IsUnit d
  mv : red i m = 0
  uv : IsUnit v
  dm : reduce i 2 m = num i 2 (m0 i j)
  dd : reduce i 2 d = num i 2 (d0 i j)
  dr : reduce i 2 r = num i 2 (r0 i j)
  dc : reduce i 2 c = num i 2 (c0 i j)
  dv : reduce i 2 v = num i 2 (v0 i j)

set_option maxHeartbeats 1500000 in
theorem base_exists : Nonempty (Base i j) := by
  obtain ⟨hl,hm,hz,hd,ud,mv,hr,hy,ua,uv,hv,dr,dc⟩ := base_ok i j
  obtain ⟨bl,bm,bz⟩ := base_den i
  obtain ⟨l,el,dl⟩ := base_lift i j _ _ _ bl hl
  obtain ⟨m,em,dm⟩ := base_lift i j _ _ _ bm hm
  have ut : IsUnit (tDen i : O i) := by rw [unit_iff,map_natCast]; exact bz
  obtain ⟨z,ez⟩ : (tDen i : O i) ∣ -(tNum i : O i) := ut.dvd
  have dz : reduce i 3 z = num i 3 (z0 i j) := by
    apply (ut.map (reduce i 3)).mul_left_cancel
    rw [← map_mul,← ez,map_neg,map_natCast,map_natCast,hz]
  have ez' : embed i j (target i : K i) = incl i z := by
    rw [show (target i : K i) = -(tNum i : K i)/tDen i by cases i <;> norm_num [target,tNum,tDen],
      map_div₀,map_neg,map_natCast,map_natCast,← map_natCast (incl i) (tNum i),← map_neg,ez,map_mul,map_natCast]
    exact mul_div_cancel_left₀ _ (by simpa using (ut.map (incl i)).ne_zero)
  let d := l+m*z
  have dd : reduce i 3 d = num i 3 (d0 i j) := by unfold d; rw [map_add,map_mul,dl,dm,dz,hd]
  have du : IsUnit d := unit_of_red i (n:=3) (by decide) (by rw [dd];exact ud)
  have de : e j ≤ 2 := by unfold e; split <;> decide
  obtain ⟨w,ew,dw⟩ := solve i (x:=m-prime i*l*z) (y:=val i (rUnit i j)*d)
    (by decide : 2 ≤ 3) (e:=e j) de (by
      rw [map_sub,map_mul,map_mul,map_natCast,dl,dz,dm,map_mul,map_pow,reduce_s,map_mul,reduce_val,dd,hr])
  obtain ⟨a,ea⟩ : d ∣ w := du.dvd
  have da : reduce i 2 a = num i 2 (rUnit i j) := by
    apply (du.map (reduce i 2)).mul_left_cancel
    rw [← map_mul,← ea,dw,mul_comm,map_mul,reduce_val]
  have au : IsUnit a := unit_of_red i (n:=2) (by decide) (by rw [da];exact ua)
  have dy : (denP i 0 : ZMod (prime i)) ≠ 0 := by cases i <;> decide +kernel
  have iy := (inputs_ok i j 0).2.2
  rw [show near j 0 = false by fin_cases j <;> decide,ite_eq_right (by decide)] at iy
  obtain ⟨y,ey,dy'⟩ := eval_input i j _ _ _ _ dy (by decide) iy
  obtain ⟨b,eb,db⟩ := solve i (x:=y) (y:=val i (yUnit i j)) (by decide : 2 ≤ 3)
    (e:=e j-1) (by omega) (by rw [dy',map_mul,map_pow,reduce_s,reduce_val,hy])
  obtain ⟨v,ev⟩ : a ∣ -b := au.dvd
  have dv : reduce i 2 v = num i 2 (v0 i j) := by
    apply (au.map (reduce i 2)).mul_left_cancel
    rw [← map_mul,← ev,map_neg,db,reduce_val,da,hv]
  rw [← ell_eq] at el
  rw [← mu_eq] at em
  refine ⟨⟨l,m,z,d,s i^e j*a,-(s i^(2*(e j-1))*a^2),v,el,em,ez',rfl,?_,?_,?_,du,?_,
    unit_of_red i (n:=2) (by decide) (by rw [dv];exact uv),
    lower_num i (by decide : 2 ≤ 3) dm,lower_num i (by decide : 2 ≤ 3) dd,?_,?_,dv⟩⟩
  · rw [← ew,ea]; ring
  · rw [show (prime i : O i) = -s i^2 by rw [s_sq,neg_neg]]
    unfold e; split <;> norm_num <;> ring
  · unfold Yp
    rw [ey,← eb,mul_assoc (prime i : O i),mul_assoc _ a v,← ev,show (prime i : O i) = -s i^2 by rw [s_sq,neg_neg]]
    unfold e; split <;> norm_num <;> ring
  · rw [red_val i (by decide : 0 < 3),dm]; exact mv
  · rw [map_mul,map_pow,reduce_s,da,dr]
  · rw [map_neg,map_mul,map_pow,reduce_s,map_pow,da,dc]

def base : Base i j := Classical.choice (base_exists i j)

lemma Base.rv (b : Base i j) : red i b.r = 0 := by
  have h := congrArg (red i) b.hc
  rw [map_pow,map_mul,red_p,zero_mul] at h
  exact (sq_eq_zero_iff).mp h

lemma Base.hx (b : Base i j) : embed i j (Xp i 0) = incl i (5*u i j*b.r^2) := by
  have h := congrArg (embed i j) (base_x i)
  rw [map_mul,map_pow,map_add,map_mul,b.hl,b.hm,b.hz,← map_mul,← map_add,b.hd,
    map_mul,map_mul,map_ofNat,twist_val,map_pow,map_sub,b.hm,map_mul,map_mul,b.hl,b.hz,
    map_natCast,← map_natCast (incl i),← map_mul,← map_mul,← map_sub,b.hr,map_mul,mul_pow] at h
  apply mul_right_cancel₀ (pow_ne_zero 2 (b.ud.map (incl i)).ne_zero)
  rw [h,map_mul,map_mul,map_ofNat,map_pow]; ring

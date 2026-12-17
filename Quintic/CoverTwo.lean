module
public import Quintic.Cover

/-! Dyadic tests for the homogeneous spaces. Work modulo 4 after
removing a common square from the right hand side when necessary. -/
@[expose] public section
namespace Beal.Quintic.Descent
open NumberField Case

def sqV (i : Case) (v : Vec) := mulV i v v
def twoV : Vec := ⟨2,0,0,0,0⟩
def fiveV : Vec := ⟨5,0,0,0,0⟩

def divX (v : Vec) : Vec :=
  ⟨v.b+20*(v.a/2),v.c,v.d-10*(v.a/2),v.e,v.a/2⟩

def reduceX (x : Vec) : ℕ → Vec × Vec × Vec
  | 0 => (Vec.one,twoV,x)
  | n+1 =>
    let (l,b,u) := reduceX x n
    if u.a%2 == 0 then (shift p31 l,divX b,divX u) else (l,b,u)

def first (swap : Bool) (n : Fin 32) : Vec := if swap then Vec.one else bits n
def second (swap : Bool) (n : Fin 32) : Vec := if swap then bits n else Vec.one

def nonSquare (i : Case) (v : Vec) : Bool :=
  (List.finRange 32).all fun k => !((sqV i (bits k)).sub v).vanishes 4

def checkTwo (i : Case) (dual : Bool) (t : Vec) (swap : Bool) (n : Fin 32) : Bool :=
  let x := mulV i t (sqV i (first swap n))
  let z := mulV i (dVec i) (sqV i (second swap n))
  if dual then
    nonSquare i (mulV i t (Vec.axpy 5 z x |> fun v =>
      Vec.axpy 5 (sqV i z) (mulV i v x)))
  else
    let T := x.sub (mulV i fiveV z)
    let (l,b,u) := if i = p31 then reduceX T 3 else (Vec.one,twoV,T)
    (mulV i l b == twoV) && (mulV i l u == T) &&
      nonSquare i (mulV i t ((sqV i u).sub (mulV i fiveV (sqV i (mulV i b z)))))

def excluded (i : Case) (dual : Bool) (m : Fin 32) (e f : Bool) : Prop :=
  ∀ swap n, checkTwo i dual (classVec i m e f) swap n = true

instance (i : Case) (dual : Bool) (m : Fin 32) (e f : Bool) : Decidable (excluded i dual m e f) := by
  unfold excluded; infer_instance

noncomputable section
variable {i : Case}
abbrev O (i : Case) := 𝓞 (L i)
def val (i : Case) (v : Vec) : O i := v.atRoot (rootInt i)

theorem val_mul (u v : Vec) : val i (mulV i u v) = val i u * val i v :=
  eval_mulV (rootInt_rel i) u v
theorem val_sq (u : Vec) : val i (sqV i u) = val i u ^ 2 := by rw [sqV,val_mul,sq]
theorem val_sub (u v : Vec) : val i (u.sub v) = val i u - val i v := Vec.eval_sub _ _
theorem val_one : val i Vec.one = 1 := by simp [val,Vec.one,Vec.atRoot]
theorem val_two : val i twoV = 2 := by simp [val,twoV,Vec.atRoot]
theorem val_five : val i fiveV = 5 := by simp [val,fiveV,Vec.atRoot]

theorem nonSquare_sound (v : Vec) (hv : nonSquare i v) (w : O i)
    (he : red i (w^2) = red i (val i v)) : False := by
  obtain ⟨k,hk⟩ := mod_two i w
  rw [map_pow,red_sq hk, ← map_pow] at he
  have hd : (4 : O i) ∣ val i ((sqV i (bits k)).sub v) := by
    rw [val_sub,val_sq,← red_zero,map_sub,sub_eq_zero]; exact he
  have hf := four_coeff i _ hd
  simp only [nonSquare,List.all_eq_true,List.mem_finRange] at hv
  simpa [hf] using hv k (by simp)

theorem mod_four (r : O i) (hr : IsCoprime r 2) :
    ∃ a : O i, red i ((r*a)^2) = 1 := by
  obtain ⟨a,b,e⟩ := hr
  refine ⟨a,?_⟩
  have hd : 2 ∣ r*a - 1 := ⟨-b,by linear_combination e⟩
  simpa using red_sq hd

theorem normal {dual : Bool} {t d : O i} (hc : Cover dual t d) :
    ∃ (swap : Bool) (n : Fin 32) (r s w : O i), w^2 = quartic dual t d r s ∧
      red i (r^2) = red i (val i (first swap n)^2) ∧
      red i (s^2) = red i (val i (second swap n)^2) := by
  let : IsPrincipalIdealRing (O i) :=
    IsPrincipalIdealRing.of_surjective (toSmall i) (toSmall i).surjective
  obtain ⟨r,s,w,hrs,he⟩ := hc
  have aux (a : O i) (ha : ¬uniformizer i ∣ a) : IsCoprime a 2 := by
    have h := ((piPrime i).coprime_iff_not_dvd.mpr ha).symm
    apply (h.pow_right (n := 5)).of_isCoprime_of_dvd_right
    rw [piRelation]; exact dvd_mul_right _ _
  by_cases h : uniformizer i ∣ r
  · have hs : ¬uniformizer i ∣ s :=
      fun h' => (piPrime i).not_isUnit (hrs.isUnit_of_dvd' h h')
    obtain ⟨a,ha⟩ := mod_four s (aux s hs)
    obtain ⟨n,hn⟩ := mod_two i (r*a)
    refine ⟨false,n,_,_,_,scale_cover he a,?_,?_⟩
    · rw [map_pow,red_sq hn,← map_pow]; rfl
    · simp [second,val_one,ha]
  · obtain ⟨a,ha⟩ := mod_four r (aux r h)
    obtain ⟨n,hn⟩ := mod_two i (s*a)
    refine ⟨true,n,_,_,_,scale_cover he a,?_,?_⟩
    · simp [first,val_one,ha]
    · rw [map_pow,red_sq hn,← map_pow]; rfl

theorem cancelTwo (t d r s w l b u : O i)
    (h : w^2 = quartic false t d r s) (hl : l*b = 2)
    (hu : red i (t*r^2-5*d*s^2) = red i (l*u)) :
    ∃ v : O i, red i (v^2) = red i (t*(u^2-5*(b*(d*s^2))^2)) := by
  let : IsPrincipalIdealRing (O i) :=
    IsPrincipalIdealRing.of_surjective (toSmall i) (toSmall i).surjective
  rw [← sub_eq_zero, ← map_sub,red_zero] at hu
  obtain ⟨x,hx⟩ := hu
  have e : t*r^2-5*d*s^2 = l*(u+2*(b*x)) := by
    linear_combination hx - 2*x*hl
  have hn : l ≠ 0 := by intro hn; rw [hn,zero_mul] at hl; norm_num at hl
  obtain ⟨v,hv⟩ := divide_cover h hl e hn
  have eq : (red i) (u+2*(b*x))^2 = (red i u)^2 :=
    red_sq (by rw [add_sub_cancel_left];exact dvd_mul_right _ _)
  refine ⟨v,?_⟩
  rw [hv,mul_pow b,map_mul,map_mul (red i) t,map_sub,map_sub,map_pow,eq,← map_pow]
  ring_nf

theorem check_sound_two (dual : Bool) (t : Vec)
    (hc : ∀ swap n, checkTwo i dual t swap n = true) :
    ¬ Cover dual (val i t) (val i (dVec i)) := by
  intro h
  obtain ⟨swap,n,r,s,w,he,hr,hs⟩ := normal h
  specialize hc swap n
  let x := mulV i t (sqV i (first swap n))
  let z := mulV i (dVec i) (sqV i (second swap n))
  have hx : red i (val i x) = red i (val i t*r^2) := by
    unfold x; rw [val_mul,val_sq,map_mul,← hr,← map_mul]
  have hz : red i (val i z) = red i (val i (dVec i)*s^2) := by
    unfold z; rw [val_mul,val_sq,map_mul,← hs,← map_mul]
  cases dual
  · let T := x.sub (mulV i fiveV z)
    let triple := if i = p31 then reduceX T 3 else (Vec.one,twoV,T)
    obtain ⟨l,b,u,ht⟩ : ∃ l b u, triple = (l,b,u) := ⟨_,_,_,rfl⟩
    change (mulV i triple.1 triple.2.1 == twoV &&
      mulV i triple.1 triple.2.2 == T &&
      nonSquare i (mulV i t ((sqV i triple.2.2).sub
        (mulV i fiveV (sqV i (mulV i triple.2.1 z)))))) = true at hc
    rw [ht] at hc
    simp only [Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨⟨hl,hu⟩,hv⟩ := hc
    have e : val i l*val i b = 2 := by rw [← val_mul,hl,val_two]
    have e' : red i (val i t*r^2-5*val i (dVec i)*s^2) = red i (val i l*val i u) := by
      rw [← val_mul,hu]; unfold T; simp only [val_sub,val_mul,val_five,map_sub,map_mul,map_pow]
      simp only [map_pow,map_mul] at hx hz
      rw [hx,hz]; ring
    obtain ⟨v,hv'⟩ := cancelTwo _ _ _ _ _ _ _ _ he e e'
    apply nonSquare_sound _ hv v
    rw [hv']
    simp only [val_sq,val_mul,val_sub,val_five,map_mul,map_pow,map_sub]
    simp only [map_pow,map_mul] at hz
    rw [hz]
  · apply nonSquare_sound _ hc w
    simp only [val_mul,val_sq,show ∀ (a : ℤ) (v w : Vec),
        val i (Vec.axpy a v w) = a*val i v+val i w from fun _ _ _ => Vec.eval_axpy _ _ _]
    rw [he]
    simp only [quartic,ite_true,map_mul,map_pow,map_add,Int.cast_ofNat] at hx hz ⊢
    simp only [map_pow] at hr hs
    rw [hr,hs]; ring

def forbidden : Case → Bool → Fin 32 × Bool × Bool
  | p31, false => (18,false,true)
  | p31, true => (20,false,false)
  | p71, false => (4,false,false)
  | p71, true => (3,false,false)

set_option maxHeartbeats 5000000 in
theorem excluded_forbidden (i : Case) (dual : Bool) :
    excluded i dual (forbidden i dual).1 (forbidden i dual).2.1 (forbidden i dual).2.2 := by
  cases i <;> cases dual <;> decide +kernel

theorem forbidden_cover (i : Case) (dual : Bool) :
    ¬ Cover dual (val i (classVec i (forbidden i dual).1 (forbidden i dual).2.1
      (forbidden i dual).2.2)) (val i (dVec i)) :=
  check_sound_two dual _ (excluded_forbidden i dual)

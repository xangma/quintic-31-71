module
public import Quintic.Norm
public import Mathlib.NumberTheory.NumberField.ClassNumber

/-! For a residue field of order n, the image x of the small generator
satisfies x^n = x. Each certificate gives a product of elements of nonzero
absolute norm at most n, congruent to a multiple of X^n-X modulo the
defining polynomial and the characteristic. Some factor must generate
the given prime ideal. An empty product excludes this residue field. -/
@[expose] public section
namespace Beal.Quintic
open NumberField Ideal Case
open scoped nonZeroDivisors

def Vec.sub (u v : Vec) : Vec := ⟨u.a-v.a,u.b-v.b,u.c-v.c,u.d-v.d,u.e-v.e⟩
def Vec.axpy (a : ℤ) (v w : Vec) : Vec :=
  ⟨a*v.a+w.a,a*v.b+w.b,a*v.c+w.c,a*v.d+w.d,a*v.e+w.e⟩
def mulV (i : Case) (u v : Vec) : Vec :=
  Vec.axpy u.a v (shift i (Vec.axpy u.b v (shift i (Vec.axpy u.c v
    (shift i (Vec.axpy u.d v (shift i (Vec.axpy u.e v ⟨0,0,0,0,0⟩))))))))
def prodV (i : Case) : List Vec → Vec
  | [] => Vec.one
  | u :: us => mulV i u (prodV i us)

section
variable {R : Type*} [CommRing R] {i : Case} {x : R}

theorem Vec.eval_sub (u v : Vec) :
    (u.sub v).atRoot x = u.atRoot x - v.atRoot x := by simp [atRoot, sub]; ring

theorem Vec.eval_axpy (a : ℤ) (v w : Vec) :
    (Vec.axpy a v w).atRoot x = a * v.atRoot x + w.atRoot x := by
  simp [atRoot, axpy]; ring

theorem eval_mulV (hx : x^5 = (rel i).atRoot x) (u v : Vec) :
    (mulV i u v).atRoot x = u.atRoot x * v.atRoot x := by
  simp only [mulV, Vec.eval_axpy, eval_shift hx]
  simp [Vec.atRoot]; ring

theorem eval_col (hx : x^5 = (rel i).atRoot x) (n : ℕ) :
    (col i Vec.one n).atRoot x = x ^ n := by
  induction n with
  | zero => simp [col, Vec.atRoot, Vec.one]
  | succ n ih => rw [col, eval_shift hx, ih, pow_succ]

def Vec.vanishes (v : Vec) (p : ℕ) : Bool :=
  v.a % p == 0 && v.b % p == 0 && v.c % p == 0 && v.d % p == 0 && v.e % p == 0

theorem Vec.vanishes_sound (v : Vec) (p : ℕ) [CharP R p] (hv : v.vanishes p) :
    v.atRoot x = 0 := by
  simp only [vanishes, Bool.and_eq_true, beq_iff_eq, ← Int.dvd_iff_emod_eq_zero,
    ← CharP.intCast_eq_zero_iff R p] at hv
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := hv
  simp [atRoot, ha,hb,hc,hd,he]
end

structure Cert where
  cofactor : Vec
  factors : List Vec

def check (i : Case) (n : ℕ) (c : Cert) : Bool :=
  c.factors.all (fun v => 0 < norm i v && norm i v ≤ n) &&
  ((prodV i c.factors).sub
    (mulV i c.cofactor ((col i Vec.one n).sub Vec.X))).vanishes n.minFac

theorem factor_zero {F : Type*} [Field F] {i : Case} {x : F}
    (hx : x^5 = (rel i).atRoot x) (us : List Vec) (he : (prodV i us).atRoot x = 0) :
    ∃ v ∈ us, v.atRoot x = 0 := by
  induction us with
  | nil => simp [prodV, Vec.atRoot, Vec.one] at he
  | cons v vs ih =>
    rw [prodV, eval_mulV hx, mul_eq_zero] at he
    rcases he with h|h
    · exact ⟨v, List.mem_cons_self, h⟩
    obtain ⟨w,hw,e⟩ := ih h
    exact ⟨w, List.mem_cons_of_mem _ hw,e⟩

theorem check_sound {F : Type*} [Field F] {i : Case} {x : F} {n : ℕ}
    [CharP F n.minFac] (hx : x^5 = (rel i).atRoot x) (hn : x^n = x)
    (c : Cert) (hc : check i n c) :
    ∃ v, 0 < norm i v ∧ norm i v ≤ n ∧ v.atRoot x = 0 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  have he := Vec.vanishes_sound (x := x) _ _ hc.2
  rw [Vec.eval_sub, eval_mulV hx, Vec.eval_sub, eval_col hx, hn,
    show Vec.X.atRoot x = x by simp [Vec.atRoot, Vec.X], sub_self, mul_zero, sub_zero] at he
  obtain ⟨v,hv,e⟩ := factor_zero hx c.factors he
  exact ⟨v,(hc.1 v hv).1,(hc.1 v hv).2,e⟩

def bound : Case → ℕ
  | p31 => 266
  | p71 => 609

theorem below_bound (i : Case) (n : ℕ)
    (hn : (n : ℝ) ≤ (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces (L i) *
      ((Nat.factorial (Module.finrank ℚ (L i)) : ℝ) /
       (Module.finrank ℚ (L i) : ℝ) ^ Module.finrank ℚ (L i) *
       Real.sqrt |(NumberField.discr (L i) : ℝ)|)) : n ≤ bound i := by
  let : IsTotallyReal (L i) :=
    (isTotallyReal_iff_ofRingEquiv (changeField i).toRingEquiv).mp (totally_real i)
  have hd' : Module.finrank ℚ (L i) = 5 :=
    (AdjoinRoot.finrank_eq_natDegree (hm i).ne_zero).trans (hd i)
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_mul, hd',
    ← NumberField.discr_eq_discr_of_algEquiv _ (changeField i)] at hn
  have hu := Int.natAbs_le_of_dvd_ne_zero (discr_dvd i) (by cases i <;> decide)
  have hu' : |(NumberField.discr (K i) : ℝ)| ≤ ((discBound i).natAbs : ℝ) := by
    simpa using (Nat.cast_le (α := ℝ)).mpr hu
  have hs := Real.sqrt_le_sqrt hu'
  by_contra! he
  have he' : (bound i : ℝ) + 1 ≤ n := by exact_mod_cast he
  have hnn := he'.trans hn
  cases i <;> norm_num [Nat.factorial, bound, discBound] at hnn hs
  · have : Real.sqrt 48050000 ≤ 6933 := by rw [Real.sqrt_le_iff]; norm_num
    linarith [Real.sqrt_le_sqrt hs]
  · have : Real.sqrt 252050000 ≤ 15877 := by rw [Real.sqrt_le_iff]; norm_num
    linarith [Real.sqrt_le_sqrt hs]

def required (n : ℕ) : Bool :=
  1 < n && (List.range 10).any (fun k => n.minFac ^ k == n)

theorem required_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (hb : p^k ≤ 609) :
    required (p^k) := by
  have hk' : k < 10 := by
    by_contra! h
    have := (Nat.pow_le_pow_left hp.two_le 10).trans
      (Nat.pow_le_pow_right hp.pos h)
    omega
  simp only [required, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, beq_iff_eq, hp.pow_minFac hk.ne']
  exact ⟨one_lt_pow₀ hp.one_lt hk.ne',k,hk',rfl⟩

theorem principal_if_norm_le {i : Case} (P : Ideal (𝓞 (L i))) (v : Vec)
    (hm : v.atRoot (rootInt i) ∈ P) (hpos : 0 < norm i v) (hle : norm i v ≤ P.absNorm) :
    Submodule.IsPrincipal P := by
  rw [← norm_eq] at hpos hle
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hm)
  rw [hA, map_mul] at hpos hle
  have h := Nat.le_of_dvd hpos (dvd_mul_right P.absNorm A.absNorm)
  have ha := Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le hpos hle)
    ((le_antisymm hle h).trans (Nat.mul_one _).symm)
  rw [Ideal.absNorm_eq_one_iff.mp ha, Ideal.mul_top] at hA
  exact ⟨_, hA.symm⟩

theorem certify (i : Case) (table : ℕ → Cert)
    (hcheck : ∀ n : Fin (bound i + 1), required n → check i n (table n)) :
    NumberField.classNumber (K i) = 1 := by
  have hpid : IsPrincipalIdealRing (𝓞 (L i)) := by
    apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
    intro I hI hb
    let P : Ideal (𝓞 (L i)) := I
    have hm : P.IsMaximal := hI.isMaximal (nonZeroDivisors.coe_ne_zero I)
    have : Finite (𝓞 (L i) ⧸ P) :=
      (Ideal.absNorm_ne_zero_iff P).mp (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)
    let _ := Fintype.ofFinite (𝓞 (L i) ⧸ P)
    let _ := Ideal.Quotient.field P
    obtain ⟨p, hp'⟩ := CharP.exists (𝓞 (L i) ⧸ P)
    obtain ⟨k, hp, e⟩ := FiniteField.card (𝓞 (L i) ⧸ P) p
    have hN : P.absNorm = Fintype.card (𝓞 (L i) ⧸ P) := by
      rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card]
    have hnp := hN.trans e
    have hchar : CharP (𝓞 (L i) ⧸ P) P.absNorm.minFac := by
      rw [hnp, hp.pow_minFac k.pos.ne']; exact hp'
    have hle := below_bound i P.absNorm hb
    have req : required P.absNorm := by
      rw [hnp]; apply required_pow p k hp k.pos
      rw [← hnp]; exact hle.trans (by cases i <;> decide)
    have hc := hcheck ⟨P.absNorm, Nat.lt_succ_of_le hle⟩ req
    let x := Ideal.Quotient.mk P (rootInt i)
    have hx : x^5 = (rel i).atRoot x := by
      unfold x
      rw [← map_pow, rootInt_rel, Vec.map_atRoot]
    have hx' : x^P.absNorm = x := by rw [hN, FiniteField.pow_card]
    obtain ⟨v,hv,hl,he⟩ := check_sound hx hx' _ hc
    apply principal_if_norm_le P v _ hv hl
    rw [← Ideal.Quotient.eq_zero_iff_mem, Vec.map_atRoot]
    exact he
  let φ := RingOfIntegers.mapRingEquiv (changeField i).symm.toRingEquiv
  exact classNumber_eq_one_iff.mpr (IsPrincipalIdealRing.of_surjective φ φ.surjective)

end Beal.Quintic

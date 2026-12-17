module
public import Quintic.Residues

/-! Linearize an approximately additive parameter by taking the limit
of p⁻ⁿ f(pⁿ P). A deeper initial point gives a stronger error estimate. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Log
open PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [AddCommGroup G]

structure Approx (p : ℕ) [Fact p.Prime] (G : Type*) [AddCommGroup G] where
  f : G → ℤ_[p]
  zero : f 0 = 0
  good : G → ℕ → Prop
  all : ∀ P, good P 0
  origin : ∀ k, good 0 k
  add : ∀ {P Q k}, good P k → good Q k → good (P+Q) k
  step : ∀ {P k}, good P k → good (p • P) (k+1)
  error : ∀ {P Q k}, good P k → good Q k →
    (p : ℤ_[p])^(2*k+3) ∣ f (P+Q) - (f P + f Q)

namespace Approx
variable (a : Approx p G)

lemma mul_good {P : G} {k : ℕ} (h : a.good P k) (n : ℕ) : a.good (n • P) k := by
  induction n with
  | zero => rw [zero_smul]; exact a.origin k
  | succ n ih => rw [succ_nsmul]; exact a.add ih h

lemma pow_good {P : G} {k : ℕ} (h : a.good P k) (n : ℕ) :
    a.good (p^n • P) (k+n) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ',mul_smul]; exact a.step ih

lemma mul_error {P : G} {k : ℕ} (h : a.good P k) (n : ℕ) :
    (p : ℤ_[p])^(2*k+3) ∣ a.f (n • P) - (n : ℤ_[p])*a.f P := by
  induction n with
  | zero => simp [a.zero]
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ]
    convert dvd_add (a.error (a.mul_good h n) h) ih using 1
    ring

theorem compatible (P : G) (n : ℕ) :
    (p : ℤ_[p])^n ∣ a.f (p^n • P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' p,mul_smul]
    have h := a.mul_error (a.pow_good (a.all P) n) p
    have e := dvd_add (dvd_trans (pow_dvd_pow (p : ℤ_[p])
      (show n+1 ≤ 2*(0+n)+3 by omega)) h) (show (p : ℤ_[p])^(n+1) ∣
      (p : ℤ_[p])*a.f (p^n • P) by rw [pow_succ']; exact mul_dvd_mul_left _ ih)
    simpa using e

def term (P : G) (n : ℕ) : ℤ_[p] := (a.compatible P n).choose
lemma term_eq (P : G) (n : ℕ) : a.f (p^n • P) = (p : ℤ_[p])^n*a.term P n :=
  (a.compatible P n).choose_spec

lemma succ {P : G} {k : ℕ} (h : a.good P k) (n : ℕ) :
    (p : ℤ_[p])^(2*k+n+2) ∣ a.term P (n+1) - a.term P n := by
  have hn : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have he := a.mul_error (a.pow_good h n) p
  rw [← mul_smul,← pow_succ',term_eq,term_eq,← mul_assoc,← pow_succ',← mul_sub,
    show 2*(k+n)+3 = (n+1)+(2*k+n+2) by omega,pow_add] at he
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp he

lemma closed (x : ℤ_[p]) (n : ℕ) : IsClosed {y : ℤ_[p] | (p : ℤ_[p])^n ∣ y-x} := by
  simp_rw [← Ideal.mem_span_singleton,← norm_le_pow_iff_mem_span_pow]
  exact isClosed_le (continuous_id.sub continuous_const).norm continuous_const

lemma exists_limit (P : G) :
    ∃ y : ℤ_[p], ∀ n : ℕ, (p : ℤ_[p])^(n+2) ∣ y-a.term P n := by
  let S (n : ℕ) := {y : ℤ_[p] | (p : ℤ_[p])^(n+2) ∣ y-a.term P n}
  have hs (n : ℕ) : S (n+1) ⊆ S n := by
    intro x hx
    have h : (p : ℤ_[p])^(n+2) ∣ x-a.term P (n+1) :=
      (pow_dvd_pow _ (show n+2 ≤ n+1+2 by omega)).trans hx
    have e := dvd_add h (show (p : ℤ_[p])^(n+2) ∣ a.term P (n+1)-a.term P n by
      simpa using a.succ (a.all P) n)
    rw [sub_add_sub_cancel] at e; exact e
  have hc (n : ℕ) : IsClosed (S n) := closed _ _
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hs
    (fun n => ⟨a.term P n,by simp [S]⟩) (hc 0).isCompact hc
  exact ⟨y,Set.mem_iInter.mp hy⟩

def limit (P : G) := (a.exists_limit P).choose
theorem close (P : G) (n : ℕ) : (p : ℤ_[p])^(n+2) ∣ a.limit P-a.term P n :=
  (a.exists_limit P).choose_spec n

theorem precision {P : G} {k : ℕ} (h : a.good P k) :
    (p : ℤ_[p])^(2*k+2) ∣ a.limit P-a.f P := by
  have h₀ : a.term P 0 = a.f P := by simpa using (a.term_eq P 0).symm
  have aux (n : ℕ) : (p : ℤ_[p])^(2*k+2) ∣ a.term P n-a.f P := by
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      have he := dvd_add ((pow_dvd_pow _ (show 2*k+2 ≤ 2*k+n+2 by omega)).trans (a.succ h n)) ih
      rw [sub_add_sub_cancel] at he
      exact he
  simpa only [sub_add_sub_cancel] using dvd_add (a.close P (2*k)) (aux (2*k))

theorem add_limit (P Q : G) : a.limit (P+Q) = a.limit P + a.limit Q := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,ker_toZModPow,Ideal.mem_span_singleton]
  have he := a.error (a.pow_good (a.all P) n) (a.pow_good (a.all Q) n)
  rw [← smul_add,term_eq,term_eq,term_eq,← mul_add,← mul_sub,
    show 2*(0+n)+3 = n+(n+3) by omega,pow_add] at he
  have hn : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hx := (mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp he
  have hm := dvd_sub (a.close (P+Q) n) (dvd_add (a.close P n) (a.close Q n))
  apply (pow_dvd_pow _ (show n ≤ n+2 by omega)).trans
  convert dvd_add hm ((pow_dvd_pow _ (show n+2 ≤ n+3 by omega)).trans hx) using 1
  ring

def hom : G →+ ℤ_[p] := AddMonoidHom.mk' a.limit a.add_limit

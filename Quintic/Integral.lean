module
public import Quintic.Output

/-! If a local ordinate has integral square, its two coefficients
are integral. Also record integrality of rational slope increments. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Local
open Log QuadraticAlgebra
variable (i : Case)

theorem two_unit : IsUnit (2 : Zp i) := by
  rw [← IsLocalRing.notMem_maximalIdeal,← PadicInt.ker_toZMod,RingHom.mem_ker,map_ofNat]
  exact p_odd i

theorem integral_sq {x : F i} {y : O i} (h : x^2 = incl i y) :
    ∃ z : O i, incl i z = x := by
  have h2 : ‖(2 : ℚ_[prime i])‖ = 1 := by
    have e := PadicInt.isUnit_iff.mp (two_unit i)
    rw [PadicInt.norm_def] at e; exact e
  have he : x.re^2 - (prime i : ℚ_[prime i])*x.im^2 = y.re := by
    have e := congrArg QuadraticAlgebra.re h
    rw [sq,re_mul] at e
    change _ = (y.re : ℚ_[prime i]) at e
    linear_combination e
  have hn : (QuadraticAlgebra.norm x)^2 = (↑(QuadraticAlgebra.norm y) : ℚ_[prime i]) := by
    rw [← map_pow,h]; simp [incl,QuadraticAlgebra.norm_def]
  have hu : ‖QuadraticAlgebra.norm x‖ ≤ 1 := by
    have hb := PadicInt.norm_le_one (QuadraticAlgebra.norm y)
    rw [PadicInt.norm_def,← hn,norm_pow] at hb
    nlinarith
  have ha : 2*x.re^2 = QuadraticAlgebra.norm x + (y.re : ℚ_[prime i]) := by
    rw [← he,QuadraticAlgebra.norm_def]; ring
  have hb : 2*((prime i : ℚ_[prime i])*x.im^2) =
      QuadraticAlgebra.norm x + -(y.re : ℚ_[prime i]) := by
    rw [← he,QuadraticAlgebra.norm_def]; ring
  have h' : ‖(y.re : ℚ_[prime i])‖ ≤ 1 := PadicInt.norm_le_one _
  have hr : ‖x.re‖ ≤ 1 := by
    have h₁ := (Padic.nonarchimedean (QuadraticAlgebra.norm x) (y.re : ℚ_[prime i])).trans
      (max_le hu h')
    rw [← ha,norm_mul,h2,one_mul,norm_pow] at h₁
    nlinarith
  have hi : ‖x.im‖ ≤ 1 := by
    have h₁ := (Padic.nonarchimedean (QuadraticAlgebra.norm x) (-(y.re : ℚ_[prime i]))).trans
      (max_le hu (by simpa using h'))
    rw [← hb,norm_mul,h2,one_mul,norm_mul,Padic.norm_p,norm_pow] at h₁
    have hp : (1:ℝ) < prime i := by exact_mod_cast (prime_prime i).one_lt
    rw [inv_mul_le_iff₀ (by linarith : (0:ℝ) < prime i)] at h₁
    have h₂ := (Padic.norm_le_pow_iff_norm_lt_pow_add_one x.im 0)
    simp only [zpow_zero,zero_add,zpow_one] at h₂
    apply h₂.mpr; nlinarith
  exact ⟨⟨⟨x.re,hr⟩,⟨x.im,hi⟩⟩,rfl⟩

theorem rational_int {z : ℚ} (h : 0 ≤ padicValRat (prime i) z) :
    ∃ t : Zp i, (t : ℚ_[prime i]) = z := by
  suffices hn : ‖(z : ℚ_[prime i])‖ ≤ 1 from ⟨⟨_,hn⟩,rfl⟩
  by_cases hz : (z : ℚ_[prime i]) = 0
  · simp [hz]
  rw [Padic.norm_eq_zpow_neg_valuation hz,Padic.valuation_ratCast]
  exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (prime_prime i).one_lt.le) (by omega)

theorem incl_cast {z : ℚ} {t : Zp i} (ht : (t : ℚ_[prime i]) = z) (j : Fin 3) :
    embed i j (z : K i) = incl i (C i t) := by
  rw [map_ratCast,← map_ratCast (algebraMap ℚ_[prime i] (F i)),← ht]
  ext <;> simp [incl,C]

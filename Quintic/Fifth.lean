module
public import Quintic.QuadraticClasses

/-! Extracting fifth roots in the imaginary quadratic integer rings. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Quadratic
open NumberField Case Ideal
open scoped QuadraticAlgebra nonZeroDivisors
variable {i : Case}

theorem unit_fifth (x : R i) (hx : IsUnit x) : x^5 = x := by
  have hu := Int.isUnit_iff.mp (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hx)
  rw [QuadraticAlgebra.norm_def] at hu
  have h : x.im = 0 := by
    by_contra hn
    have hi : 1 ≤ x.im^2 := by nlinarith [sq_pos_of_ne_zero hn]
    have hs := sq_nonneg (2*x.re+x.im)
    cases i <;> norm_num [coeff] at hu <;> rcases hu with hu|hu <;> nlinarith
  rw [h] at hu
  have he : x.re = 1 ∨ x.re = -1 := by
    simp at hu
    rcases hu with h|h
    · exact sq_eq_one_iff.mp (by rw [sq]; exact h)
    · nlinarith [mul_self_nonneg x.re]
  have : x = 1 ∨ x = -1 := by
    rcases he with he|he
    · left; ext <;> simp [he,h]
    · right; ext <;> simp [he,h]
  rcases this with rfl|rfl <;> norm_num

set_option maxHeartbeats 600000 in
theorem fifth_root {x y z : R i} (hc : IsCoprime x y) (he : x*y = z^5) :
    ∃ a : R i, a^5 = x := by
  by_cases hx : x = 0
  · exact ⟨0,by rw [hx]; norm_num⟩
  let φ := (equiv i).toRingHom
  have hp := (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc.map φ)
  have hg : IsUnit (gcd (span {φ x}) (span {φ y})) := by
    rwa [Ideal.isUnit_iff,Ideal.gcd_eq_sup,← Ideal.isCoprime_iff_sup_eq]
  have h : span {φ x}*span {φ y} = span {φ z}^5 := by
    rw [Ideal.span_singleton_mul_span_singleton,← map_mul,he,map_pow,Ideal.span_singleton_pow]
  obtain ⟨I,hI⟩ := exists_eq_pow_of_mul_eq_pow hg h
  have hI0 : I ∈ (Ideal (𝓞 (E i)))⁰ := by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro e
    rw [e,zero_pow (by decide : 5 ≠ 0)] at hI
    exact hx ((map_eq_zero_iff φ (equiv i).injective).mp (Ideal.span_singleton_eq_bot.mp hI))
  have hc5 : ClassGroup.mk0 ⟨I,hI0⟩ ^ 5 = 1 := by
    rw [← map_pow]
    have hI5 : (I^5) ∈ (Ideal (𝓞 (E i)))⁰ := pow_mem hI0 _
    refine (ClassGroup.mk0_eq_one_iff hI5).mpr ?_
    exact ⟨φ x,hI.symm⟩
  obtain ⟨a,ha⟩ := (ClassGroup.mk0_eq_one_iff hI0).mp (no_five_torsion _ hc5)
  change I = span {a} at ha
  rw [ha,Ideal.span_singleton_pow,Ideal.span_singleton_eq_span_singleton] at hI
  obtain ⟨u,hu⟩ := hI.symm
  let ψ := (equiv i).symm
  refine ⟨ψ a * ψ (u : 𝓞 (E i)), ?_⟩
  rw [mul_pow,unit_fifth _ (u.isUnit.map ψ),← map_pow,← map_mul,hu]
  exact (equiv i).symm_apply_apply x

end Beal.Quintic.Quadratic

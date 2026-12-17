module
public import Quintic.Ramification

/-! The Dickson equation for the trace is Eisenstein at two. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic
open NumberField Polynomial

def tracePoly (V Z : ℕ) : ℤ[X] :=
  X^5 - C (5*(Z:ℤ))*X^3 + C (5*(Z:ℤ)^2)*X - C (2*(V:ℤ)^2)

def TraceEq {R : Type*} [CommRing R] (V Z : ℕ) (t : R) : Prop :=
  t^5 - 5*Z*t^3 + 5*(Z:R)^2*t = 2*(V:R)^2

variable (V Z : ℕ)

theorem traceCoeff (n : ℕ) : (tracePoly V Z).coeff n =
    (if 5 = n then 1 else 0) - (5*Z : ℤ)*(if 3 = n then 1 else 0) +
    (5*(Z:ℤ)^2)*(if 1 = n then 1 else 0) - (if n = 0 then 2*(V:ℤ)^2 else 0) := by
  simp only [tracePoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow, coeff_C]
  simp [eq_comm]

theorem traceLeading : (tracePoly V Z).coeff 5 = 1 := by
  norm_num [traceCoeff]

theorem traceDegree : (tracePoly V Z).natDegree = 5 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [traceLeading]; decide)
  rw [tracePoly]; compute_degree!

theorem traceMonic : (tracePoly V Z).Monic := by
  rw [Monic.def, leadingCoeff, traceDegree, traceLeading]

theorem traceIrred (hv : Odd V) (hz : Even Z) : Irreducible (tracePoly V Z) := by
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr (by norm_num)
  apply irreducible_of_eisenstein_criterion hP _ _ _ _ (traceMonic V Z).isPrimitive
  · rw [(traceMonic V Z).leadingCoeff, Ideal.mem_span_singleton]; norm_num
  · intro n hn
    rw [coe_lt_degree, traceDegree] at hn
    rw [Ideal.mem_span_singleton]
    obtain ⟨z,rfl⟩ := hz
    interval_cases n <;>
      norm_num [traceCoeff]
    all_goals first | (refine ⟨10*z^2, ?_⟩; ring1) | (refine ⟨5*z, ?_⟩; ring1)
  · rw [← natDegree_pos_iff_degree_pos, traceDegree]; decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    obtain ⟨v,rfl⟩ := hv
    norm_num [traceCoeff]
    intro hd
    obtain ⟨b,hb⟩ := hd
    ring_nf at hb
    omega

variable {V Z} {i : Case}

theorem trace_aeval {t : K i} (he : TraceEq V Z t) :
    aeval t (tracePoly V Z) = 0 := by
  simp only [tracePoly, map_sub, map_mul, map_pow, map_add, aeval_X,
    map_ofNat, map_natCast]
  exact sub_eq_zero.mpr he

theorem trace_integral {t : K i} (he : TraceEq V Z t) : IsIntegral ℤ t :=
  ⟨_,traceMonic V Z, trace_aeval he⟩

theorem trace_norm {t : 𝓞 (K i)} (hv : Odd V) (hz : Even Z) (he : TraceEq V Z t) :
    N t = 2*V^2 := by
  let f := (tracePoly V Z).map (algebraMap ℤ ℚ)
  have hm : f.Monic := (traceMonic V Z).map _
  have hd : f.natDegree = 5 := by
    unfold f; rw [(traceMonic V Z).natDegree_map, traceDegree]
  have : Fact (Irreducible f) :=
    ⟨(traceMonic V Z).isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp
      (traceIrred V Z hv hz)⟩
  have he' : TraceEq V Z (t : K i) := by
    have h := congrArg (algebraMap (𝓞 (K i)) (K i)) he
    simp only [map_sub,map_add,map_mul,map_pow,map_natCast,map_ofNat] at h
    exact h
  have hf : aeval (t : K i) f = 0 := by
    unfold f; rw [aeval_map_algebraMap]; exact trace_aeval he'
  let φ := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (K i)) (t : K i) hf
  have hdim : Module.finrank ℚ (AdjoinRoot f) = Module.finrank ℚ (K i) := by
    rw [dim, AdjoinRoot.finrank_eq_natDegree hm.ne_zero,hd]
  let e := AlgEquiv.ofBijective φ ⟨φ.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := φ.toLinearMap)).mp φ.injective⟩
  have hnorm := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
    (AdjoinRoot.powerBasis hm.ne_zero)
  rw [AdjoinRoot.powerBasis_dim, hd, AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hm.ne_zero,
    hm.leadingCoeff, inv_one, map_one, mul_one, ← Algebra.norm_eq_of_algEquiv e,
    show e (AdjoinRoot.root f) = (t : K i) from AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ (K i)) (t : K i) hf] at hnorm
  have hn : Algebra.norm ℤ t = 2*(V:ℤ)^2 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int,hnorm]
    norm_num [f, coeff_map, traceCoeff]
  rw [N, Ideal.absNorm_span_singleton, hn]
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; rfl

end Beal.Quintic

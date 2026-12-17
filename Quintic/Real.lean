module
public import Quintic.Cover

/-! Real obstructions for the quartics. The intervals have integer
endpoints after scaling. Only existence of a root in each interval is used. -/
@[expose] public section
namespace Beal.Quintic.Descent
open NumberField Case Polynomial

def S : ℤ := 10^50

def scaledEval (v : Vec) (n : ℤ) :=
  v.a*S^4 + v.b*S^3*n + v.c*S^2*n^2 + v.d*S*n^3 + v.e*n^4

def deltaEval (i : Case) (n : ℤ) := n^5-S*scaledEval (rel i) n

def crosses (i : Case) (n : ℤ) : Bool :=
  decide (deltaEval i n * deltaEval i (n+1) < 0)

def coeff1 (v : Vec) (n : ℤ) :=
  v.b*S^3+2*v.c*S^2*n+3*v.d*S*n^2+4*v.e*n^3
def coeff2 (v : Vec) (n : ℤ) := v.c*S^2+3*v.d*S*n+6*v.e*n^2
def coeff3 (v : Vec) (n : ℤ) := v.d*S+4*v.e*n

def negative (v : Vec) (n : ℤ) : Bool :=
  decide (scaledEval v n + |coeff1 v n| + |coeff2 v n| + |coeff3 v n| + |v.e| < 0)

def intervals : Case → List ℤ
  | p31 => [-265723675746651940509718221325846791476582072286401,
      -174276976509748671839736482724035429933317096564585,
      10050713282761679910176168567306690573497247006918,
      158014580807060241129570260324412844628796673433245,
      271935358166578691309708275158162686207605248410820]
  | p71 => [-499758403808201327304484771643117089267994862188129,
      -231697401626200564632761201448723257785958240278409,
      -229339813461057928141697108511462634761527047470532,
      -145060818768412860975207904543964930702536271309607,
      1105856437663872681054150986147267912518016421246675]

def signedD (i : Case) (dual : Bool) : Vec :=
  mulV i ⟨if dual then 5 else -10,0,0,0,0⟩ (dVec i)

def realBad (i : Case) (dual : Bool) (t : Vec) : Bool :=
  (intervals i).any fun n => negative (signedD i dual) n && negative t n

theorem crossed (i : Case) : (intervals i).all (crosses i) := by
  cases i <;> decide +kernel

noncomputable section
theorem Spos : (0 : ℝ) < S := by norm_num [S]

theorem scaled_eq (i : Case) (n : ℤ) :
    (S : ℝ)^5 * aeval ((n : ℝ)/S) (smallPoly i) = (deltaEval i n : ℝ) := by
  have hs := Spos
  cases i <;> simp only [smallPoly,deltaEval,scaledEval,rel,map_add,map_sub,map_mul,map_pow,
    map_ofNat,aeval_X] <;> push_cast <;> field_simp <;> ring

theorem root_between (i : Case) (n : ℤ) (hc : crosses i n) :
    ∃ x : ℝ, 0 ≤ (S : ℝ)*x-n ∧ (S : ℝ)*x-n ≤ 1 ∧ aeval x (smallPoly i) = 0 := by
  let f (x : ℝ) := (S : ℝ)^5 * aeval x (smallPoly i)
  have hf : Continuous f := continuous_const.mul (smallPoly i).continuous_aeval
  have hs := Spos
  have h := of_decide_eq_true hc
  have hm : f ((n : ℝ)/S)*f (((n+1 : ℤ) : ℝ)/S) < 0 := by
    unfold f; rw [scaled_eq,scaled_eq]; exact_mod_cast h
  have hab : (n : ℝ)/S ≤ ((n+1 : ℤ) : ℝ)/S :=
    div_le_div_of_nonneg_right (by push_cast; linarith) hs.le
  have hz : 0 ∈ f '' Set.Icc ((n : ℝ)/S) (((n+1 : ℤ) : ℝ)/S) := by
    rcases mul_neg_iff.mp hm with h|h
    · exact intermediate_value_Icc' hab hf.continuousOn ⟨h.2.le,h.1.le⟩
    · exact intermediate_value_Icc hab hf.continuousOn ⟨h.1.le,h.2.le⟩
  obtain ⟨x,⟨hl,hu⟩,he⟩ := hz
  rw [div_le_iff₀ hs] at hl
  rw [le_div_iff₀ hs] at hu
  push_cast at hu
  exact ⟨x,by nlinarith,by nlinarith,(mul_eq_zero.mp he).resolve_left (by positivity)⟩

theorem sign_of_negative (v : Vec) (n : ℤ) (hv : negative v n) (x : ℝ)
    (hl : 0 ≤ (S : ℝ)*x-n) (hu : (S : ℝ)*x-n ≤ 1) : v.atRoot x < 0 := by
  let z := (S : ℝ)*x-n
  have h (a : ℤ) (k : ℕ) : (a : ℝ)*z^k ≤ (↑|a| : ℝ) := by
    rw [Int.cast_abs]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hl k)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hl hu))
  have he : (S : ℝ)^4*v.atRoot x = ↑(scaledEval v n) + ↑(coeff1 v n)*z^1 +
      ↑(coeff2 v n)*z^2 + ↑(coeff3 v n)*z^3 + (v.e : ℝ)*z^4 := by
    unfold Vec.atRoot scaledEval coeff1 coeff2 coeff3 z; push_cast; ring
  have hn : (scaledEval v n : ℝ) + ↑|coeff1 v n| + ↑|coeff2 v n| + ↑|coeff3 v n| +
      ↑|v.e| < 0 := by exact_mod_cast of_decide_eq_true hv
  apply neg_of_mul_neg_right _ (pow_nonneg Spos.le 4)
  rw [he]
  linarith only [hn,h (coeff1 v n) 1,h (coeff2 v n) 2,h (coeff3 v n) 3,h v.e 4]

theorem quartic_sign {dual : Bool} {t d : ℝ} (ht : t < 0)
    (hd : (if dual then 5 else -10)*d < 0) : ¬ Cover dual t d := by
  rintro ⟨r,s,w,hc,he⟩
  have hd' : d ≠ 0 := by intro h; rw [h,mul_zero] at hd; exact lt_irrefl _ hd
  have ha : 0 ≤ (if dual then 5 else -10)*(t*r^2)*(d*s^2) := by
    rw [show (if dual then (5 : ℝ) else -10)*(t*r^2)*(d*s^2) =
        ((if dual then 5 else -10)*d*t)*r^2*s^2 by ring]
    exact mul_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hd.le ht.le)
      (sq_nonneg _)) (sq_nonneg _)
  apply (sq_nonneg w).not_gt
  rw [he,quartic]
  apply mul_neg_of_neg_of_pos ht
  rcases hc.ne_zero_or_ne_zero with h|h
  · have hp := sq_pos_of_ne_zero (mul_ne_zero ht.ne (pow_ne_zero 2 h))
    linarith only [hp,ha,sq_nonneg (d*s^2)]
  · have hp := sq_pos_of_ne_zero (mul_ne_zero hd' (pow_ne_zero 2 h))
    linarith only [hp,ha,sq_nonneg (t*r^2)]

theorem real_obstruction {i : Case} {dual : Bool} {t : Vec} (hb : realBad i dual t) :
    ¬ Cover dual (t.atRoot (rootInt i)) ((dVec i).atRoot (rootInt i)) := by
  intro hc
  obtain ⟨n,hn,hs⟩ := List.any_eq_true.mp hb
  obtain ⟨x,hl,hu,hx⟩ := root_between i n (List.all_eq_true.mp (crossed i) n hn)
  let φ : L i →ₐ[ℚ] ℝ := AdjoinRoot.liftAlgHom (h i) (Algebra.ofId ℚ _) x
    (by change aeval x (h i) = 0; rw [h,aeval_map_algebraMap,hx])
  let ψ := φ.toRingHom.comp (algebraMap (𝓞 (L i)) (L i))
  have hψ : ψ (rootInt i) = x := by
    change φ (AdjoinRoot.root (h i)) = x
    exact AdjoinRoot.liftAlgHom_root (h i) (Algebra.ofId ℚ _) x
      (by change aeval x (h i) = 0; rw [h,aeval_map_algebraMap,hx])
  have hc' := transfer ψ hc
  rw [Vec.map_atRoot,Vec.map_atRoot,hψ] at hc'
  simp only [Bool.and_eq_true] at hs
  obtain ⟨hd,ht⟩ := hs
  have he : (signedD i dual).atRoot x =
      (if dual then 5 else -10)*(dVec i).atRoot x := by
    rw [← hψ,← Vec.map_atRoot,signedD,eval_mulV (rootInt_rel i),map_mul,Vec.map_atRoot,
      Vec.map_atRoot]
    cases dual <;> simp [Vec.atRoot]
  have hd' := sign_of_negative _ _ hd x hl hu
  rw [he] at hd'
  exact quartic_sign (sign_of_negative _ _ ht x hl hu) hd' hc'

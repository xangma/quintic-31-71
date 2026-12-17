module
public import Quintic.Sieve

/-! Real obstruction via rational linear functionals. The two vectors
represent a common multiple of the coefficients L and M of the trace. -/
@[expose] public section
namespace Beal.Quintic
open NumberField Case

def leftVec : Case → Vec
  | p31 => ⟨8,0,-8,0,1⟩
  | p71 => ⟨9368,11364,3672,110,-49⟩

def rightVec : Case → Vec
  | p31 => ⟨8,-16,-8,0,1⟩
  | p71 => ⟨141432,175156,57656,1798,-773⟩

def scale : Case → ℕ
  | p31 => 4
  | p71 => 32

def dot (w v : Vec) : ℤ := w.a*v.a+w.b*v.b+w.c*v.c+w.d*v.d+w.e*v.e

noncomputable section
variable (i : Case)

def left := (leftVec i).atRoot (α i) / (scale i : L i)
def right := (rightVec i).atRoot (α i) / (scale i : L i)

def functional (w : Vec) : L i →ₗ[ℚ] ℚ :=
  ∑ j : Fin 5, (w.get j : ℚ) • (basis i).coord j

theorem eval_functional (w v : Vec) :
    functional i w (v.atRoot (α i)) = (dot w v : ℚ) := by
  simp only [functional, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.Basis.coord_apply, repr_eq, smul_eq_mul]
  simp [Fin.sum_univ_succ, Vec.get, dot, add_assoc]

theorem annihilate (w v : Vec) (h : dot w v = 0) (a : ℚ) :
    functional i w (v.atRoot (α i) / (scale i : L i) * (a : L i)) = 0 := by
  have he : v.atRoot (α i) / (scale i : L i) * (a : L i) =
      (a / (scale i : ℚ)) • v.atRoot (α i) := by
    simp [Algebra.smul_def]
    ring
  rw [he,map_smul,eval_functional,h]; simp

def coord (r : L i) (j : Fin 5) := (basis i).repr r j

theorem expand (r : L i) : (∑ j : Fin 5, coord i r j • α i ^ (j : ℕ)) = r := by
  simp_rw [← basis_eq]; exact (basis i).sum_repr r

def form (s : ℕ → ℤ) (x : Fin 5 → ℚ) :=
  ∑ j : Fin 5, ∑ k : Fin 5, x j * (x k * (s (j.val+k.val) : ℚ))

theorem sum_eq (w u : Vec) (r : L i) :
    functional i w (u.atRoot (α i) * r^2) =
      form (fun n => dot w (col i u n)) (coord i r) := by
  rw [sq, ← expand i r]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul, ← pow_add, ← col_eq, eval_functional]
  rw [expand]; rfl

theorem obstruction (w u : Vec) (hL : dot w (leftVec i) = 0)
    (hM : dot w (rightVec i) = 0)
    (pos : ∀ x, form (fun n => dot w (col i u n)) x = 0 → ∀ j, x j = 0)
    (A B : ℚ) (r : L i)
    (h : 2*(left i * (A : L i) + right i * (B : L i)) = u.atRoot (α i)*r^2) :
    r = 0 := by
  have he : functional i w (u.atRoot (α i)*r^2) = 0 := by
    rw [← h, two_mul, map_add, map_add, left, right,
        annihilate i w _ hL A, annihilate i w _ hM B, add_zero, add_zero]
  rw [sum_eq] at he
  exact (expand i r).symm.trans (by simp [pos _ he])

theorem sum_zero (a b c d e : ℚ) (h : 0 < a) (h' : 0 < b)
    (h'' : 0 < c) (h''' : 0 < d) (h'''' : 0 < e) (v w x y z : ℚ)
    (he : a*v^2+b*w^2+c*x^2+d*y^2+e*z^2 = 0) :
    v = 0 ∧ w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  have aux (k t s : ℚ) (hk : 0 < k) (hs : 0 ≤ s) (ht : s+k*t^2 = 0) : s = 0 ∧ t = 0 := by
    obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg hs (by positivity)).mp ht
    exact ⟨h1,eq_zero_of_pow_eq_zero (mul_eq_zero.mp h2 |>.resolve_left hk.ne')⟩
  obtain ⟨h4,rfl⟩ := aux e z (a*v^2+b*w^2+c*x^2+d*y^2) h'''' (by positivity) he
  obtain ⟨h3,rfl⟩ := aux d y (a*v^2+b*w^2+c*x^2) h''' (by positivity) h4
  obtain ⟨h2,rfl⟩ := aux c x (a*v^2+b*w^2) h'' (by positivity) h3
  obtain ⟨h1,rfl⟩ := aux b w (a*v^2) h' (by positivity) h2
  exact ⟨eq_zero_of_pow_eq_zero (mul_eq_zero.mp h1 |>.resolve_left h.ne'),rfl,rfl,rfl,rfl⟩

theorem form_eq (s : ℕ → ℤ) (x : Fin 5 → ℚ) :
    form s x =
    (s 0 : ℚ)*x 0^2 + 2*s 1*x 0*x 1 + s 2*(2*x 0*x 2+x 1^2) +
    2*s 3*(x 0*x 3+x 1*x 2) + s 4*(2*x 0*x 4+2*x 1*x 3+x 2^2) +
    2*s 5*(x 1*x 4+x 2*x 3) + s 6*(2*x 2*x 4+x 3^2) +
    2*s 7*x 3*x 4 + s 8*x 4^2 := by
  norm_num [form, Fin.sum_univ_succ]; ring

theorem exclude31_0 (A B : ℚ) (r : L p31)
    (h : 2*(left p31 * (A : L p31) + right p31 * (B : L p31)) =
      (unitVec p31 0).atRoot (α p31)*r^2) : r = 0 := by
  refine obstruction p31 ⟨1,0,2,-1,8⟩ _ (by decide +kernel) (by decide +kernel) ?_ A B r h
  intro x hx j
  rw [form_eq] at hx
  let s := fun n => dot ⟨1,0,2,-1,8⟩ (col p31 (unitVec p31 0) n)
  have e := sum_zero 574 287 41 2 13860
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((1)*x 0 + (2)*x 2 + (-1)*x 3 + (8)*x 4)
    ((2)*x 1 + (-1)*x 2 + (8)*x 3 + (-8)*x 4)
    ((7)*x 2 + (-4)*x 3 + (40)*x 4)
    ((41)*x 3 + (-32)*x 4)
    ((1)*x 4)
    (by
      have h0 : s 0 = 1 := by decide +kernel
      have h1 : s 1 = 0 := by decide +kernel
      have h2 : s 2 = 2 := by decide +kernel
      have h3 : s 3 = -1 := by decide +kernel
      have h4 : s 4 = 8 := by decide +kernel
      have h5 : s 5 = -8 := by decide +kernel
      have h6 : s 6 = 40 := by decide +kernel
      have h7 : s 7 = -56 := by decide +kernel
      have h8 : s 8 = 238 := by decide +kernel
      dsimp only [s] at h0 h1 h2 h3 h4 h5 h6 h7 h8
      rw [h0,h1,h2,h3,h4,h5,h6,h7,h8] at hx
      push_cast at hx
      linear_combination 574 * hx)
  obtain ⟨e0,e1,e2,e3,e4⟩ := e
  fin_cases j <;> simp <;> linarith

theorem exclude31_3 (A B : ℚ) (r : L p31)
    (h : 2*(left p31 * (A : L p31) + right p31 * (B : L p31)) =
      (unitVec p31 3).atRoot (α p31)*r^2) : r = 0 := by
  refine obstruction p31 ⟨0,0,1,1,8⟩ _ (by decide +kernel) (by decide +kernel) ?_ A B r h
  intro x hx j
  rw [form_eq] at hx
  let s := fun n => dot ⟨0,0,1,1,8⟩ (col p31 (unitVec p31 3) n)
  have e := sum_zero 680 170 17 5 432
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((1)*x 0 + (1)*x 1 + (5)*x 2 + (7)*x 3 + (36)*x 4)
    ((4)*x 1 + (2)*x 2 + (29)*x 3 + (16)*x 4)
    ((20)*x 2 + (5)*x 3 + (148)*x 4)
    ((17)*x 3 + (28)*x 4)
    ((1)*x 4)
    (by
      have h0 : s 0 = 1 := by decide +kernel
      have h1 : s 1 = 1 := by decide +kernel
      have h2 : s 2 = 5 := by decide +kernel
      have h3 : s 3 = 7 := by decide +kernel
      have h4 : s 4 = 36 := by decide +kernel
      have h5 : s 5 = 52 := by decide +kernel
      have h6 : s 6 = 262 := by decide +kernel
      have h7 : s 7 = 390 := by decide +kernel
      have h8 : s 8 = 1914 := by decide +kernel
      dsimp only [s] at h0 h1 h2 h3 h4 h5 h6 h7 h8
      rw [h0,h1,h2,h3,h4,h5,h6,h7,h8] at hx
      push_cast at hx
      linear_combination 680 * hx)
  obtain ⟨e0,e1,e2,e3,e4⟩ := e
  fin_cases j <;> simp <;> linarith

theorem exclude31_27 (A B : ℚ) (r : L p31)
    (h : 2*(left p31 * (A : L p31) + right p31 * (B : L p31)) =
      (unitVec p31 27).atRoot (α p31)*r^2) : r = 0 := by
  refine obstruction p31 ⟨-1,0,-1,2,0⟩ _ (by decide +kernel) (by decide +kernel) ?_ A B r h
  intro x hx j
  rw [form_eq] at hx
  let s := fun n => dot ⟨-1,0,-1,2,0⟩ (col p31 (unitVec p31 27) n)
  have e := sum_zero 9411936591135 1097857995 1931735 968749 77829750940779
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((113)*x 0 + (-270)*x 1 + (721)*x 2 + (-1914)*x 3 + (5090)*x 4)
    ((8573)*x 1 + (-21612)*x 2 + (58390)*x 3 + (-152782)*x 4)
    ((64221)*x 2 + (8312)*x 3 + (468562)*x 4)
    ((34190)*x 3 + (-53333)*x 4)
    ((1)*x 4)
    (by
      have h0 : s 0 = 113 := by decide +kernel
      have h1 : s 1 = -270 := by decide +kernel
      have h2 : s 2 = 721 := by decide +kernel
      have h3 : s 3 = -1914 := by decide +kernel
      have h4 : s 4 = 5090 := by decide +kernel
      have h5 : s 5 = -13514 := by decide +kernel
      have h6 : s 6 = 35940 := by decide +kernel
      have h7 : s 7 = -95418 := by decide +kernel
      have h8 : s 8 = 253772 := by decide +kernel
      dsimp only [s] at h0 h1 h2 h3 h4 h5 h6 h7 h8
      rw [h0,h1,h2,h3,h4,h5,h6,h7,h8] at hx
      push_cast at hx
      linear_combination 1063548834798255 * hx)
  obtain ⟨e0,e1,e2,e3,e4⟩ := e
  fin_cases j <;> simp <;> linarith

theorem exclude71_0 (A B : ℚ) (r : L p71)
    (h : 2*(left p71 * (A : L p71) + right p71 * (B : L p71)) =
      (unitVec p71 0).atRoot (α p71)*r^2) : r = 0 := by
  refine obstruction p71 ⟨2,-4,9,-21,82⟩ _ (by decide +kernel) (by decide +kernel) ?_ A B r h
  intro x hx j
  rw [form_eq] at hx
  let s := fun n => dot ⟨2,-4,9,-21,82⟩ (col p71 (unitVec p71 0) n)
  have e := sum_zero 1542645 3085290 23733 2 436540
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((2)*x 0 + (-4)*x 1 + (9)*x 2 + (-21)*x 3 + (82)*x 4)
    ((1)*x 1 + (-3)*x 2 + (40)*x 3 + (96)*x 4)
    ((65)*x 2 + (293)*x 3 + (5530)*x 4)
    ((23733)*x 3 + (54680)*x 4)
    ((1)*x 4)
    (by
      have h0 : s 0 = 2 := by decide +kernel
      have h1 : s 1 = -4 := by decide +kernel
      have h2 : s 2 = 9 := by decide +kernel
      have h3 : s 3 = -21 := by decide +kernel
      have h4 : s 4 = 82 := by decide +kernel
      have h5 : s 5 = -68 := by decide +kernel
      have h6 : s 6 = 2846 := by decide +kernel
      have h7 : s 7 = 16284 := by decide +kernel
      have h8 : s 8 = 249754 := by decide +kernel
      dsimp only [s] at h0 h1 h2 h3 h4 h5 h6 h7 h8
      rw [h0,h1,h2,h3,h4,h5,h6,h7,h8] at hx
      push_cast at hx
      linear_combination 3085290 * hx)
  obtain ⟨e0,e1,e2,e3,e4⟩ := e
  fin_cases j <;> simp <;> linarith

theorem exclude71_3 (A B : ℚ) (r : L p71)
    (h : 2*(left p71 * (A : L p71) + right p71 * (B : L p71)) =
      (unitVec p71 3).atRoot (α p71)*r^2) : r = 0 := by
  refine obstruction p71 ⟨0,0,3,13,254⟩ _ (by decide +kernel) (by decide +kernel) ?_ A B r h
  intro x hx j
  rw [form_eq] at hx
  let s := fun n => dot ⟨0,0,3,13,254⟩ (col p71 (unitVec p71 3) n)
  have e := sum_zero 59504214 19834738 38291 3 15540
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((1)*x 0 + (-2)*x 1 + (7)*x 2 + (-13)*x 3 + (222)*x 4)
    ((3)*x 1 + (1)*x 2 + (196)*x 3 + (1210)*x 4)
    ((518)*x 2 + (2375)*x 3 + (44162)*x 4)
    ((38291)*x 3 + (88714)*x 4)
    ((1)*x 4)
    (by
      have h0 : s 0 = 1 := by decide +kernel
      have h1 : s 1 = -2 := by decide +kernel
      have h2 : s 2 = 7 := by decide +kernel
      have h3 : s 3 = -13 := by decide +kernel
      have h4 : s 4 = 222 := by decide +kernel
      have h5 : s 5 = 766 := by decide +kernel
      have h6 : s 6 = 16678 := by decide +kernel
      have h7 : s 7 = 143832 := by decide +kernel
      have h8 : s 8 = 1792722 := by decide +kernel
      dsimp only [s] at h0 h1 h2 h3 h4 h5 h6 h7 h8
      rw [h0,h1,h2,h3,h4,h5,h6,h7,h8] at hx
      push_cast at hx
      linear_combination 59504214 * hx)
  obtain ⟨e0,e1,e2,e3,e4⟩ := e
  fin_cases j <;> simp <;> linarith

theorem exclude71_20 (A B : ℚ) (r : L p71)
    (h : 2*(left p71 * (A : L p71) + right p71 * (B : L p71)) =
      (unitVec p71 20).atRoot (α p71)*r^2) : r = 0 := by
  refine obstruction p71 ⟨-2,3,-4,-23,-38⟩ _ (by decide +kernel) (by decide +kernel) ?_ A B r h
  intro x hx j
  rw [form_eq] at hx
  let s := fun n => dot ⟨-2,3,-4,-23,-38⟩ (col p71 (unitVec p71 20) n)
  have e := sum_zero 278752622989555 13921621285 47992945 6026923 180944800545526948
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((602)*x 0 + (-915)*x 1 + (1424)*x 2 + (-2289)*x 3 + (3844)*x 4)
    ((20023)*x 1 + (-75018)*x 2 + (219653)*x 3 + (-526976)*x 4)
    ((174626)*x 2 + (1272227)*x 3 + (15969182)*x 4)
    ((159445)*x 3 + (453202)*x 4)
    ((1)*x 4)
    (by
      have h0 : s 0 = 602 := by decide +kernel
      have h1 : s 1 = -915 := by decide +kernel
      have h2 : s 2 = 1424 := by decide +kernel
      have h3 : s 3 = -2289 := by decide +kernel
      have h4 : s 4 = 3844 := by decide +kernel
      have h5 : s 5 = -6718 := by decide +kernel
      have h6 : s 6 = 13170 := by decide +kernel
      have h7 : s 7 = -18406 := by decide +kernel
      have h8 : s 8 = 120526 := by decide +kernel
      dsimp only [s] at h0 h1 h2 h3 h4 h5 h6 h7 h8
      rw [h0,h1,h2,h3,h4,h5,h6,h7,h8] at hx
      push_cast at hx
      linear_combination 167809079039712110 * hx)
  obtain ⟨e0,e1,e2,e3,e4⟩ := e
  fin_cases j <;> simp <;> linarith

/-- The real and dyadic obstructions combined, with indices as in the paper. -/
theorem select_unit (A B : ℚ) (r : L i) (hr : r ≠ 0) (m : Fin 32) (j : Fin 4)
    (hc : candidate i m j)
    (he : 2*(left i * (A : L i) + right i * (B : L i)) =
      (unitVec i m).atRoot (α i)*r^2) :
    m = (match i with | p31 => 24 | p71 => 23) ∧ j = 1 := by
  cases i <;> unfold candidate at hc
  · rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (hr (exclude31_0 A B r he)).elim
    · exact (hr (exclude31_3 A B r he)).elim
    · exact ⟨rfl,rfl⟩
    · exact (hr (exclude31_27 A B r he)).elim
  · rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (hr (exclude71_0 A B r he)).elim
    · exact (hr (exclude71_3 A B r he)).elim
    · exact (hr (exclude71_20 A B r he)).elim
    · exact ⟨rfl,rfl⟩

end
end Beal.Quintic

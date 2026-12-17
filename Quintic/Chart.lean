module
public import Quintic.Chord

/-! The subgroup on which t and 1/x are integral, together with its
additive logarithm. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Log.Model
open WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type*} [Field F] {p : ℕ} {W : Affine F} (M : Model p W)

def graph : W.Point → M.R → Prop
  | .zero, t => t = 0
  | .some x y _, t => ∃ P : M.Chart x y, P.t = t

variable {M}

theorem unique {P : W.Point} {t u : M.R} (ht : M.graph P t) (hu : M.graph P u) : t = u := by
  cases P
  · exact ht.trans hu.symm
  · obtain ⟨P,rfl⟩ := ht
    obtain ⟨Q,rfl⟩ := hu
    exact Subtype.ext (P.t_eq.trans Q.t_eq.symm)

theorem eqn {x y : F} (M : Model p W) (h : W.Nonsingular x y) :
    y^2 = x*(x^2+(M.A:F)*x+(M.B:F)) := by
  have h' := (W.equation_iff x y).mp h.1
  have ha : W.a₂ = (M.A:F) := by simp [M.a₂,A]
  have hb : W.a₄ = (M.B:F) := by simp [M.a₄,B]
  rw [M.a₁,ha,M.a₃,hb,M.a₆] at h'
  linear_combination h'

theorem graph_neg {P : W.Point} {t : M.R} (ht : M.graph P t) : M.graph (-P) (-t) := by
  rcases P with _|⟨x,y,h⟩
  · change t = 0 at ht; change -t = 0; simp [ht]
  obtain ⟨Q,rfl⟩ := ht
  rw [Point.neg_some]
  refine ⟨⟨Q.u,-Q.t,Q.inv,?_,?_⟩,rfl⟩
  · simp [negY,M.a₁,M.a₃,Q.param]
  · simp [negY,M.a₁,M.a₃,Q.eqn]

variable [DecidableEq F]
theorem graph_add {P Q : W.Point} {t u : M.R} (ht : M.graph P t) (hu : M.graph Q u) :
    ∃ v m : M.R, M.graph (P+Q) v ∧ (p:M.R) ∣ m-(t^2+t*u+u^2) ∧
      v-t-u = -(M.A+2*M.B*m)*t*u*v := by
  rcases P with _|⟨x,y,h⟩
  · change t = 0 at ht
    subst t; exact ⟨u,u^2,hu,by simp,by ring⟩
  rcases Q with _|⟨X,Y,H⟩
  · change u = 0 at hu
    subst u; exact ⟨t,t^2,ht,by simp,by ring⟩
  obtain ⟨P,rfl⟩ := ht
  obtain ⟨Q,rfl⟩ := hu
  by_cases he : x = X ∧ y = W.negY X Y
  · have hu : P.t = -Q.t := by
      apply Subtype.ext
      change (P.t:F) = -(Q.t:F)
      rw [P.t_eq,Q.t_eq,he.1,he.2]; simp [negY,M.a₁,M.a₃,neg_div,div_neg]
    rw [Point.add_of_Y_eq he.1 he.2]
    exact ⟨0,P.t^2+P.t*Q.t+Q.t^2,rfl,by simp,by rw [hu]; ring⟩
  have hl := find_line W M.a₁ M.a₃ M.a₆ h.1 H.1 he
  rw [show W.a₂ = (M.A:F) by simp [M.a₂,A],show W.a₄ = (M.B:F) by simp [M.a₄,B]] at hl
  obtain ⟨m,v,w,hm,hv,hw,hc⟩ := chord_data P Q hl
  rw [Point.add_some he]
  exact ⟨w,m,⟨⟨v,w,hv,hw,M.eqn (nonsingular_add h H he)⟩,rfl⟩,hm,hc⟩

variable (M)
def subgroup : AddSubgroup W.Point where
  carrier := {P | ∃ t, M.graph P t}
  zero_mem' := ⟨0,rfl⟩
  add_mem' := by
    rintro _ _ ⟨_,ht⟩ ⟨_,hu⟩
    obtain ⟨v,_,hv,_⟩ := graph_add ht hu
    exact ⟨v,hv⟩
  neg_mem' := by
    rintro _ ⟨_,ht⟩; exact ⟨_,graph_neg ht⟩

lemma exists_param (P : M.subgroup) : ∃ t, M.graph P.val t := P.property

def param : Parameter p M.R M.subgroup where
  a := M.a
  b := M.b
  t P := (M.exists_param P).choose
  zero := unique (M.exists_param 0).choose_spec (show M.graph 0 0 from rfl)
  chord P Q := by
    obtain ⟨v,m,hv,hm,he⟩ := graph_add (M.exists_param P).choose_spec (M.exists_param Q).choose_spec
    rw [unique (M.exists_param (P+Q)).choose_spec hv]
    exact ⟨m,hm,by simpa only [A,B,mul_assoc] using he⟩

theorem param_eq {P : M.subgroup} {t : M.R} (h : M.graph P.val t) : M.param.t P = t :=
  unique (M.exists_param P).choose_spec h

variable [Fact p.Prime]
theorem precision (π : M.R →+ ℤ_[p]) {P : M.subgroup} {t : M.R} (h : M.graph P.val t)
    {k : ℕ} (hk : (p:M.R)^k ∣ t) :
    (p:ℤ_[p])^(2*k+2) ∣ M.param.log π P - π (series p M.a M.b t) := by
  rw [← M.param_eq h] at hk ⊢
  exact M.param.log_precision π hk

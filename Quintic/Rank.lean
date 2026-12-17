module
public import Quintic.Etale

/-! Count the full 2-descent image by indexing each fibre with
two different elements of the dual abscissa image. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Descent
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
variable (i : Case)

abbrev Full := (μ (W := W i)).range
abbrev Classes (dual : Bool) := Set.range (χ i dual)

def sectionPoint (c : Classes i false) : E i false := c.property.choose

def preimage (u : Full i) : E i false := (MonoidHom.mem_range.mp u.property).choose.toAdd

lemma lift_full (u : Full i) :
    ∃ (c : Classes i false) (t : Bool → K i) (ht : ∀ b, t b ≠ 0)
        (d : Bool → Classes i true), Function.Injective d ∧
        ∀ b, (d b).val.toMul = sc (t b) ∧
          u.val = tag i (t b) (ht b) * (W i).μ₀ (sectionPoint i c) := by
  let P := preimage i u
  let c : Classes i false := ⟨χ i false P,P,rfl⟩
  let R := sectionPoint i c
  have he : χ i false R = χ i false P := c.property.choose_spec
  obtain ⟨t,ht,Q,hQ,h⟩ := ker_pair i (P-R) (by rw [map_sub,he,sub_self])
  refine ⟨c,t,ht,(fun b => ⟨χ i true (Q b), Q b,rfl⟩),fun _ _ he => hQ (congrArg Subtype.val he),
    fun b => ⟨(h b).1,?_⟩⟩
  have hu : (W i).μ₀ P = u.val := (MonoidHom.mem_range.mp u.property).choose_spec
  rw [← hu,← (h b).2]
  change (W i).μ₀ P = (W i).μ₀ (P-R) * (W i).μ₀ R
  rw [← μ_apply,← μ_apply,← μ_apply,← map_mul,← ofAdd_add,sub_add_cancel]

theorem full_bound : Nat.card (Full i) * 2 ≤ 4*8 := by
  choose c t ht d hd he using lift_full i
  let j : Full i × Bool → Classes i false × Classes i true :=
    fun ⟨u,b⟩ => (c u,d u b)
  have hj : Function.Injective j := by
    rintro ⟨u,a⟩ ⟨v,b⟩ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have hs : sc (t u a) = sc (t v b) := by rw [← (he u a).1,← (he v b).1,h₂]
    have huv : u = v := by
      apply Subtype.ext
      rw [(he u a).2,(he v b).2,h₁,tag_eq i (ht u a) (ht v b) hs]
    subst v
    exact Prod.ext rfl (hd u h₂)
  have hb := Nat.card_le_card_of_injective j hj
  rw [Nat.card_prod,Nat.card_prod,show Nat.card Bool = 2 by simp] at hb
  exact hb.trans (Nat.mul_le_mul (image_bound i false) (image_bound i true))

theorem root_card : Nat.card {x : K i // (W i).f.eval x = 0} = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  have h : (W i).f.eval 0 = 0 := by rw [eval_f]; simp [W,curve]
  refine ⟨⟨fun a b => ?_⟩,⟨⟨0,h⟩⟩⟩
  have aux (a : {x : K i // (W i).f.eval x = 0}) : a.val = 0 :=
    by_contra fun hn => eval_ne i hn a.property
  exact Subtype.ext ((aux a).trans (aux b).symm)

theorem rank_bound : Module.finrank ℤ (curve i false).Point ≤ 3 := by
  let : IsAddFG (W i).Point := mordell_weil i false
  have h := full_bound i
  unfold Full at h
  rw [card_range_μ,card_ker_nsmul_two,root_card] at h
  change Module.finrank ℤ (W i).Point ≤ 3
  by_contra! hn
  have hp : 2^4 ≤ 2^Module.finrank ℤ (W i).Point :=
    Nat.pow_le_pow_right (by decide) hn
  omega

end Beal.Quintic.Descent

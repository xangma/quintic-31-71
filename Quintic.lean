module
public import Quintic.Pack
public import Quintic.Checked

/-! The complete primitive quintic classification at 31 and 71 for even Z. The last theorem
states the equivalence using only natural number arithmetic. The proof applies the local
comparison to each candidate separately. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Local
open Case Log QuadraticAlgebra
variable (i : Case) (j : Fin 3)

lemma target_integral : 0 ≤ padicValRat (prime i) (target i) := by
  have hd : ¬ prime i ∣ tDen i := by cases i <;> decide
  have hd' : (tDen i:ℚ) ≠ 0 := by cases i <;> norm_num [tDen]
  have hn : -(tNum i:ℚ) ≠ 0 := by cases i <;> norm_num [tNum]
  rw [show target i = -(tNum i:ℚ)/tDen i by cases i <;> norm_num [target,tNum,tDen],
    padicValRat.div hn hd',padicValRat.neg,padicValRat.of_nat,padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd hd]
  simp

lemma extra_row {t : Zp p31} (ht : PadicInt.toZMod t = 3)
    (L : Fin 3 → O p31) (B : ∀ j, Branch (move (base p31 j) (C p31 t)))
    (he : ∀ j, reduce p31 2 (15*L j) =
      reduce p31 2 (approxLog (prime p31:O p31) (u p31 j) (C p31 t) (B j).T)) :
    ∃ k : Fin 31, PadicInt.toZModPow 2 ∘ (logs p31 (basis p31 0) + t • pack p31 L) =
      nextDigit k.val := by
  obtain ⟨k,hk⟩ := extra_C ht
  let y := fun j => rowO p31 third j+C p31 (31*k.val)*
    (rowO p31 (lin p31) j+C p31 6*rowO p31 (quad p31) j)
  have e (j : Fin 3) : reduce p31 2 (component p31 j (basis p31 0)+C p31 t*L j) =
      reduce p31 2 (y j) := by
    rw [map_add,map_mul,component_row]
    unfold y rowO
    simp only [map_add,map_mul,map_natCast,map_ofNat,reduce_val]
    exact extra_eq (B:=B j) (he j) hk
  have h := pack_mod p31 e
  unfold y at h
  rw [pack_lin,pack_lin,pack_lin,pack_row,pack_row,pack_row] at h
  refine ⟨k,h.trans ?_⟩
  ext j
  simp [nextDigit,Log.lift,map_ofNat]
  rfl

lemma candidate_impossible {t : Zp i} (hn : t ≠ 0) (P : G i)
    (a : Fin 3 → Bool) (L : Fin 3 → O i) (B : ∀ j, Branch (move (base i j) (C i t)))
    (eq : ∀ j, sign (a j) (component i j P) = component i j (basis i 0)+C i t*L j)
    (he : ∀ j, reduce i 2 (15*L j) =
      reduce i 2 (approxLog (prime i:O i) (u i j) (C i t) (B j).T)) : False := by
  have hs := pack_sign i P a _ eq
  rw [pack_lin] at hs
  apply eliminate i t hn (sign (a 0) P) _ _ (pack i L) hs
  · have e (j : Fin 3) : reduce i 1 (L j) =
        reduce i 1 (rowO i (lin i) j+C i t*rowO i (quad i) j) := by
      rw [digit_eq (B:=B j) (he j),map_add,map_mul,rowO,rowO,reduce_val,reduce_val]; rfl
    have h := pack_mod_p i e
    rw [pack_lin,pack_row,pack_row] at h
    refine h.trans ?_
    ext j; simp [Log.lift]
  · rintro rfl ht; exact extra_row ht L B he

theorem slope_unique : SlopeUniqueness i := by
  rintro z hz _ ⟨y,hy⟩
  obtain ⟨t,ht⟩ := rational_int i hz
  obtain ⟨w,hw⟩ := rational_int i (target_integral i)
  have h : ((t-w:Zp i):ℚ_[prime i]) = ((z-target i:ℚ):ℚ_[prime i]) := by
    rw [PadicInt.coe_sub,ht,hw,Rat.cast_sub]
  by_cases hn : t-w = 0
  · apply sub_eq_zero.mp
    apply (Rat.cast_injective (α := ℚ_[prime i]))
    rw [← h,hn,Rat.cast_zero]; rfl
  exfalso
  choose a B v hg hv using graph_candidate hn h hy
  let P : G i := ⟨_, (G_mem i).mpr fun j =>
    candidate_mem (i:=i) (j:=j) (a:=a j) (P:=WeierstrassCurve.Affine.Point.some _ _ hy)
      ⟨v j,hg j⟩⟩
  choose L e f using fun j => normalize (j:=j) hn P (a j) (hg j) (hv j)
  exact candidate_impossible i hn P a L B e f

end Beal.Quintic.Local
namespace Beal.Quintic
open Case

/-- The classification for the two coefficients, with the primitive and parity
conditions included in the equivalence. -/
theorem classification (i : Case) (V Y Z : ℕ) : Primitive i V Y Z ↔ listed i V Y Z :=
  classification_of_slope i (Local.slope_unique i) V Y Z

/-- A standalone formulation using only natural number arithmetic. -/
theorem quintic_classification (p V Y Z : ℕ) :
    ((p = 31 ∨ p = 71) ∧ 0 < V ∧ 0 < Y ∧ 0 < Z ∧ V.Coprime (p*Y) ∧
      Even Z ∧ V^4+p*Y^2 = Z^5) ↔
    ((p = 31 ∧ V = 1 ∧ Y = 1 ∧ Z = 2) ∨
     (p = 71 ∧ V = 44059 ∧ Y = 1107503003 ∧ Z = 9810)) := by
  by_cases h : p = 31
  · subst p; simpa [Primitive,listed,prime] using classification p31 V Y Z
  by_cases k : p = 71
  · subst p; simpa [Primitive,listed,prime] using classification p71 V Y Z
  simp [h,k]

end Beal.Quintic

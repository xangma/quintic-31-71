module
public import Quintic.Components

/-! Assemble the five coordinates. The two minors rule out every nonzero slope increment, using
the divided logarithm in the zero residue and the second digit at the exceptional residue. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Local
open Case Log QuadraticAlgebra
variable (i : Case) (j : Fin 3)

def pack (x : Fin 3 → O i) : Row (Zp i) :=
  ![(x 0).re,(x 1).re,(x 1).im,(x 2).re,(x 2).im]

def logs : G i →+ Row (Zp i) where
  toFun P := pack i fun j => component i j P
  map_zero' := by ext k; fin_cases k <;> simp [pack]
  map_add' P Q := by ext k; fin_cases k <;> simp [pack]

def rowO (r : Row ℕ) (j : Fin 3) : O i := val i (getRow j r)

lemma pack_row (r : Row ℕ) : pack i (rowO i r) = lift (Zp i) r := by
  ext k; fin_cases k <;> rfl

lemma pack_lin (x y : Fin 3 → O i) (t : Zp i) :
    pack i (fun j => x j+C i t*y j) = pack i x + t • pack i y := by
  ext k; fin_cases k <;> simp [pack,C]

lemma pack_mod {n : ℕ} {x y : Fin 3 → O i}
    (e : ∀ j, reduce i n (x j) = reduce i n (y j)) :
    PadicInt.toZModPow n ∘ pack i x = PadicInt.toZModPow n ∘ pack i y := by
  ext k
  fin_cases k
  · exact congrArg QuadraticAlgebra.re (e 0)
  · exact congrArg QuadraticAlgebra.re (e 1)
  · exact congrArg QuadraticAlgebra.im (e 1)
  · exact congrArg QuadraticAlgebra.re (e 2)
  · exact congrArg QuadraticAlgebra.im (e 2)

lemma pack_mod_p {x y : Fin 3 → O i}
    (e : ∀ j, reduce i 1 (x j) = reduce i 1 (y j)) :
    PadicInt.toZMod ∘ pack i x = PadicInt.toZMod ∘ pack i y := by
  ext k
  have h := congrFun (pack_mod i e) k
  simp only [Function.comp_apply] at h ⊢
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton,pow_one] at h
  rw [← sub_eq_zero,← map_sub,zero_res]; exact h

lemma logs_basis {n : ℕ} (hn : n ≤ 2) (k : Fin 3) :
    ∀ j, reduce i n (component i j (basis i k)) = reduce i n (rowO i (rows i k) j) := by
  intro j
  unfold rowO
  rw [reduce_val]; exact lower_num i hn (component_row i j k)

lemma logs_p : (fun k => PadicInt.toZMod ∘ (logs i ∘ basis i) k) = data i (ZMod (prime i)) := by
  funext k
  have e := pack_mod_p i (logs_basis i (by decide : 1 ≤ 2) k)
  rw [pack_row] at e
  refine e.trans ?_
  ext j; simp [data,Log.lift]

lemma logs_sq : (fun k => PadicInt.toZModPow 2 ∘ (logs i ∘ basis i) k) =
    data i (ZMod (prime i ^ 2)) := by
  funext k
  have e := pack_mod i (logs_basis i (by decide : 2 ≤ 2) k)
  rw [pack_row] at e
  refine e.trans ?_
  ext j; simp [data,Log.lift]

lemma pack_sign (P : G i) (a : Fin 3 → Bool) (x : Fin 3 → O i)
    (e : ∀ j, sign (a j) (component i j P) = x j) :
    logs i (sign (a 0) P) = signed (xor (a 0) (a 1)) (xor (a 0) (a 2)) (pack i x) := by
  have eq : logs i (sign (a 0) P) = sign (a 0) (pack i (fun j => component i j P)) := by
    cases a 0 <;> simp [sign,logs,pack]
  rw [eq]
  ext k
  fin_cases k <;> simp only [signed,pack,Matrix.cons_val_zero,Matrix.cons_val_one,
    Fin.reduceFinMk,Fin.isValue,Fin.zero_eta,Fin.mk_one,← e] <;>
    cases a 0 <;> cases a 1 <;> cases a 2 <;> simp [sign]

lemma eliminate (t : Zp i) (hn : t ≠ 0) (P : G i) (a b : Bool) (W : Row (Zp i))
    (he : logs i P = signed a b (logs i (basis i 0) + t • W))
    (hd : PadicInt.toZMod ∘ W =
      Log.lift _ (lin i) + PadicInt.toZMod t • Log.lift _ (quad i))
    (hx : i = p31 → PadicInt.toZMod t = 3 →
      ∃ k : Fin 31, PadicInt.toZModPow 2 ∘ (logs i (basis i 0) + t • W) =
        Log.lift _ third + (31*(k.val:ZMod (prime i^2))) •
        (Log.lift _ (lin i) + (6:ZMod (prime i^2)) • Log.lift _ (quad i))) : False := by
  have dep := rank_dep (G_rank i) (logs i) (basis i) P
  rw [he] at dep
  have red := map_dep PadicInt.toZMod dep
  have eq : PadicInt.toZMod ∘ (logs i (basis i 0)+t • W) = approx i (PadicInt.toZMod t) := by
    have e : PadicInt.toZMod ∘ logs i (basis i 0) = Log.lift _ (rows i 0) := congrFun (logs_p i) 0
    rw [approx,← e,← hd]; ext k; simp
  rw [logs_p,map_signed,eq] at red
  let u := PadicInt.toZMod t
  have htest := first_digit i a b ⟨u.val,ZMod.val_lt u⟩
  simp only [ZMod.natCast_zmod_val] at htest
  rcases htest (pass red) with ⟨rfl,rfl,h0⟩|⟨rfl,rfl,rfl,h3⟩
  · have hs : logs i (P-basis i 0) = t • W := by
      rw [map_sub,he]
      have es (v : Row (Zp i)) : signed false false v = v := by ext k; fin_cases k <;> rfl
      rw [es,add_sub_cancel_left]
    have d := rank_dep (G_rank i) (logs i) (basis i) (P-basis i 0)
    rw [hs] at d
    have r := map_dep PadicInt.toZMod (dep_cancel hn d)
    change PadicInt.toZMod t = 0 at h0
    rw [logs_p,hd,h0,zero_smul,add_zero] at r
    exact derivative i (pass r)
  · obtain ⟨k,hk⟩ := hx rfl h3
    have r := map_dep (PadicInt.toZModPow 2) dep
    rw [logs_sq,map_signed,hk] at r
    exact no_lift k (pass r)

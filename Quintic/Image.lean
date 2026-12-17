module
public import Quintic.Kummer

/-! Extend the homogeneous-space test to infinity and the point
of order two. Pair the surviving classes in the square-class group. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic.Descent
open NumberField UniqueFactorizationMonoid
open scoped Classical

variable (i : Case) (dual : Bool)

lemma ne_cast {x : 𝓞 (K i)} (h : x ≠ 0) : (x : K i) ≠ 0 :=
  (map_ne_zero_iff (algebraMap _ _) (IsFractionRing.injective (𝓞 (K i)) (K i))).mpr h

lemma rep_ne (a : Label) : reprK i a ≠ 0 := by
  apply ne_cast
  unfold rep
  apply mul_ne_zero (unitOf i _).ne_zero
  apply mul_ne_zero <;> split
  · exact (fivePrime i).ne_zero
  · exact one_ne_zero
  · exact (pPrime i).ne_zero
  · exact one_ne_zero

lemma extra_support {t : 𝓞 (K i)} (ht : t ∣ 5) (w : K i) :
    ∃ (a : Label) (z : K i), (t : K i)*w^2 = reprK i a*z^2 := by
  obtain ⟨e,u,he,hu⟩ := exists_sq_mul_squarefree t
  have hd : u ∣ 5*reducedD i^2 :=
    dvd_mul_of_dvd_left ((show u ∣ t by rw [← he]; exact dvd_mul_left _ _).trans ht) _
  obtain ⟨m,b,c,v,hv⟩ := support_classes i hu hd
  refine ⟨(m,b,c),(e : K i)*v*w,?_⟩
  rw [← he,hv]
  simp only [reprK,map_mul,map_pow]
  ring

theorem all_support (P : E i dual) :
    ∃ (a : Label) (z : K i), abscissa i dual P = reprK i a*z^2 := by
  rcases P with _|⟨x,y,h⟩
  · simpa [abscissa] using extra_support i (one_dvd 5) 1
  by_cases hx : x = 0
  · simpa [abscissa,safe,hx,B,map_ofNat] using extra_support i (dvd_refl 5) (D i)
  obtain ⟨m,e,f,z,hz⟩ := abscissa_support i dual h hx
  exact ⟨(m,e,f),z,by rw [abscissa,safe,ite_eq_right hx]; exact hz⟩

lemma cover_extra (t d : 𝓞 (K i)) {z : K i}
    (h : z^2 = (t : K i) ∨ z^2 = (t : K i)*5) : Cover dual t d := by
  have hi : IsIntegral (𝓞 (K i)) (z^2) := by
    rcases h with h|h
    · rw [h]; exact isIntegral_algebraMap
    · rw [h,← show algebraMap (𝓞 (K i)) (K i) 5 = 5 by rw [map_ofNat],← map_mul]
      exact isIntegral_algebraMap
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 2) hi
  rcases h with h|h
  · have he : r^2 = t := IsFractionRing.injective (𝓞 (K i)) (K i) (by rw [map_pow,hr,h])
    exact ⟨1,0,r*t,⟨1,0,by simp⟩,by simp [quartic,mul_pow,he]⟩
  · have he : r^2 = t*5 := IsFractionRing.injective (𝓞 (K i)) (K i)
      (by rw [map_pow,hr,h,map_mul,map_ofNat])
    exact ⟨0,1,r*d,⟨0,1,by simp⟩,by simp [quartic,mul_pow,he,mul_assoc]⟩

def accepts (a : Label) :=
  Cover dual ((classVec i a.1 a.2.1 a.2.2).atRoot (rootInt i)) ((dVec i).atRoot (rootInt i))

lemma convert_extra (a : Label) (hc : Cover dual (rep i a.1 a.2.1 a.2.2) (reducedD i)) :
    accepts i dual a := by
  obtain ⟨m,e,f⟩ := a
  have c := transfer (toSmall i).toRingHom hc
  change Cover dual (toSmall i (rep i m e f)) (toSmall i (reducedD i)) at c
  cases e <;> cases f <;> simp only [accepts,rep,reducedD,inK,map_mul,change_unit,
    RingEquiv.apply_symm_apply, Bool.false_eq_true,ite_false,ite_true,
    classVec,dVec,prodV,eval_mulV (rootInt_rel i),
    show Vec.one.atRoot (rootInt i) = 1 by simp [Vec.one,Vec.atRoot],mul_one,one_mul] at c ⊢ <;>
    exact c

theorem accepts_of_sc (P : E i dual) (a : Label)
    (h : sc (reprK i a) = sc (abscissa i dual P)) : accepts i dual a := by
  obtain ⟨z,hz⟩ := (sc_eq (rep_ne i a) (abscissa_ne i dual P)).mp h
  rcases P with _|⟨x,y,hp⟩
  · apply convert_extra i dual
    apply cover_extra i dual _ _ (z := reprK i a*z)
    left
    change (1 : K i) = reprK i a*z^2 at hz
    change _ = reprK i a
    linear_combination -reprK i a*hz
  by_cases hx : x = 0
  · rw [abscissa,safe,ite_eq_left hx,B] at hz
    apply convert_extra i dual
    apply cover_extra i dual _ _ (z := reprK i a*z/D i)
    right
    change _ = reprK i a * 5
    have hd := D_ne i
    field_simp
    linear_combination -reprK i a*hz
  rw [abscissa,safe,ite_eq_right hx] at hz
  exact cover_abscissa i dual hp hx hz

def unitMap : (𝓞 (K i))ˣ →* SC (K i) where
  toFun u := sc (algebraMap (𝓞 (K i)) (K i) u.val)
  map_one' := by rw [Units.val_one,map_one,sc_one]
  map_mul' u v := by
    rw [Units.val_mul,map_mul,sc_mul (ne_cast i u.ne_zero) (ne_cast i v.ne_zero)]

def pick {F : Type*} [Field F] (b : Bool) (v : SC F) := if b then v else 1

lemma pick_xor {F : Type*} [Field F] (v : SC F) (a b : Bool) :
    pick (xor a b) v = pick a v * pick b v := by
  cases a <;> cases b <;> simp [pick,sc_self]

lemma sc_label (a : Label) :
    sc (reprK i a) =
      select a.1 (unitMap i (-1)) (fun j => unitMap i (baseUnit i j)) *
      (pick a.2.1 (sc (inK i (fiveVec i) : K i)) * pick a.2.2 (sc (inK i (pVec i) : K i))) := by
  have aux (x : 𝓞 (K i)) (h : x ≠ 0) (b : Bool) :
      (if b then x else 1 : 𝓞 (K i)) ≠ 0 := by split <;> simp [h]
  have h₁ := aux _ (fivePrime i).ne_zero a.2.1
  have h₂ := aux _ (pPrime i).ne_zero a.2.2
  unfold reprK rep
  change sc (algebraMap (𝓞 (K i)) (K i) (_ * _)) = _
  rw [map_mul,sc_mul (ne_cast i (unitOf i a.1).ne_zero) (ne_cast i (mul_ne_zero h₁ h₂))]
  change _ * sc (algebraMap (𝓞 (K i)) (K i) (_ * _)) = _
  rw [map_mul,sc_mul (ne_cast i h₁) (ne_cast i h₂)]
  change unitMap i (unitOf i a.1) * _ = _
  simp only [unitOf,select,map_mul,apply_ite (unitMap i),map_one,pick]
  congr 1
  cases h : a.2.1 <;> cases k : a.2.2 <;> simp [sc_one]

lemma bit_flip (a : Label) :
    ∀ k : Fin 5, (flipLabel i dual a).1.val.testBit k =
    xor (a.1.val.testBit k) ((forbidden i dual).1.val.testBit k) := by
  obtain ⟨m,e,f⟩ := a
  have h : ∀ (m : Fin 32) (k : Fin 5),
      ((m.val ^^^ (forbidden i dual).1.val)%32).testBit k =
      xor (m.val.testBit k) ((forbidden i dual).1.val.testBit k) := by
    cases i <;> cases dual <;> decide +kernel
  exact h m

lemma sc_flip (a : Label) :
    sc (reprK i (flipLabel i dual a)) = sc (reprK i a)*sc (reprK i (forbidden i dual)) := by
  have b := bit_flip i dual a
  rw [sc_label,sc_label,sc_label]
  unfold select
  have s0 := b 0
  have s1 := b 1
  have s2 := b 2
  have s3 := b 3
  have s4 := b 4
  simp only [Fin.val_zero,Fin.val_one] at s0 s1
  norm_num at s2 s3 s4
  rw [s0,s1,s2,s3,s4]
  have ef : (forbidden i dual).2.1 = false := by cases i <;> cases dual <;> rfl
  simp only [show (flipLabel i dual a).2.1 = a.2.1 from rfl,
    show (flipLabel i dual a).2.2 = xor a.2.2 (forbidden i dual).2.2 from rfl,ef,pick_xor,
    show ∀ x : SC (K i), pick false x = 1 from fun _ => rfl,one_mul]
  simp only [← show ∀ (b : Bool) (x : SC (K i)), pick b x = if b then x else 1 from
    fun _ _ => rfl,pick_xor]
  ac_rfl

lemma range_labels (w : (Set.range (χ i dual))) :
    ∃ (j : Fin (count dual)) (b : Bool),
      w.val.toMul = sc (reprK i (candidate i dual j b)) := by
  obtain ⟨P,hP⟩ := w.property
  obtain ⟨a,z,hz⟩ := all_support i dual P
  have h := (sc_eq (rep_ne i a) (abscissa_ne i dual P)).mpr ⟨z,hz⟩
  have hc := accepts_of_sc i dual P a h
  have hr : realBad i dual (classVec i a.1 a.2.1 a.2.2) = false :=
    Bool.eq_false_iff.mpr fun hv => real_obstruction hv hc
  obtain ⟨j,b,hb⟩ := sieve i dual _ _ _ hr (odd_test i hc)
  exact ⟨j,b,by rw [← hP,← hb]; exact h.symm⟩

lemma disjoint_pair (w v : (Set.range (χ i dual))) (j : Fin (count dual))
    (hw : w.val.toMul = sc (reprK i (candidate i dual j false)))
    (hv : v.val.toMul = sc (reprK i (candidate i dual j true))) : False := by
  obtain ⟨P,hP⟩ := w.property
  obtain ⟨Q,hQ⟩ := v.property
  apply forbidden_cover i dual
  apply accepts_of_sc i dual (P+Q) (forbidden i dual)
  rw [sc_add i dual]
  change _ = (χ i dual P).toMul * (χ i dual Q).toMul
  rw [hP,hQ,hw,hv]
  simp only [candidate,Bool.false_eq_true,ite_false,ite_true,sc_flip,← mul_assoc,sc_self,one_mul]

theorem image_embedding : Nonempty ((Set.range (χ i dual)) ↪ Fin (count dual)) := by
  choose j b hb using range_labels i dual
  refine ⟨j,?_⟩
  intro w v hj
  have hw := hb w
  have hv := hb v
  rw [hj] at hw
  by_cases he : b w = b v
  · rw [he] at hw
    exact Subtype.ext (Additive.toMul.injective (hw.trans hv.symm))
  cases hw' : b w <;> cases hv' : b v <;> simp only [hw',hv'] at he hw hv
  · exact False.elim (he trivial)
  · exact False.elim (disjoint_pair i dual w v _ hw hv)
  · exact False.elim (disjoint_pair i dual v w _ hv hw)
  · exact False.elim (he trivial)

instance image_finite : Finite (Set.range (χ i dual)) :=
  Finite.of_injective _ (image_embedding i dual).some.injective

theorem image_bound : Nat.card (Set.range (χ i dual)) ≤ count dual := by
  simpa using Nat.card_le_card_of_injective _ (image_embedding i dual).some.injective

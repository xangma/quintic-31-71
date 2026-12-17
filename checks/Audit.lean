import checks.Statement
import Quintic
theorem audit : Statement := by
  intro p v y z hp hv hy hz hg he
  have heven : Even z := Nat.even_iff.mpr he
  have h : Nat.Coprime v (p*y) := hg
  have result := Beal.Quintic.quintic_classification p v y z
  exact ⟨fun eq => result.mp ⟨hp,hv,hy,hz,h,heven,eq⟩,
    fun row => (result.mpr row).2.2.2.2.2.2⟩
#print axioms Beal.Quintic.quintic_classification
#print axioms audit

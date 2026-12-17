module
public import Quintic.Param

/-! The three points on each trace curve, in the original power basis.
Both the global curve equations and the local logarithm calculations use
the same integral numerators and denominators. -/
@[expose] public section
noncomputable section
namespace Beal.Quintic
open Case WeierstrassCurve.Affine

theorem twist31 : twist p31 = entry p31 2 * entry p31 3 := by
  norm_num [twist, unitOf, mask, select, Nat.testBit, baseUnit, (entries _ _).choose_spec]

theorem twist71 : twist p71 = -entry p71 0 * entry p71 1 * entry p71 3 := by
  norm_num [twist, unitOf, mask, select, Nat.testBit, baseUnit, (entries _ _).choose_spec]

namespace Local

def numX : Case → Fin 3 → Vec
  | p31 => ![⟨49910,46810,-26970,-15810,5425⟩,
    ⟨3711540,4712400,1058316,-441819,-101829⟩,
    ⟨1264788840,2099592180,685947912,-197490708,-64521633⟩]
  | p71 => ![⟨-49871096726133066367862124323904255,23923955590137129388685687659070005,10591478377960929533412957220161195,746034221158025763143243408623030,-18502528977657094136913590783060⟩,
    ⟨52075559089820,-36318241635320,-4739320153564,2074716124854,264109061857⟩,
    ⟨10443796459396818368826702354513600,-7712625032225489435869032751507980,-974723755822694060363249474179632,441438526515382460836223334626172,55818464610139756325570778432996⟩]
def numY : Case → Fin 3 → Vec
  | p31 => ![⟨-69823160,-77770320,15917880,18126940,-4207320⟩,
    ⟨13807612670,22835794110,7434210205,-2147735658,-699999665⟩,
    ⟨6464799989960,10731785922150,3506079044620,-1009495630704,-329802635390⟩]
  | p71 => ![⟨-61332265058710493781528029927136225140,30419028806577521923918169421630058960,12576192439687466564613844095229812400,699894366120025234557975693016920050,-41693829776777312983721337466931660⟩,
    ⟨-4454766489673360,3403999123240080,420612320888840,-195360337315894,-24581098903281⟩,
    ⟨-86883385255373432929159572463712208680,64154253792503539899376595162971014200,8113595390072440071525440920582204100,-3670274445623446852952704596364255262,-464180520875632380200006807607019163⟩]
def denP : Case → Fin 3 → ℕ
  | p31 => ![2,
    37044,
    108]
  | p71 => ![153612695383997044978344862461,
    4572954876,
    4308606905673657179168103528]

def ellNum : Case → Vec
  | p31 => ⟨-8,0,1,0,0⟩
  | p71 => ⟨0,-48,0,1,0⟩
def muNum : Case → Vec
  | p31 => ⟨120,96,-15,-8,0⟩
  | p71 => ⟨32768,-8880,-1024,185,0⟩
def unitNum : Case → Vec
  | p31 => ⟨-818,-1342,-434,126,41⟩
  | p71 => ⟨5901,-4411,-549,254,32⟩
def denL : Case → ℕ
  | p31 => 4
  | p71 => 64
def denM : Case → ℕ
  | p31 => 4
  | p71 => 1344
def denU : Case → ℕ
  | p31 => 2
  | p71 => 21

variable (i : Case)
def Xp (k : Fin 3) := (numX i k).atRoot (xi i) / denP i k
def Yp (k : Fin 3) := (numY i k).atRoot (xi i) / denP i k

theorem ell_eq : ell i = (ellNum i).atRoot (xi i) / denL i := by
  apply (changeField i).injective
  rw [ell,AlgEquiv.apply_symm_apply,map_div₀,map_natCast]
  have e : changeField i ((ellNum i).atRoot (xi i)) = (ellNum i).atRoot (original i) := by
    simp [Vec.atRoot,change_xi]
  rw [e]
  have hr := root_rel i
  cases i <;> norm_num [left,leftVec,scale,ellNum,denL,original,Vec.atRoot,rel] at hr ⊢
  all_goals grind only

theorem mu_eq : mu i = (muNum i).atRoot (xi i) / denM i := by
  apply (changeField i).injective
  rw [mu,AlgEquiv.apply_symm_apply,map_div₀,map_natCast]
  have e : changeField i ((muNum i).atRoot (xi i)) = (muNum i).atRoot (original i) := by
    simp [Vec.atRoot,change_xi]
  rw [e]
  have hr := root_rel i
  cases i <;> norm_num [right,rightVec,scale,muNum,denM,original,Vec.atRoot,rel] at hr ⊢
  all_goals grind only

theorem twist_eq : twist i = (unitNum i).atRoot (xi i) / denU i := by
  cases i
  · rw [twist31]
    norm_num [entry,column,denom,unitNum,denU,Vec.atRoot]
    have := eq31
    grind only
  · rw [twist71]
    norm_num [entry,column,denom,unitNum,denU,Vec.atRoot]
    have := eq71
    grind only

set_option maxHeartbeats 3000000 in
/-- The six equations follow by reducing modulo the defining quintics. -/
theorem point_on_curve (k : Fin 3) : (curve i false).Nonsingular (Xp i k) (Yp i k) := by
  apply on_curve
  rw [D, twist_eq]
  cases i <;> fin_cases k <;>
    norm_num [Xp,Yp,numX,numY,denP,Vec.atRoot,unitNum,denU,prime]
  all_goals first | (have := eq31; grind only) | (have := eq71; grind only)

end Local
namespace Log
abbrev Points (i : Case) := (curve i false).Point

def triple (i : Case) (k : Fin 3) : Points i :=
  Point.some _ _ (Local.point_on_curve i k)

end Log
end Beal.Quintic

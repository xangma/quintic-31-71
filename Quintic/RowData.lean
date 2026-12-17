module
public import Quintic.Jac

/-! Integral coordinate residues used for the local point checks.
The last two columns are W/s and the unscaled parameter. -/
@[expose] public section
namespace Beal.Quintic.Local
open Case Jac
abbrev Pair := ℕ × ℕ
def uDig : Case → Fin 3 → Pair
  | p31 => ![(26190291198565975,0),(102357916793073288,602555568000881817),(672209721396193043,716278756255797221)]
  | p71 => ![(8700103394085854302728,0),(11987095341277297268133,16064205480968703111275),(8277377072640992286327,21188452318593504203)]

def xDig : Case → Fin 3 → Fin 3 → Pair
  | p31 => ![![(781948880399082446,0),(274227343745985749,0),(766445429957533346,0)],
    ![(783964054170167096,783799077544061837),(773694931064317704,773207567752110477),(787500961576011747,776978579625806701)],
    ![(768809988205246940,768463371648293325),(771426686270595539,775263728679947068),(782905880368376143,777391178713978901)]]
  | p71 => ![![(16231579327310408801231,0),(13192376621874100770562,0),(16227646008836217778162,0)],
    ![(16196308576631200582551,16233635160465367094961),(16375697469216366161776,16192557505455175030978),(16262125308735747790828,16343777372769282604672)],
    ![(16280946326137815624362,16306527337770635162259),(16274259590731687929429,16264013678246664423655),(16407585837464146141095,16364998737886473999662)]]

def yDig : Case → Fin 3 → Fin 3 → Pair
  | p31 => ![![(0,763046602923247915),(12648457860933893,0),(0,762286291600113701)],
    ![(775740557969216361,762668359926724736),(787566125018972882,762362091794810524),(784746706597537185,762363175173933832)],
    ![(770476843959200351,762673548272034283),(771671647418643555,762746343018992395),(775926432864239460,762417834055682866)]]
  | p71 => ![![(0,16179960796054595333756),(501738633451628977531,0),(0,16180207138604520417832)],
    ![(16266893102479063633899,16179273149314032269247),(16343042314551276402832,16179341147732075512465),(16380994924626105016038,16181459167804773730751)],
    ![(16270225741952767032487,16178684432302695722654),(16358176624276379637160,16181506635486023972937),(16288494938914884300475,16181541286440705468311)]]

def wDig : Case → Fin 3 → Fin 3 → Pair
  | p31 => ![![(27543,0),(11702,0),(1665,0)],
    ![(28651,20185),(9131,23200),(7870,2124)],
    ![(9370,3752),(15403,3079),(27335,4367)]]
  | p71 => ![![(114762,0),(326400,0),(316100,0)],
    ![(111968,250776),(172993,173151),(138508,112537)],
    ![(191757,85281),(214108,129640),(25516,241876)]]

def tDig : Case → Fin 3 → Fin 3 → Pair
  | p31 => ![![(26137,0),(26556,0),(6303,0)],
    ![(28004,19121),(6909,27534),(22321,3860)],
    ![(1788,12460),(23678,21787),(10523,9152)]]
  | p71 => ![![(94446,0),(206683,0),(6668,0)],
    ![(130738,229656),(37907,195352),(137665,145665)],
    ![(120721,280778),(289042,305188),(20060,125007)]]
variable (i : Case) (j k : Fin 3)
def near : Bool := decide (j = 0 ∧ k = 1)
def startW {R : Type*} [One R] (s : R) := if near j k then s else 1
def init : Jac (R i 3) :=
  ⟨num i 3 (xDig i j k),num i 3 (yDig i j k),startW j k QuadraticAlgebra.omega⟩
def finish : Jac (R i 3) :=
  let u := num i 3 (uDig i j)
  run (10*u) (5*u^2) (init i j k) (route i j)

def inputCheck (v : Vec) (d e : ℕ) (a : Pair) : Prop :=
  v.atRoot (num i precision (digits i j)) =
    d*(QuadraticAlgebra.omega : R i precision)^e * num i precision a

def inputs : Prop :=
  inputCheck i j (unitNum i) (denU i) 0 (uDig i j) ∧
  inputCheck i j (numX i k) (denP i k) (if near j k then 0 else 2) (xDig i j k) ∧
  inputCheck i j (numY i k) (denP i k) (if near j k then 0 else 3) (yDig i j k)

instance : Decidable (inputs i j k) := by unfold inputs inputCheck; infer_instance

def outCheck (J : Jac (R i 3)) : Prop :=
  (J.x.re.val : ZMod (prime i)) ≠ 0 ∧ (J.y.re.val : ZMod (prime i)) ≠ 0 ∧ J.w ≠ 0

instance (J : Jac (R i 3)) : Decidable (outCheck i J) := by unfold outCheck; infer_instance

set_option maxHeartbeats 2000000 in
theorem inputs_ok : ∀ a b : Fin 3, inputs i a b := by
  cases i <;> decide +kernel

def getRow {R : Type*} [Zero R] (j : Fin 3) (v : Log.Row R) :=
  (match j with
    | 0 => (v 0,0)
    | 1 => (v 1,v 2)
    | 2 => (v 3,v 4))

def outputs : Prop :=
  let P := finish i j k
  let u := num i 2 (uDig i j)
  let w := num i 3 (wDig i j k)
  let t := num i 3 (tDig i j k)
  outCheck i P ∧ P.w = QuadraticAlgebra.omega*w ∧ P.y*t = -P.x*w ∧
    Log.series (prime i : R i 2) (-10*u) (5*u^2) (num i 2 (tDig i j k)) =
      15*(Jac.N i j : R i 2)*num i 2 (getRow j (Log.rows i k))

instance : Decidable (outputs i j k) := by unfold outputs; dsimp only; infer_instance

set_option maxHeartbeats 3000000 in
theorem outputs_ok : ∀ a b : Fin 3, outputs i a b := by
  cases i <;> decide +kernel

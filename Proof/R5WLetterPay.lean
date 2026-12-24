import R5WLetterPayCell
import R5WLetterRows
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5WLetterPay
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WPool R5WBranches R5WFreeze R5WJoin R5WTerminal
open R5WHistory (Extra Parent)
open R5WLetterRows (Frame height)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) {x f y : Old V} {z w i j k v p : Num V}
local notation "H₀" => M.toHeadData
local notation "Z₀" => X.pre.raw X.pre.first
local notation "T₀" => R5WBlocks.pool R X.d H₀ X.key X.r
local notation "g₀" => Classical.choose (execute M X.pre)
local notation "pick₀" => X.pre.picked (view V g₀) X.pre.first
local notation "match₀" => R5WKeys.bareMatch R X.names X.ad X.k X.p X.h X.F X.adm
local notation "ph₀" => R5WKeys.barePhysical R X.names
local notation "run₀" => And.left (Classical.choose_spec (execute M X.pre))
open R5WLetterRows (Data Located Root Store input dataAt finger mother)
open R5WGoodPart (Used Blocks Payments)
variable (u : Fin (n+1)) (B : Data X u)

/-- 对同一行的全部实根检查，使用删帽后的物理列号。 -/
def Check (z k : Num V) := ∀ j, R5WLetterRows.Root R z k (num H₀ (n-u.val)) j →
    R5WBlocks.Closed R (height R z k) j ∧ Larger X (site R (height R z k) (R.S (phys R z)) j)

/-- 与 `Located` 一致的一次选取。 -/
def Represents (c : X.C) (z : X.rows.Occ) (k v : Num V) :=
    X.audit.tails z u k = ↑c ∧ Frame R (mother H₀ R z.val.1) (finger X u z.val.1 z.val.2 k) v ∧
    let q := dataAt X u z.val.1 z.val.2 k v
    B.len c = R5WLetterRows.count R q ∧ ∀ j, j < R5WLetterRows.count R q →
      Store R H₀ z.val.1 (numeral H₀ (R5WLetterRows.child R q j)) (B.kid c j)

def Checks := ∀ c, Used X.audit u c → ∃ z k v, Represents X u B c z k v ∧
    Check X u (mother H₀ R z.val.1) (finger X u z.val.1 z.val.2 k)

theorem row_iff {c : X.C} {o : X.rows.Occ} (r : Represents X u B c o k v) :
    (∀ j, smallLt H₀ j (B.len c) → Bill X (B.kid c j)) ↔
      Check X u (mother H₀ R o.val.1) (finger X u o.val.1 o.val.2 k) := by
  let s := mother H₀ R o.val.1
  let t := finger X u o.val.1 o.val.2 k
  let d := num H₀ (n-u.val)
  let q := input R s t v d
  obtain ⟨_,a,eq,store⟩ := r
  obtain ⟨f,l⟩ := (R5WLetterRows.source X o).1
  have step (j) (h : j < R5WLetterRows.count R q) :
      let p := R5WLetterRows.pos R q j
      Bill X (B.kid c j) ↔ R5WBlocks.Closed R (height R s t) p ∧
        Larger X (site R (height R s t) (R.S (phys R s)) p) := by
    have root := R5WLetterRows.atRoot R h
    have st := store j h
    rw [R5WLetterRows.child,dataAt,R5WLetterRows.address_eq] at st
    exact cell_iff X (R5WLetterRows.picked X o) l a root.2.1 root.2.2 st
  rw [eq]
  constructor
  · intro bills p hp
    obtain ⟨j,h,e⟩ := R5WLetterRows.allRoots R v hp
    have w := (step j h).mp (bills j ((R5WKeys.num_order X.names _ _ R.less).mpr h))
    rw [← e]; exact w
  intro check j h
  have bound := (R5WKeys.num_order X.names _ _ R.less).mp h
  exact (step j bound).mpr (check _ (R5WLetterRows.atRoot R bound))

/-- 任何沿用该实体行的键序构造都适用，无须预设比较律的实现方式。 -/
theorem payments_iff (located : Located X u B)
    (G : Blocks H₀ Z₀ T₀ (Used X.audit u) X.letters.code)
    (tag : G.tag = B.tag) (length : G.len = B.len) (kid : G.kid = B.kid) :
    Payments G (Set.range X.u) pick₀ ↔ Checks X u B := by
  simp only [Payments,tag,B.tag_eq,length,kid,eq_self,true_and]
  constructor
  · intro pay c hc
    obtain ⟨o,k,v,r⟩ := located c hc
    exact ⟨o,k,v,r,(row_iff X u B r).mp (pay c hc)⟩
  intro check c hc
  obtain ⟨o,k,v,r,h⟩ := check c hc
  exact (row_iff X u B r).mpr h

/-- 在实际选取的一格上，旧回复有原名已选发送者，但不能按该地址付款。 -/
theorem actual_open {c : X.C} {o : X.rows.Occ} (r : Represents X u B c o k v)
    (h : smallLt H₀ j (B.len c))
    (e : Reply R (head R (R5WLetterRows.child R (dataAt X u o.val.1 o.val.2 k v) j)) p)
    (lt : p < phys R (mother H₀ R o.val.1)) :
    let y := B.kid c j
    ¬ (Z₀).member y ∧ ¬ (T₀).member y ∧ ¬ Bill X y ∧
      ∃ b t, Slot R H₀ o.val.1 p b ∧ Chain H₀ o.val.1 t ∧ pick₀ t ∧
        (Z₀).name t = ↑b ∧ B.tag y = ↑b := by
  let s := mother H₀ R o.val.1
  let d := finger X u o.val.1 o.val.2 k
  let q := dataAt X u o.val.1 o.val.2 k v
  let w := R5WLetterRows.child R q j
  obtain ⟨a,fm,eq,store⟩ := r
  rw [eq] at h
  have hj := (R5WKeys.num_order X.names _ _ R.less).mp h
  have root := R5WLetterRows.atRoot R hj
  obtain ⟨⟨f,l⟩,_,lim,_⟩ := R5WLetterRows.source X o
  have loc' : loc R w = site R (height R s d) (R.S (phys R s)) (R5WLetterRows.pos R q j) :=
    fm.loc R lim _ _
  have lev : R5WBranches.base R w = R.S (phys R s) := by
    rw [R5WBranches.base,loc',R5WPool.bottom,site,R.left_pair,R.right_pair]
  have rep : Reply R (get R (height R s d) (R5WLetterRows.pos R q j)) p := by
    change Reply R (head R w) p at e
    rw [head,R5WBranches.word,col,loc',R5WPool.layer,site,R.right_pair,R.left_pair,R.left_pair] at e
    exact e
  have pick := R5WLetterRows.picked X o
  have logged := old_slot X pick l (R5WLetterRows.physical X u o a).1 root.2.1 rep lt
  have inh := (R5WLetterRows.store_open R (R5WLetterRows.slots X o) e logged).mp (store j hj)
  obtain ⟨left,b,t,_,_,slot,path,chosen,_,_,_,_,name,tag⟩ := open_source X pick l lev e inh
  have right := (neither X pick l lev e lt.le (store j hj)).2
  exact ⟨left,right,fun a => a.elim (fun a => right a.2.1) (fun a => left a.2.1),
    b,t,slot,path,chosen,name,by rw [B.tag_eq];exact tag⟩

theorem decomposition (early : X.Early)
    (order : ∀ A : Data X u, Located X u A →
      ∃ G : Blocks H₀ Z₀ T₀ (Used X.audit u) X.letters.code,
        G.tag = A.tag ∧ G.len = A.len ∧ G.kid = A.kid)
    (check : ∀ A : Data X u, Located X u A → Checks X u A) : X.Decomposition u := by
  obtain ⟨A,loc⟩ := R5WLetterRows.rows X u early
  obtain ⟨G,tag,length,kid⟩ := order A loc
  exact ⟨G,(payments_iff X u A loc G tag length kid).mpr (check A loc)⟩
end
end R5WLetterPay

import R5WCrossJoinSelect
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WCrossJoin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WPool R5WBranches R5WFreeze R5WJoin R5WTerminal
open R5WHistory (Extra)
open R5WCrossStep (Below Valid)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) {x y t f h : Old V} {z w i j p q : Num V}
local notation "H₀" => M.toHeadData
open R5WGoodPart (Used Blocks)
open R5WLetterRows (Data Located)

/-- 闭格所用的真实旧母与格地址。 -/
def Root (y : Old V) (i p w : Num V) :=
  y = numeral H₀ w ∧ InPool R X.d w ∧ X.u i = numeral H₀ p ∧ Below R p w

/-- 保留旧发送者与属主的链、第一父及早回复，供开键比较使用。 -/
def Payer (y t : Old V) (w : Num V) := Sender X y t w ∧ ∃ x z f k v e j i,
  oldPick X x ∧ Load R H₀ x z f ∧ Chain H₀ x t ∧ k < len R (head R z) ∧
  R5WLetterRows.Frame R z k v ∧ R5WLetterRows.Root R z k e j ∧
  w = R5WLetterRows.address R (R5WLetterRows.input R z k v e) j ∧
  Reply R (head R w) i ∧ i < phys R z ∧
  Inherit R H₀ x (numeral H₀ i) (numeral H₀ w) y

variable {X}
theorem Root.stored (s : Root X y i p w) (a : Ranking H₀) (cost : R5WCrossSize.Priced R H₀ a) :
    (X.pre.raw X.pre.first).name y = ⊥ ∧ (closed X a).member y ∧ a.size y < a.size (X.u i) := by
  obtain ⟨rfl,mem,eq,down⟩ := s
  obtain ⟨⟨_,e,_⟩,_⟩ := rooted X.src X.pool eq
  refine ⟨R5WLetterPay.closed_tag X mem,(inPool_iff H₀ R X.d _).mp mem,?_⟩
  rw [eq]
  exact R5WCrossSize.closed_size R X.names cost (m := n) (by rw [e]; exact (X.src.marked _).2.1) down

variable (X) (u : Fin (n+1)) (B : Data X u)

def Cell (y : Old V) := ∃ c, Used X.audit u c ∧ ∃ j, smallLt H₀ j (B.len c) ∧ B.kid c j = y

theorem trace (ok : ∀ k, R5WLetterRows.Check R n (X.d k)) (l : Located X u B)
    (atY : Cell X u B y) : (∃ i p w, Root X y i p w) ∨ (∃ t w, Payer X y t w) := by
  obtain ⟨c,hc,j,hj,rfl⟩ := atY
  obtain ⟨o,k,v,a,fr,e,st⟩ := l c hc
  let z := R5WLetterRows.mother H₀ R o.val.1
  let q := R5WLetterRows.dataAt X u o.val.1 o.val.2 k v
  let w := R5WLetterRows.child R q j
  obtain ⟨f,load⟩ := (R5WLetterRows.source X o).1
  have pick := R5WLetterRows.picked X o
  have h := ((R5WKeys.num_order X.names _ _ R.less).mp hj).trans_eq e
  have real := R5WLetterRows.real X u ok o a fr h (st _ h)
  have down : Below R z w := R5WCrossStep.frame_below R (physical X pick load).1 fr
    (num H₀ (n-u.val)) real.1.2.1
  rcases real.2.2 with ⟨_,eq,m,_⟩|⟨i,lt,rep,_,inh⟩
  · obtain ⟨i,p,_,s,b,_⟩ := R5WLetterPay.source X pick load
    have ip := (rooted X.src X.pool s).1
    rw [eq] at m
    exact .inl ⟨i,p,w,eq,(inPool_iff H₀ R X.d _).mpr m,s,Below.trans R (anchor_lt X ip b) down⟩
  obtain ⟨t,path,r⟩ := inherited X pick load down rep inh
  exact .inr ⟨t,w,r,o.val.1,z,f,_,v,_,_,i,pick,load,path,(R5WLetterRows.physical X u o a).1,
    fr,real.1,rfl,rep,lt,inh⟩

/-- 保留字母、旧码、行图、地址、标签、相等测试、两种行序。 -/
def retable (a r : Ranking H₀) (b : Blocks H₀ (X.pre.raw X.pre.first)
    (closed X X.r) (Used X.audit u) X.letters.code) :
    Blocks H₀ (expanded X r) (closed X a) (Used X.audit u) X.letters.code :=
  ⟨b.row,b.len,b.kid,b.tag,b.low,b.read,b.dom,b.atKid,b.same,b.test,b.eq,b.weak,b.split⟩
end
end R5WCrossJoin

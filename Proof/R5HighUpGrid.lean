import R5HighUpEnd
import R5HighEvents
import R5HighSendGrid

/-! 用初始数据固定五类事件。切内公式和实价图给定后，同时得到移位、
发送者、预选交、冻结位、全付及局部极限所需的游标。 -/
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 11000
namespace R5HighUp
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock
open HeadClock.OldDef (Base Obj)
open R5WDescent R5WChoose R5HighPay R5HighEvents R5HighPrice
open R5HighAux.Old (Code Oracle Solves Stored)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)]

structure Fees (e : Entry B.H K n z) where
  C : Type
  [order : LinearOrder C]
  trim : R5WPrices.Trim e.order (R5WPrices.pureZero e.sound e.X.names) C
  tar : R5HighPrice.Table e.R (decoderFor (K+1)) e.split trim.alpha K n
  len : tar.len = R5WKeys.lengthAt e.R B.H
  ranks : Ranks B.H C K

attribute [instance] Fees.order

namespace Fees
variable {e : Entry B.H K n z} (f : Fees (B:=B) e) (T : Obj B → Oracle K (n+6) B)

def book : R5HighEvents.Book f.tar f.ranks (WithBot e.L) (O B.H) :=
  ⟨T z,e.X.slice e.key,(e.X.raw e.key).member,e.key.value,e.X.inputs.p.size,f.len⟩

theorem first : (f.book T).Y (f.book T).grid.first = e.X.raw e.key :=
  R5HighSend.first e.X e.key _ e.book e.complete rfl rfl rfl

abbrev Lowest (β : (f.book T).grid.E → Label B.H) :=
  letI := numBot (H:=B.H) e.X.h
  ∀ u, (∃ a v, ((f.book T).Y u).candidate e.X.F a v) → ((f.book T).Y u).leastBad e.X.F (β u)

theorem base {β : (f.book T).grid.E → Label B.H} (l : f.Lowest T β) :
    β (f.book T).grid.first = ↑(zero B.H) := by
  letI := numBot (H:=B.H) e.X.h
  have h := l (f.book T).grid.first
  rw [f.first T] at h
  have j := h e.bad
  obtain ⟨x,t⟩ := e.least.1
  obtain ⟨y,w⟩ := j.1
  exact le_antisymm (j.2 _ _ t) (e.least.2 _ _ w)

/-- 只需核对非首切的读位。首切按原始最低名等式给出。 -/
def Decodes (rows : R5HighBody.Rows K n) (β : (f.book T).grid.E → Label B.H) :=
  let b := f.book T
  ∀ u : b.grid.E, ∀ h : (ofLex u.val).1.val ≠ 0,
    (rows (ofLex u.val).1 h).Matches (R5HighAux.Old.earlier (T z) (ofLex u.val).1 (ofLex u.val).2)
      (ofLex u.val).2 z (e.X.inputs.event b.Y β b.history.marks u)

theorem program {start : Code K 1} {rows : R5HighBody.Rows K n}
    {β : (f.book T).grid.E → Label B.H} (l : f.Lowest T β)
    (q : Solves (R5HighBody.bodies start rows).tables z (T z)) (d : f.Decodes T rows β) :
    (f.book T).physical.Program (f.book T).history e.X.inputs β z rows start :=
  ⟨q,e.X.event e.key (fun u => ((f.book T).grid.bounds u).1.not_gt) (f.first T) (f.base T l),d⟩

/-- 只对实际保留、原图中出现且未用尽名字额度的母列读取身体。 -/
def Readback :=
  let b := f.book T
  letI := numBot (H:=B.H) e.X.h
  (∀ x, (e.X.slice e.key).selected x → (e.X.raw e.key).selected e.X.F x) →
  ∀ a g, (∀ u, b.history.marks a u) → zero B.H < a → Issued B.H a g → Graph.OnDomain (part B.V) g (NatPlus.wObj B.H) →
    (∀ i x, At B.H g i x → b.physical.L.point b.grid.last x = f.tar.len x ∧
      (b.Y b.grid.last).name x = ⊥ ∧
      (e.X.slice e.key).selected x ∧ (e.X.raw e.key).name x < ↑a ∧
      ∀ j t, e.X.inputs.slots.atSlot x j t → t < a) →
    Nonempty (R5WRead.Body e.X.F (e.X.raw e.key) (b.Y b.grid.last) e.opening.closed
      e.X.inputs.slots a (fun x => ∃ i, At B.H g i x))

/-- 五类实事件同时支付并传递。 -/
theorem continues {start : Code K 1} {rows : R5HighBody.Rows K n}
    (chk : Checks B (K+1) n) (st : Stored B T)
    (sol : Solves (R5HighBody.bodies start rows).tables z (T z))
    (g : (f.book T).Graph) (reg : ∀ x, (f.book T).middle x → f.tar.ready f.ranks x)
    (data : TableData (Grid.Detectable.events g.detectable) (f.book T).Y)
    {β : (f.book T).grid.E → Label B.H} (l : f.Lowest T β)
    (names : FirstNames B.H (Grid.Detectable.events g.detectable) β)
    (sheet : Sheet (Grid.Detectable.events g.detectable) (f.book T).Y β)
    (d : f.Decodes T rows β) (trace : ChoiceTrace e.X.inputs (f.book T).Y)
    (win : WindowTrace e.X.inputs (f.book T).Y β)
    (high : ∀ a, (∀ u, (f.book T).history.marks a u) →
      WindowTrace e.X.inputs (f.book T).Y (fun _ => ↑a))
    (body : f.Readback T) : e.opening.Continues (n+1) K := by
  letI := numBot (H:=B.H) e.X.h
  let b := f.book T
  let D : b.grid.Detectable := g.detectable
  have q := f.program T l sol d
  have small := q.small D e.X.names st rfl data sheet
  obtain ⟨c,_,_,pick,sel⟩ := q.assemble D e.X.names st rfl data sheet rfl l
  have cmp := R5HighSend.actual e.X e.key b e.book e.complete rfl rfl rfl e.scale e.value
    chk e.term (f.base T l) data sheet q.runs small sel pick g.priced reg
  have uniq (u : Carrier b.Y) (h : u.chosen = c.chosen) : u = c := by
    cases u; cases c; congr
  refine ⟨b.grid.E,inferInstance,D.events,b.Y,b.grid.first,f.first T,⟨{
    clock := D.clock
    mid := b.grid.mid
    last := b.grid.last
    bottom := fun u => (b.grid.bounds u).1
    len := f.tar.len
    cuts := cmp.laws.cursors
    β := β
    marks := b.history.marks
    table := data
    names := names
    sheet := sheet
    least := l
    small := small
    run := q.runs
    inter := q.inter
    storage := R5HighPay.stored e.R e.X.names
    frozen := b.physical.frozen b.history e.X.names rfl
    prices := ?_
    trace := trace
    size := ?_
    move := fun u v h p => cmp.shift u v h p _
    change := fun _ _ u v h p => cmp.shift u v h p _
    send := ?_
    initialTrace := win
    localTrace := high
    body := ?_ }⟩⟩
  · intro u h
    rw [uniq u (h.trans sel.symm)]
    exact ⟨cmp.laws.rows⟩
  · intro _ x y a
    change e.X.inputs.p.size x ≤ e.X.inputs.p.size y
    exact le_of_not_gt fun w => a.not_gt (Prod.Lex.left _ _ w)
  · intro u h
    rw [uniq u (h.trans sel.symm)]
    exact cmp.send
  intro opt a v k pos t m w
  have beginAt : e.opening.input.event b.Y β b.history.marks b.grid.first = e.X.slice e.key :=
    q.initial
  have raw : b.Y b.grid.first = e.X.raw e.key := f.first T
  erw [beginAt,raw] at opt
  erw [raw]
  apply body opt a v k pos t m
  intro i x atX
  obtain ⟨paid,blank,all,lt⟩ := w i x atX
  have start := all b.grid.first
  erw [beginAt,raw] at start
  exact ⟨paid,blank,start.1,start.2,lt⟩

end Fees
end
end R5HighUp

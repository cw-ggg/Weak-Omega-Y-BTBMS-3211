import R5HighSendPrice
import R5HighEventsPrice

/-! 真实五类事件上的物理比较。首切由纯空价格零决定。 -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
namespace R5HighSend
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WFreeze R5WHistory R5WChoose
open R5WKeys (lengthAt)
open R5HighRoot R5HighUp R5HighEvents HeadClock.OldDef R5HighPrice
open BoundedDef HullTriangle
noncomputable section
variable {B : Base}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {R : RawModel (Tests B.V)} {K n : ℕ}
  {A C J Key : Type} [LinearOrder A] [LinearOrder C] [LinearOrder J] [LinearOrder Key]
  {P : R5WKeys.Parts B.H A J} {ord : R5WKeys.TextOrder R B.H A}
  {d h : Num B.V → Num B.V} {A₀ : Raw (Tests B.V)}
  {sound : R5WPrices.Sound R (decoderFor (K+1))} {names : BareRun.Named B.H}
  {trim : R5WPrices.Trim ord (R5WPrices.pureZero sound names) C}
  {tar : R5HighPrice.Table R (decoderFor (K+1)) P trim.alpha K n} {z : Ranks B.H C K}

variable (Y₀ : Request R B.H (decoderFor (K+1)) d A₀) (key : Keys B.V (WithBot Key))
    (b : R5HighEvents.Book tar z (WithBot Key) (O B.H))
    (book : R5WHistory.Book R B.H (decoderFor (K+1)) (audit (K+1)) d h)
    (top : R5WKeys.Complete R ord P)

omit [LinearOrder Key] in
theorem clearRule (len : tar.len = lengthAt R B.H)
    (check : R5WKeys.Checked R (decoderFor (K+1)))
    (top : R5WKeys.Complete R ord P) : R5HighEvents.Book.Clear tar := by
  intro x i l
  rw [len] at l
  exact R5HighPrice.blank_iff (K := K) (n := n) sound top names check trim l

variable (init : b.init = (Y₀.raw key).member) (text : b.key = key.value)
  (size : b.size = Y₀.inputs.p.size)

include init text size book top in
theorem first : b.Y b.grid.first = Y₀.raw key := by
  have ok := (R5WLinkPrices.checked_layers R names book.finalCheck Y₀.old Y₀.fall).1
  rw [b.first_fibre (clearRule b.len ok top)]
  dsimp only
  rw [init,text,size]
  rfl

/-- 同一次运行中的实际移位、全部保留名的发送者、以及游标支付规则。 -/
structure Comparison (β : b.grid.E → Label B.H) (c : Carrier b.Y) : Prop where
  laws : (tar.tariff z b.grid).Laws c
  shift : ∀ g e, g < e → (∀ j, j < e → j ≤ g) → ∀ a, Shift (b.Y g) (b.Y e) a
  send : ∀ a, (∀ e, b.history.marks a e) → R5HighPay.Senders c β a

variable {β : b.grid.E → Label B.H} {C₀ : Events B.V b.grid.E}
  {jobs : Carrier b.Y}

include init text size book top in
theorem actual (scale : R5WRender.Scale R ord Key)
    (value : ∀ x i, key.value x i = ↑(scale.value (x,.cut i)))
    (chk : Checks B (K+1) n) (term : ∀ i, terminal (K+1) n (Tests B.V) (d i))
    (base : β b.grid.first = ↑(zero B.H)) (data : TableData C₀ b.Y) (sheet : Sheet C₀ b.Y β)
    (run : Y₀.inputs.Runs b.Y β b.history.marks)
    (small : Def B.V (up {C₀.code} mark) (fun y => b.history.marks y.2 y.1))
    (sel : jobs.chosen = fun e => (Y₀.inputs.event b.Y β b.history.marks e).selected)
    (pick : jobs.chosen = b.history.pick) (priced : b.Priced)
    (reg : ∀ x, b.middle x → tar.ready z x) : Comparison b β jobs := by
  have raw := first Y₀ key b book top init text size
  have bot (e) := (b.grid.bounds e).1
  have rd := Y₀.inputs.readable Y₀.names data sheet small
  have s := stock Y₀ key bot raw base rd
  obtain ⟨X,dx,_⟩ := sourceFacts Y₀ key book s
  have anchor (e) (l : b.grid.first < e) (x) (m : (b.Y e).member x) : (Y₀.slice key).selected x := by
    have a := jobs.earlier _ _ m _ l
    rw [sel,Y₀.event key (marks := b.history.marks) (fun e => (bot e).not_gt) raw base] at a
    exact a
  have rows (e) (l : b.grid.first < e) (x) (m : (b.Y e).member x) :=
    physical X chk (by rw [dx]; exact term) top b.len (anchor e l x m)
  have mid (x) : jobs.chosen b.grid.mid x ↔ b.middle x := by rw [pick,b.mid]
  have ok := (R5WLinkPrices.checked_layers R names book.finalCheck Y₀.old Y₀.fall).1
  have clear := clearRule b.len ok top
  have w := b.laws clear priced (fun x m => rows _ b.grid.before _
    (jobs.subset _ _ ((mid x).mpr m))) reg jobs pick
  have pay := pulse w b.len rows (fun x m => reg _ ((mid x).mp m))
  obtain ⟨_,_,_,⟨M⟩⟩ := panel Y₀ key book bot raw base rd sel top scale value w.cursors
    (fun x _ => b.first_point clear x)
    (fun e x m => (w.bound m).trans_eq (congrFun b.len x)) (fun _ _ => rfl)
    (fun e x => congrFun (congrFun text x) (w.cursors.cut e x)) (fun _ x => congrFun size x)
  exact ⟨w,fun g e l prev a => M.move pay data jobs (fun _ => a) g e l prev,
    M.send pay data sheet run small sel⟩

#print axioms first
#print axioms actual
end
end R5HighSend

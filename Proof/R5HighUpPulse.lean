import R5HighUpFibre

/-! 改变非成员的游标不改变实际幸存者的支付和相邻阈值。 -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 12000
namespace R5HighUp.Fees.Correct
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock BoundedDef HullTriangle R5WDescent R5WChoose R5HighEvents R5HighPay
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old (Oracle)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {e : Entry B.H K n z} {f : Fees (B:=B) e}
    {T : Obj B → Oracle K (n+6) B} {cut : (f.book T).grid.E → Obj B → Num B.V}
    {β : (f.book T).grid.E → Label B.H} {c : Carrier (f.fibres T cut)} (ok : f.Correct T cut)

include ok

theorem laws (priced : (f.book T).Priced)
    (rows : ∀ x, (f.book T).middle x → f.tar.Row x)
    (reg : ∀ x, (f.book T).middle x → f.tar.ready f.ranks x)
    (pick : c.chosen = (f.book T).history.pick) : (f.book T).physical.L.Laws c := by
  let old : Carrier (f.book T).Y := ⟨c.chosen,c.subset,c.earlier,c.full⟩
  have a := (f.book T).laws (R5HighSend.clearRule f.len e.check e.complete) priced rows reg old pick
  refine ⟨a.read,a.blank,a.high,a.increasing,?_,?_⟩
  · intro g t l x m r
    have q := Tariff.Laws.step (c:=c) m l
    rw [ok.name q,ok.name m,ok.key q,ok.key m]
    exact a.same g t l x m r
  intro x m r
  rw [ok.name (u:=(f.book T).grid.last) (x:=x) m]; exact a.empty x m r

variable (w : (f.book T).physical.L.Laws c)

def adjusted : Cursors B.H (f.fibres T cut) where
  cut := cut
  mono x g t l m := by
    rw [ok.atMember g x (Tariff.Laws.step (c:=c) m l),ok.atMember t x m]
    exact w.mono x g t l m
  hit t ne many x m j v := by
    rw [ok.atMember t x m] at v
    obtain ⟨g,l,u⟩ := w.hit t ne many x m j v
    exact ⟨g,l,by rw [ok.atMember g x (Tariff.Laws.step (c:=c) m l.le)];exact u⟩
  read g t l x m d := by
    rw [ok.atMember g x (Tariff.Laws.step (c:=c) m l),ok.atMember t x m] at d
    exact w.same _ _ l _ m d

include w in
theorem pulse (rows : ∀ u, (f.book T).grid.first < u → ∀ x, (f.fibres T cut u).member x → f.tar.Row x)
    (reg : ∀ x, c.chosen (f.book T).grid.mid x → f.tar.ready f.ranks x) :
    R5HighSend.Pulse e.R (decoderFor (K+1)) e.split (f.fibres T cut) cut := by
  have a := R5HighSend.pulse (tar:=f.tar) (z:=f.ranks) w f.len rows reg
  intro g t adj x m ne
  have eq := ok.atMember g x (Tariff.Laws.step (c:=c) m adj.1.le)
  rw [eq,ok.atMember t x m] at ne
  rw [eq]
  obtain ⟨l,r⟩ := a g t adj x m ne
  refine ⟨l,fun y q j s => ?_⟩
  rw [ok.atMember g y (Tariff.Laws.step (c:=c) q adj.1.le),ok.atMember t y q]
  exact r y q j s

theorem comparison {C : Events B.V (f.book T).grid.E}
    (chk : Checks B (K+1) n) (l : f.LowestAt T cut β)
    (data : TableData C (f.fibres T cut)) (sheet : Sheet C (f.fibres T cut) β)
    (run : e.X.inputs.Runs (f.fibres T cut) β (f.book T).history.marks)
    (small : Def B.V (up {C.code} mark) (fun y => (f.book T).history.marks y.2 y.1))
    (sel : c.chosen = fun u => (e.X.inputs.event (f.fibres T cut) β (f.book T).history.marks u).selected)
    (pick : c.chosen = (f.book T).history.pick) (priced : (f.book T).Priced)
    (reg : ∀ x, (f.book T).middle x → f.tar.ready f.ranks x) :
    (f.book T).physical.L.Laws c ∧
    (∀ g u, g < u → (∀ j, j < u → j ≤ g) → ∀ a, Shift (f.fibres T cut g) (f.fibres T cut u) a) ∧
    ∀ a, (∀ u, (f.book T).history.marks a u) → Senders c β a := by
  let b := f.book T
  have bot (u) := (b.grid.bounds u).1
  have rd := e.X.inputs.readable e.X.names data sheet small
  have s := R5HighSend.stock e.X e.key bot ok.raw (ok.base l) rd
  obtain ⟨X,dx,_⟩ := R5HighSend.sourceFacts e.X e.key e.book s
  have anchor (u) (a : b.grid.first < u) (x) (m : (f.fibres T cut u).member x) :
      (e.X.slice e.key).selected x := by
    have v := c.earlier _ _ m _ a
    rw [sel,ok.initial l] at v
    exact v
  have rows (u) (a : b.grid.first < u) (x) (m : (f.fibres T cut u).member x) :=
    R5HighSend.physical X chk (by rw [dx]; exact e.term) e.complete f.len (anchor u a x m)
  have mid (x) : c.chosen b.grid.mid x ↔ b.middle x := by rw [pick,b.mid]
  have pay := ok.laws priced (fun x m => rows _ b.grid.before _
    (c.subset _ _ ((mid x).mpr m))) reg pick
  have q := ok.pulse pay rows (fun x m => reg _ ((mid x).mp m))
  have cl := R5HighSend.clearRule f.len e.check e.complete
  obtain ⟨_,_,_,⟨M⟩⟩ := R5HighSend.panel e.X e.key e.book bot ok.raw (ok.base l) rd sel
    e.complete e.scale e.value (ok.adjusted pay)
    (fun x _ => (ok.first x).trans (b.first_point cl x))
    (fun u x m => (ok.atMember u x m).le.trans ((pay.bound m).trans_eq (congrFun f.len x)))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨pay,fun g u a h v => M.move q data c (fun _ => v) g u a h,
    M.send q data sheet run small sel⟩

end
end R5HighUp.Fees.Correct

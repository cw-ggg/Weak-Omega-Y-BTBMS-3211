import R5HighSendReply

/-! 相邻切的一般移位与正名发送者。事件序只需线序。 -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace R5HighSend
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WBranches R5WFreeze R5WHistory R5WCode R5KProgram
open R5WCrossStep (Below depth)
open R5WChanges (Copy lookup used query count Boundary Diff)
open R5WReselectSend (Record Check Bill Scan)
open R5WRender (entire originAt)
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {u : Num V → Old V} {L : Old V → Prop} {n : ℕ} {D : Decoder n}
  {x y f h : Old V} {z w s t v i j k r : Num V}
open R5WKeys (lengthAt suffix cell Parts TextOrder Complete)
variable {E A B K : Type} [LinearOrder E] [LinearOrder A] [LinearOrder B] [LinearOrder K]
  {X : Facts R H D u L} {T : E → Fibre H (WithBot K) (O H)}
  {p : Parts H A B} {cut : E → Old V → Num V} {g e : E}
open R5HighCuts R5HighPay R5WChoose BoundedDef HullTriangle
variable {P : Inputs H} {β : E → Label H} {F : O H → E → Prop}
  {C : Events V E} {c : Carrier T}

namespace Panel
variable (M : Panel X p T cut) (pay : Pulse R D p T cut)
    (data : TableData C T) (sheet : Sheet C T β)
    (run : P.Runs T β F) (small : Def V (up {C.code} mark) (fun z => F z.2 z.1))
    (sel : c.chosen = fun e => (P.event T β F e).selected)
include M pay data

theorem move (c : Carrier T) (b : E → Label H) :
    ∀ g e, g < e → (∀ t, t < e → t ≤ g) → Shift (T g) (T e) (b g) := by
  intro g e lt prev
  exact M.shift pay ⟨lt,prev⟩ (fun x m => c.subset _ _ (c.earlier _ _ m _ lt)) data _

include sheet run small sel

theorem send (a : O H) (keep : ∀ e, F a e) : Senders c β a := by
  intro g e lt prev x pick was low fall
  have adj : Adjacent g e := ⟨lt,prev⟩
  have mx : (T e).member x := by
    apply c.full _ ⟨⟨g,lt⟩⟩
    intro t l
    rcases (prev t l).eq_or_lt with rfl|h
    · exact pick
    exact c.earlier _ _ (c.subset _ _ pick) _ h
  have lx := M.first _ _ lt _ mx
  rw [M.name] at was
  have ne : cut g x ≠ cut e x := by
    intro eq
    rw [eq,← M.name] at was
    exact fall.ne was
  obtain ⟨z,f,load,m,par,slot⟩ := (R5WFreeze.label_iff R).mp was
  obtain ⟨j,s,v,b⟩ := frame X lx load
  obtain ⟨y,h⟩ : ∃ y, Answer R (head R z) (cut e x) y := by
    by_cases l : cut e x < len R (head R z)
    · exact ⟨_,.inl ⟨l,rfl⟩⟩
    exact ⟨_,.inr ⟨l,rfl⟩⟩
  obtain ⟨uy,now,_⟩ := M.readAnswer mx lx load (x := x) (fun _ _ _ => Iff.rfl) h
  rw [← b.lines _ (.inl rfl)] at par h
  rw [M.changed pay adj mx ne] at h
  have full : R5WChanges.Full R (X.d j) := (X.history.finalCheck j).2.2.2.2.2.2.2.2.1
  have row := (((X.src.inspect j).layer b.listed).2 _ b.bound (base_le R _ _)).1
  have ok := full.atRow b.listed b.bound par
  have rd := P.readable X.names data sheet small
  have sub (w : Old V) (hit : (P.event T β F e).selected w) : (T e).member w :=
    c.subset e w (by rw [sel]; exact hit)
  have sl : Slot R H x m a := ⟨_,_,load,slot⟩
  obtain ⟨i,w,path,rel,hit,exit,eq⟩ := R5HighSend.find X.names rd ((run e a).mp (keep e)) low fall
    row ok par h (X.toStock.ledger lx load) (.inr ⟨_,_,rfl,sl⟩) uy (R5WChanges.here R sl) now
    (fun i w l rec mw => M.aligned pay adj b mx load par.1 ne i w l rec (sub w mw))
  refine ⟨w,by rw [sel]; exact hit,eq,M.strict pay adj b mx load par.1 ne par path ?_ rel (sub _ hit)⟩
  rw [exit]; exact h

/-- 把实际发送者经当前纤维的贪心最优性变成可替换项。 -/
theorem localColumn (B₀ : R5HighFuse.Base H) (tr : ChoiceTrace P T)
    (size : ∀ e x y, P.p.rank x ≤ P.p.rank y → (T e).size x ≤ (T e).size y)
    (a : O H) (keep : ∀ e, F a e) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    Nonempty (Local C c β P.D P.p a) := by
  have change := M.move pay data c (fun _ => ↑a)
  have senders := M.send pay data sheet run small sel a keep
  letI := numOrder H
  letI := numBot (H := H) P.h
  exact R5HighPay.column P B₀ data tr size a keep change senders (sel.trans (P.taken run))

#print axioms move
#print axioms send
#print axioms localColumn
end Panel
end
end R5HighSend

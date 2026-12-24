import R5WChangesRegister

/-! Physically matched senders on an internally finite history. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5WChanges
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open OneY.PairPTO.ACA Second R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal
open R5WHistory (Answer Parent CheckRow Reaches Listed Inspect reply)
noncomputable section
variable {U E K S : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : Nat}
  (P : Setup C H n K S) (g : U) (e : E) (x : Old V) (a : O H)

/-- One ledger on the visible stack. The arguments to `name` are stored
numbers, including zero. Only positions actually named need be ordered. -/
structure Ledger (H : HeadData V) where
  rel : Num V → Old V → Prop
  read : Def V (up {nat} old) (fun z => rel z.1 z.2)
  name : Num V → Label H
  used : Set (Num V)
  strict : StrictMonoOn name used
  ticket : ∀ i b, zero H < b → R.S i ∈ used → name (R.S i) = ↑(b : O H) → ∃ z, rel i z ∧ Ticket H b z

/-- Data read from the two cuts. No existence of a selected mother is assumed. -/
structure Drop where
  origin : Num V
  stack : Num V
  base : Num V
  t : Num V
  k : Num V
  m : Num V
  y : Num V
  seen : Listed R origin base stack
  index : t < len R stack
  above : base ≤ t
  prior : Parent R (get R stack t) k m
  current : Answer R (get R stack t) (R.S k) y
  book : Ledger R H
  source : R.S m ∈ book.used
  target : y ∈ book.used
  old : book.name (R.S m) = ↑a
  now : book.name y = (P.raw e).name x
  align : ∀ i z, i < t → book.rel i z → (P.actual (view V g) e).member z →
    let p := reply R (query R stack t k) i
    p ∈ book.used ∧ book.name p = (P.raw e).name z ∧ ∀ j, p = R.S j → j < i

def Least (b : Label H) :=
  letI := numOrder H
  letI := numBot (H := H) P.h
  (P.actual (view V g) e).leastBad P.D b

variable {R P g e x a}
namespace Drop
variable (d : Drop R P g e x a)

abbrev ask := query R d.stack d.t d.k

theorem find (v : P.run g) (valid : Inspect R d.origin) (check : Full R d.origin)
    (k : P.kept (view V g) a e) (drop : (P.raw e).name x < ↑a) :
    ∀ b, Least P g e b → b ≤ (P.raw e).name x →
      ∃ i z, OnRoute R d.ask d.t d.m d.y i ∧ d.book.rel i z ∧ P.picked (view V g) e z ∧
        reply R d.ask i = d.y ∧ (P.raw e).name z = (P.raw e).name x := by
  intro b low le
  have c := check.atRow d.seen d.index d.prior
  have row := ((valid.layer d.seen).2 _ d.index d.above).1
  have init := start c row d.prior d.current (fun h =>
    drop.ne (d.now.symm.trans ((congrArg d.book.name h).trans d.old)))
  obtain ⟨r,atM,t⟩ := d.book.ticket _ _ ((P.request v _ _).mp k).1 d.source d.old
  obtain ⟨i,z,w,h,p,minimal⟩ := search R P d.ask d.t d.m d.y g e d.book.rel d.book.read init
    ⟨r,atM,(enrolled v k t).1⟩
  obtain ⟨used,eq,smaller⟩ := d.align i z w.1 h (present v p)
  by_cases hit : reply R d.ask i = d.y
  · exact ⟨i,z,w,h,p,hit,eq.symm.trans ((congrArg d.book.name hit).trans d.now)⟩
  obtain ⟨j,l,step,next⟩ := follow c init.1 w smaller hit
  have lt : d.y < R.S j := by
    rcases R.cases_num d.y with zero|⟨q,f⟩
    · rw [zero,R.z,R.s,R.M.lt_next_iff]; exact R.M.zero _
    rw [f,R.s,R.M.lt_next_iff,R.M.next]
    exact (next.2.2 q f).1
  have useJ : R.S j ∈ d.book.used := step ▸ used
  have high : b < (P.raw e).name z := le.trans_lt (d.now ▸
    (d.book.strict d.target used (lt.trans_eq step.symm)).trans_eq eq)
  obtain ⟨u,name,keep⟩ := higher v p b low high
  obtain ⟨s,along,ticket⟩ := d.book.ticket j u ((P.request v _ _).mp keep).1 useJ
    ((congrArg d.book.name step.symm).trans (eq.trans name))
  exact (minimal j l next s along (enrolled v keep ticket).1).elim
end Drop
end
end R5WChanges

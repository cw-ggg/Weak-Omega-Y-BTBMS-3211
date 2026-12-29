import R5HighUpPay
import R5HighRootSlice
import R5HighCheck

/-! 同一条旧降列、实际高界程序、清根母列及带跨层比较的首切。 -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 10000
namespace R5HighUp
open OmegaY.PTO OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second
open R5WDescent R5WFreeze R5WHistory R5HighPay HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {K n : ℕ} {z : Old V}
  {P : R5HighAux.Old.Tables K (n+6)}

section
variable [LinearOrder (Num V)] [Zero (Num V)]

structure Entry (H : HeadData V) (K n : ℕ) (z : Old V) where
  R : RawModel (Tests V)
  d : Num V → Num V
  t : Num V → Num V
  graph : ∀ i y, Descent.At (Tests V) (Reduct.read V z.val) i y ↔ d i = y
  term : ∀ i, terminal (K+1) n (Tests V) (d i)
  height : ∀ i, Tests V (R5HighCheck.t K n) (d i) (d i)
  book : Book R H (decoderFor (K+1)) (R5HighRoot.audit (K+1)) d t
  tables : Tables R (K+1) t
  check : R5WKeys.Checked R (decoderFor (K+1))
  sound : R5WPrices.Sound R (decoderFor (K+1))
  profile : ∀ i, R5WKeys.Profile R (d i)
  X : R5HighRoot.Request R H (decoderFor (K+1)) d R.toRaw
  A : Type
  B : Type
  L : Type
  [texts : LinearOrder A]
  [parts : LinearOrder B]
  [pages : LinearOrder L]
  order : R5WKeys.TextOrder R H A
  split : R5WKeys.Parts H A B
  scale : R5WRender.Scale R order L
  key : Keys V (WithBot L)
  complete : R5WKeys.Complete R order split
  reads : R5WKeys.Reads R split key
  value : ∀ x i, key.value x i = ↑(scale.value (x,.cut i))
  localKey : Safe.LocalKey H key

attribute [instance] Entry.texts Entry.parts Entry.pages

namespace Entry
variable (e : Entry H K n z)

def opening : Opening H :=
  ⟨e.X.inputs,WithBot e.L,O H,e.X.I,O H,e.X.raw e.key,R5WBlocks.pool e.R e.d H e.X.key e.X.r⟩

theorem bad : e.opening.Bad := by
  obtain ⟨v,h⟩ := e.X.candidate e.key e.check e.complete e.reads
  exact ⟨↑(zero H),v,h⟩

theorem least :
    let q := e.opening
    letI := numOrder H
    letI := numBot (H := H) q.input.h
    q.first.leastBad q.input.D ↑(zero H) :=
  e.X.least e.key e.check e.complete e.reads
end Entry
end

theorem entry (x : Case P) : letI := numOrder x.B.H
    ∃ _ : Zero (Num x.B.V), Nonempty (Entry x.B.H K n x.z) := by
  letI := numOrder x.B.H
  obtain ⟨o,R,d,t,g,m,b,l,s,a,p,⟨X⟩⟩ := R5HighRoot.graph x.ready x.checks x.graph
  letI := o
  obtain ⟨A,B,L,u,v,w,j,f,e,k,c,r,i,q⟩ := R5HighRoot.render R x.ready.names
  letI := u
  letI := v
  letI := w
  refine ⟨o,⟨R,d,t,g,m,?_,b,l,s,a,p,X,A,B,L,j,f,e,k,c,r,i,q⟩⟩
  have eq : Eliminate.relation x.B.H = Tests x.B.V :=
    funext fun j => funext fun y => funext fun z => propext (x.ready.names.ok j y z)
  intro y
  rw [← eq]
  exact R5HighCheck.terminal x.checks (by rw [eq]; exact m y)

end
end R5HighUp

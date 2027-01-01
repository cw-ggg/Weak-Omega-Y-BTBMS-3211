import R5ZChainArmsLedger

/-! 纯弱表直接父不等式给出零支判据和一般局部比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open WeakE.Cover (Letter Shape)
open R5ZChain.HZY (C)
open R5ZChain.HZY.Zero (Aligned)
open R5PointAnchor (child code)
open R5TriProbe (R)
variable {T : Table} {p : Rates} {F : Table → Rates → Prop} {r : Graph} {n m : ℕ}

theorem Book.schedule (b : Book F) (h : F T p) (v : Below (bills T p) r) : Schedule T r := by
  refine ⟨fun U s => ∃ t, F U t ∧ Below (bills U t) s,⟨p,h,v⟩,?_⟩
  rintro U s ⟨t,k,y⟩
  right;constructor
  · intro x l u
    obtain ⟨z,j,w⟩ := b.trim k l u
    exact ⟨_,fun ⦃_ _ _⦄ e => ⟨(bills_trim j e).1,y (bills_trim j e).2⟩,z,w,fun ⦃_ _ _⦄ a => a⟩
  intro x g a w q l n
  obtain ⟨t',δ,d,u⟩ := b.step k w q l n
  refine ⟨_,δ,_,d.budget,y (lower_bill l (peak_edge q)),?_,t',u,fun ⦃_ _ _⦄ e => e⟩
  intro β i j e
  have z := bills_step d (b.active k) l e
  clear e
  induction z with
  | lift c o m z => exact .lift c o m (y z)
  | seam c ne m l z => exact .seam c ne m l (y z)
  | cheaper _ f ih => exact .cheaper ih f
  | via _ _ ih ig => exact .via ih ig

theorem Book.price (b : Book F) (h : F T p) {X : WeakE.Segment} {z : R5WReselectReview.Cut}
    (y : Models X (bills T p)) (sh : Shape X) (e : X.val = code z) (l : Aligned T (code z)) :
    wt 4 T ≤ R z := R5ZChainArms.price (b.schedule h (fun ⦃_ _ _⦄ v => v)) y sh e l

def Limited (T : Table) (p : Rates) := ∀ ⦃h i j⦄, 4 ≤ i → RecordEdge T h i j → p h i j ≤ top

theorem initial_bills (l : Limited T p) (w : T.n = n+3) : Below (bills T p) (strip n) := by
  rintro v _ _ ⟨h,i,j,k,b,rfl,rfl,c⟩
  have := Table.lt b.bit;have := Table.bound b.bit
  exact ⟨by omega,by omega,by omega,c.trans (l k b)⟩

theorem Book.zero (b : Book F) (m : ℕ → ℕ)
    (f : ∀ n, ∃ p, F (board (point (n+1) (m n))) p ∧ Limited (board (point (n+1) (m n))) p) :
    OmegaY.PTO.rho (R5ZChain.branch 0 0) < R C := by
  apply strip_bound m;intro n
  obtain ⟨p,h,v⟩ := f n
  exact b.schedule h (initial_bills v (by rw [width];unfold locX size;omega))
end R5ZChainArms

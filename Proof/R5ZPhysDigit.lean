import R5ZPhysEntry

/-! §9.1 任意准入列与实价分段。以已定价的旧列及旧表累计窗口为参数。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
open OmegaY.Normalization.Scale (Addr Table Loc len code code_order)
open OmegaY.Expansion.Dynamics (Expr)
open R5Z.OY.Physical (Marks Runs)
variable {E : Forest} {c : ColAddr} {A : Table} {S : Stack} {q p i : ℕ} {b h : Addr}
  {fee : ℕ → Addr → Key} {L : Marks} {s : Expr} {X : List ℕ}

/-- 真实相邻换父点。实余价按上一段末址以上的真行定价。 -/
def Switch (A : Table) (fee : ℕ → Addr → Key) (S : Stack) (E : Forest) (c : ColAddr)
    (q : ℕ) (b : Addr) (p : ℕ) (U : OmegaY.Normalization.Scale.Column) :=
  ∃ k X, (parents E c)[k]? = some q ∧ (parents E c)[k+1]? = some p ∧ p < q ∧
    OY.Physical.Window A b (prices S) (whereLive S) (query E c (k+1)) fee ∧
    OY.Trace U (p+1) (b < ·) X ∧ OY.Physical.Pricing A fee (b < ·) X (tokens ((row E c).drop (k+1)))

inductive Placed (A : Table) (fee : ℕ → Addr → Key) (S : Stack) (E : Forest) (c : ColAddr) :
    ℕ → Addr → Marks → Prop where
  | stop {q : ℕ} {b : Addr} : Loc A q b → Placed A fee S E c q b []
  | more {q p : ℕ} {b h : Addr} {L : Marks} : Loc A q b → b < h → Switch A fee S E c q b p (OY.Physical.fill A p h L) →
      Placed A fee S E c p h L → Placed A fee S E c q b ((p,h)::L)

theorem Placed.runs (std : IsStd E) (atS : StackAt E c S) (o : A.Ordered)
    (d : Placed A fee S E c q b L) : Runs A q b L := by
  induction d with
  | stop z => exact .stop z
  | more loc rise sw _ ih =>
    obtain ⟨k,X,left,right,lt,window,t,pay⟩ := sw
    have y := native_bound std atS (List.prefix_refl _) left right lt
    exact .more loc rise (window.turn (native_bypass std atS _)
      (ih.core o (Nat.lt_succ_self _)).1 ih.first t pay y) ih

theorem native_plan (std : IsStd E) (atS : StackAt E c S) (o : A.Ordered) (old : Previous A fee S)
    (a : (parents E c)[0]? = some q) (d : Placed A fee S E c q b L)
    (t : OY.Trace (OY.Physical.fill A q b L) S.length (fun _ => True) X)
    (k : OY.Physical.Pricing A fee (fun _ => True) X (tokens (row E c))) :
    OY.Physical.Plan A S.length (OY.Physical.fill A q b L) := by
  have l := (parent_lt (std_inL std).1 a).trans_eq atS.len.symm
  have r := d.runs std atS o
  exact .inr ⟨q,b,L,l,r,(native_entry std atS old a t k).entry (r.core o l).1,rfl⟩

theorem native_digit (w : 0 < len s) (std : IsStd E) (atS : StackAt E c S)
    (width : S.length = len s) (old : Previous (code s) fee S)
    (a : (parents E c)[0]? = some q) (d : Placed (code s) fee S E c q b L)
    (t : OY.Trace (OY.Physical.fill (code s) q b L) S.length (fun _ => True) X)
    (k : OY.Physical.Pricing (code s) fee (fun _ => True) X (tokens (row E c))) :
    ∃! m, OY.Physical.Word s w m X ∧
      ∀ g j, OY.Pays (OY.Physical.digit s w m) g j ↔ OY.Physical.Event (code s) ((q,b)::L) g j := by
  have y := native_plan std atS (code_order s) old a d t k
  rw [width] at y t
  obtain ⟨m,z,_⟩ := (OY.Physical.plan_digit w).mp y
  have word : OY.Physical.Word s w m X := by rw [OY.Physical.Word,z]; exact t
  refine ⟨m,⟨word,fun g j => ?_⟩,?_⟩
  · rw [z];exact (d.runs std atS (code_order s)).events (code_order s)
  intro n p
  exact le_antisymm ((OY.Physical.word_order p.1 word).mp le_rfl)
    ((OY.Physical.word_order word p.1).mp le_rfl)

end R5Z.Phys

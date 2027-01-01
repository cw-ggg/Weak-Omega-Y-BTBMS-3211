import R5ZFrontYEntriesBlocks

/-! Physical origins under the heavy part of bill/contract in read_y.cpp.
    Ordinary exponents are arbitrary here because they contain no tip. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontYEntries
open R5ZTipStruct (Tree Packet Grade)
open R5Z.Cantor.Weak (Word)
open OmegaY.Normalization.Scale (code)
open OmegaY.Expansion.Dynamics (Expr)
open R5Z.Outer (records)
open R5ZZoneYRun (fullHead)

variable {p h : YTip} {ps : List TreeY} {v : Word} {a t : Pack} {ts : List TreeY}

/-- The head is retained for a nonempty low packet. -/
def wrap (h : YTip) (a : Pack) (ps : List TreeY) (v : Word) : TreeY :=
  match a with
  | .mk [] [] => .mk h (.mk ps v)
  | _ => .mk h (.mk (.mk h a :: ps) v)

open Classical in
noncomputable def contract : TreeY → Pack
  | .mk h (.mk ps v) =>
    if ∃ a l, ps = .mk h a :: l ∧ a ≠ .mk [] [] then .mk ps v
    else .mk (.mk h (.mk [] []) :: ps) v

theorem packet_cons : Has p (.mk (.mk h a :: ps) v) ↔
    p = h ∨ Has p a ∨ Has p (.mk ps v) := by
  simp [Has,Packet.walk,Tree.walk]

theorem tree_tip : On p (.mk h a) ↔ p = h ∨ Has p a := by
  simp [On,Tree.walk,Has]

theorem bill_heads : On p (wrap h a ps v) ↔ Has p (.mk (.mk h a :: ps) v) := by
  obtain ⟨_|_,_|_⟩ := a <;> simp [wrap,tree_tip,Has,Packet.walk,Tree.walk]

theorem contract_heads (y : TreeY) : Has p (contract y) ↔ On p y := by
  obtain ⟨h,⟨ps,v⟩⟩ := y
  rw [contract,tree_tip];split
  next e =>
    obtain ⟨a,l,rfl,_⟩ := e
    rw [packet_cons];tauto
  rw [packet_cons]
  simp [Has,Packet.walk]

theorem Below.trans {r : YTip} (a : Below p h) (b : Below h r) : Below p r := by
  induction b with
  | self => exact a
  | price i j _ ih => exact .price i j ih
  | high i j _ ih => exact .high i j ih
  | weak i _ ih => exact .weak i ih

theorem Occurs.sub (o : Occurs h ts) (j : Below p h) : Occurs p ts := by
  obtain ⟨x,u,b,v,k⟩ := o
  exact ⟨x,u,b,v,j.trans k⟩

/-- A physical packet may be reused, shortened at a detached child, or
    unbilled repeatedly. The original outer low packet need not be copied. -/
inductive Supplied (ts : List TreeY) : Pack → Prop where
  | fee {j : ℕ} {c : List (ℕ × Pack)} {l : List TreeY} {i : ℕ} {w : Pack} :
      Occurs (.odd j c l) ts → (i,w) ∈ c → Supplied ts w
  | zone {k : Grade} {x : Word} {w : List Pack} {a : Pack} :
      Occurs (.even k x w) ts → a ∈ w → Supplied ts a
  | left {h : YTip} {a : Pack} {l : List TreeY} {v : Word} :
      Supplied ts (.mk (.mk h a :: l) v) → Supplied ts a
  | tail {h : YTip} {a : Pack} {l : List TreeY} {v : Word} :
      Supplied ts (.mk (.mk h a :: l) v) → Supplied ts (.mk l v)
  | restore {l : List TreeY} {v : Word} {y : TreeY} :
      Supplied ts (.mk l v) → y ∈ l → Supplied ts (contract y)
  | plain (v : Word) : Supplied ts (.mk [] v)

theorem Supplied.occurs (a : Supplied ts t) (b : Has p t) : Occurs p ts := by
  induction a with
  | fee o i => exact o.sub (.price i b (.self _))
  | zone o i => exact o.sub (.weak (R5ZTipStruct.collect_mem.mpr ⟨_,i,b⟩) (.self _))
  | left _ ih => exact ih (packet_cons.mpr (.inr (.inl b)))
  | tail _ ih => exact ih (packet_cons.mpr (.inr (.inr b)))
  | restore _ j ih =>
    apply ih
    rw [Has,Packet.walk,List.append_nil,←List.flatMap_def]
    exact List.mem_flatMap.mpr ⟨_,j,(contract_heads _).mp b⟩
  | plain => simp [Has,Packet.walk] at b

theorem Supplied.block {K : Type} [LinearOrder K] {key : YTip → K} {g : Grade}
    {vs : List Word} {d k m n : ℕ} {s u : Expr} {b f : Word}
    (a : Supplied ts t) (i : Has (.even g b (vs.map bare)) t)
    (p : Cap (records (code s) (2+d)))
    (e : R5ZTipCompress.YSide.frame.install b vs = some f)
    (h : u.val = fullHead f) (r : Whole s u d k) :
    Block s ts (dst key n) m (2+d) (2+d+1+k) :=
  Block.literal p (a.occurs i) e h r
end R5ZFrontYEntries

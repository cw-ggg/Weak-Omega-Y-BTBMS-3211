import R5ZStableCrownBTPass
set_option maxHeartbeats 1800000
namespace R5ZStableCrownBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5ZStableInflate
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d D W V J H K : Forest} {s : List Key} {R P T B : Stack} {a c l : Column} {z p q x : ℕ}
open R5ZStableBT (decodeHead stable decode_std)
open R5Z.HistStart.Bare
variable {path : List ℕ} {r t : Charges} {i j n u : ℕ} {b Y U : Column} {v : BPacket}

/-- readBT 见首件正高时补两裸，见第二件正高时补一裸。 -/
inductive Pad (u : ℕ) : Column → ℕ → Column → Prop where
  | zero {H : Forest} {Y : Column} : H ≠ Tree.empty → Pad u ((u,H)::Y) u ((u,H)::Y)
  | one {p : ℕ} {H : Forest} {Y : Column} : H ≠ Tree.empty →
      Pad u ((u,Tree.empty)::(p,H)::Y) p ((p,H)::Y)
  | two {p : ℕ} {Y : Column} : Y ≠ [] → Pad u ((u,Tree.empty)::(p,Tree.empty)::Y) p Y

/-- 这里附件是任意多个连续双宿主，余包空。 -/
def ReadFee (z : ℕ) (path : List ℕ) (e : ℕ × Forest) (f : ℕ × BPacket) : Prop :=
  e.1 ∈ path ∧ f.1 = path.idxOf e.1 ∧
  e.2 = forest (List.replicate e.2.cols.length (bar z 2)) ∧
  f.2 = .mk (List.replicate e.2.cols.length (.mk .dual (.mk [] Tree.empty))) Tree.empty

/-- 写出时在真正的付款包中数前导双宿主，并检验拆后余包空。 -/
def WriteFee (z : ℕ) (path : List ℕ) (f : ℕ × BPacket) (e : ℕ × Forest) : Prop :=
  path[f.1]? = some e.1 ∧ ∃ ts, f.2 = .mk ts Tree.empty ∧
    let n := (ts.takeWhile fun a => match a with | .mk tip _ => tip.k == R5ZTipStruct.doubleHost).length
    ts.drop n = [] ∧ e.2 = forest (List.replicate n (bar z 2))

def Smaller (p : ℕ) (H : Forest) (e : ℕ × Forest) : Prop := e.1 = p ∧ e.2 < H

inductive Prune (p : ℕ) (H : Forest) : Column → Column → Prop where
  | stop {c : Column} : (∀ e, c.getLast? = some e → ¬ Smaller p H e) → Prune p H c c
  | pop {a b : Column} {e : ℕ × Forest} : Smaller p H e → Prune p H a b → Prune p H (a ++ [e]) b

inductive PutFees (z : ℕ) (path : List ℕ) : Column → Charges → Column → Prop where
  | nil {b : Column} : PutFees z path b [] b
  | cons {b c a : Column} {p : ℕ} {H : Forest} {f : ℕ × BPacket} {r : Charges} :
      WriteFee z path f (p,H) → Prune p H b a → PutFees z path (a ++ [(p,H)]) r c →
      PutFees z path b (f::r) c

theorem fee_back {e : ℕ × Forest} {f : ℕ × BPacket} (h : ReadFee z path e f) : WriteFee z path f e := by
  obtain ⟨m,i,t,r⟩ := h
  refine ⟨by rw [i];exact List.getElem?_idxOf m,_,r,?_⟩
  let k : BTree := .mk .dual (.mk [] Tree.empty)
  let test : BTree → Bool := fun a => match a with | .mk tip _ => tip.k == R5ZTipStruct.doubleHost
  have all : ∀ n, (List.replicate n k).takeWhile test = List.replicate n k := by
    intro n;induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.takeWhile_cons,if_pos (show test k = true by rfl),ih]
  change (List.replicate _ k).drop ((List.replicate e.2.cols.length k).takeWhile test).length = [] ∧
    e.2 = forest (List.replicate ((List.replicate e.2.cols.length k).takeWhile test).length (bar z 2))
  rw [all,List.length_replicate,List.drop_replicate,Nat.sub_self];exact ⟨rfl,t⟩

theorem fee_unique {e g : ℕ × Forest} {f : ℕ × BPacket}
    (h : WriteFee z path f e) (k : WriteFee z path f g) : e = g := by
  obtain ⟨l,ts,w,_,q⟩ := h
  obtain ⟨i,us,y,_,t⟩ := k
  cases w.symm.trans y
  exact Prod.ext (Option.some.inj (l.symm.trans i)) (q.trans t.symm)

theorem Prune.unique (h : Prune p H c a) (g : Prune p H c b) : a = b := by
  induction h generalizing b with
  | stop s =>
    cases g with
    | stop => rfl
    | pop t _ => exact (s _ List.getLast?_concat t).elim
  | @pop a v e m _ ih =>
    generalize eq : a ++ [e] = L at g
    cases g with
    | stop s => rw [← eq] at s;exact (s _ List.getLast?_concat m).elim
    | pop _ t => obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp eq;exact ih t

theorem PutFees.unique (h : PutFees z path c r a) (g : PutFees z path c r b) : a = b := by
  induction h generalizing b with
  | nil => cases g;rfl
  | cons f p _ ih =>
    cases g with
    | cons w t s =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (fee_unique f w)
      rw [← p.unique t] at s;exact ih s

theorem no_pop (ord : Noninc (tokens (priceRow z (l ++ (p,H)::Y)))) : Prune p H l l := by
  apply Prune.stop
  rintro ⟨q,V⟩ e ⟨rfl,t⟩
  have m := List.mem_of_getLast? e
  rcases before_fee ord m with h|⟨_,h⟩
  · exact lt_irrefl _ h
  exact t.not_ge h

theorem put_ordered (ord : Noninc (tokens (priceRow z (l ++ Y))))
    (pay : List.Forall₂ (ReadFee z path) Y r) : PutFees z path l r (l ++ Y) := by
  induction pay generalizing l with
  | nil => rw [List.append_nil];exact .nil
  | @cons e f Y r h _ ih =>
    obtain ⟨p,H⟩ := e
    refine .cons (fee_back h) (no_pop ord) ?_
    simpa only [List.append_assoc,List.singleton_append] using ih (l:=l ++ [(p,H)]) (by simpa using ord)

theorem Pad.put (h : Pad u c p Y) (ord : Noninc (tokens (priceRow z c)))
    (pay : List.Forall₂ (ReadFee z path) Y r) :
    PutFees z path [(u,Tree.empty),(p,Tree.empty)] r c := by
  cases h with
  | zero n =>
    cases pay with
    | cons h y =>
      have pos := Forest.empty_lt n
      refine .cons (fee_back h) (.pop (a:=[(p,Tree.empty)]) ⟨rfl,pos⟩
        (.pop (a:=[]) ⟨rfl,pos⟩ (.stop (by simp)))) ?_
      exact put_ordered ord y
  | @one p H Y n =>
    cases pay with
    | cons h y =>
      have a : Noninc (tokens (priceRow z ([(u,Tree.empty)] ++ (p,H)::Y))) := ord
      refine .cons (fee_back h) (.pop (a:=[(u,Tree.empty)]) ⟨rfl,Forest.empty_lt n⟩ (no_pop a)) ?_
      exact put_ordered ord y
  | two _ => exact put_ordered ord pay

theorem Pad.unique (h : Pad u c p Y) (g : Pad u c q U) : p = q ∧ Y = U := by
  cases h <;> cases g <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem read_fees_unique (h : List.Forall₂ (ReadFee z path) Y r)
    (g : List.Forall₂ (ReadFee z path) Y t) : r = t := by
  induction h generalizing t with
  | nil => cases g;rfl
  | cons f _ ih =>
    cases g with
    | cons y k =>
      exact congrArg₂ List.cons (Prod.ext (f.2.1.trans y.2.1.symm)
        (f.2.2.2.trans y.2.2.2.symm)) (ih k)
end R5ZStableCrownBT

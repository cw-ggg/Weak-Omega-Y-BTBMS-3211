import R5ZSelfWriteYTree
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace R5ZSelfWriteY
open R5Z R5Z.Fee R5Z.Outer R5Z.Failure R5ZStableScanY
open R5ZStableLineY (Key unit strict)
open R5ZFullWriteY
open OmegaY.Normalization.Scale Table
open R5ZFullWriteY.Reduced (D I)
open R5ZFullRealY (lo hi ext K route axisAt finishD finishI granted charges)
open R5ZFullRealY (collect group_succ no_more first_charge grouped freeI costI route_len route_end reuseI)
open R5ZFullWriteY.Reduced (principal)

/-- 最后一段没有下一实父，故整次判断与记录不受底父 u 变化影响。 -/
theorem visit_final (u v n j q : ℕ) (target : Fees) :
    visit ⟨u,n,j,q,[],target⟩ = visit ⟨v,n,j,q,[],target⟩ := by
  have pos (l : Addr) (d : ℕ) : positive ⟨u,n,j,q,[],target⟩ l d =
      positive ⟨v,n,j,q,[],target⟩ l d := by
    funext s i
    simp [positive]
  funext s r
  simp only [visit,pos,lowPay]

/-- 任意轴，任一单名次的非空段。以底父为发出点的判别在分配以后才有影响。 -/
theorem one_parent (u v j : ℕ) (p : Path) (x : Key) (xs : Fees) :
    let cs := (x::xs).map (fun a => toLex (j,a))
    allocate u p cs = allocate v p cs := by
  have c := collect j xs
  dsimp only at c ⊢
  simp only [allocate,List.map_cons,List.length_cons,group_succ,nextGroup,ofLex_toLex]
  cases h : p[j]? with
  | none => rfl
  | some val =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    erw [c.1,c.2]
    simp only [visit_final u v,no_more]

theorem paid_again {p : Path} {j : ℕ} (h : p.length = j) (u : ℕ) :
    allocate u (route j p) (charges j I) = some (granted j (finishI j)) := by
  have e := grouped h costI _ (freeI j) rfl (principal j).ne
  obtain ⟨x,xs,r,_⟩ := first_charge j I costI
  rw [R5ZFullRealY.charges,r] at e ⊢
  exact (one_parent u (j+2) j _ x xs).trans e

def delayedRow (j u : ℕ) := [entry u ground,entry (j+2) (lo j)]

theorem bill_later {j u : ℕ} (h : j+2 < u) (z : ℕ) (ts : List YTree) :
    issue z u (j+1) (granted j (finishI j)) ts =
      some ⟨(finishI j).axis,[delayedRow j u],some ⟨lo j,I⟩⟩ := by
  simp [issue,retain,granted,finishI,guard,entry,h.le,h.ne,show (lo j).q = j+2 from rfl,
    show (lo j).deg = 0 from rfl,costI.ne.symm,h,delayedRow]
  rfl

theorem bill_first (j : ℕ) : issue (j+3) (j+2) (j+1) (granted j (finishI j)) [] =
    some ⟨(finishI j).axis,[own j],none⟩ := by
  have e : retain (j+2) (granted j (finishI j)) = some (granted j (finishI j)) := by
    simp [retain,granted,finishI,guard,entry]
  have k : (granted j (finishI j)).axis.rows.getLast? = some (lo j,[I]) := by simp [granted,finishI]
  simp only [issue,e,Option.bind_eq_bind,Option.bind_some,k,show (lo j).q = j+2 from rfl,
    ne_eq,not_true_eq_false,false_and,if_false,R5ZFullRealY.emitI]
  rfl

def ticket (j : ℕ) := List.replicate j (j,up (1,0)) ++ [(j,up (0,1))]
def lower (j : ℕ) (ts : List YTree) : YTree := .mk (.odd j (ticket j) ts) empty
def joined (j : ℕ) (ts : List YTree) : YTree :=
  .mk (.odd j (ticket j) []) (.mk [lower j ts] [])

theorem ticket_cost (j : ℕ) : (ticket j).mapM readCost = some (charges j I) :=
  R5ZFullRealY.read_fees j j (show value (up (0,1)) = some I from rfl)

theorem strict_later (j u : ℕ) : strict (delayedRow j u) = delayedRow j u := by
  have l : ground < lo j := first_lt.trans (principal j)
  simp [delayedRow,strict,R5ZStableLineY.keep,entry,l]

theorem joined_step {p : Path} {j : ℕ} (h : p.length = j) (k : ℕ) (ts : List YTree) :
    run (k+2) (j+3) (j+2) (route j p) [joined j ts] = (do
      let rs ← run k (j+5) (j+4) (route j p ++ [(j+4,(finishI j).axis)]) ts
      let tail ← settle (j+5) ⟨lo j,I⟩ rs
      return own j :: delayedRow j (j+3) :: tail) := by
  have t : (route j p).take (j+1) = route j p := List.take_of_length_le (route_len h).le
  have b : reuse (j+3) j (route j p) (charges j I) = none := by
    simp [reuse,route_end,guard]
  have e := bill_later (show j+2 < j+3 by omega) (j+4) ts
  rw [run_succ,step,joined,node]
  simp only [route_len h,Nat.lt_succ_self,List.isEmpty_nil,true_or,and_self,guard,if_true,
    Option.pure_def,Option.bind_eq_bind,Option.bind_some,t,ticket_cost,reuseI,Option.isNone_none,
    paid_again h,show (granted j (finishI j)).bridge = none from rfl,bill_first,run_empty]
  change ((run (k+1) (j+4) (j+3) (route j p) [lower j ts]).bind fun a => some (own j :: a)) = _
  rw [run_succ,step,lower,empty,node]
  simp only [route_len h,Nat.lt_succ_self,List.isEmpty_nil,or_true,and_self,guard,if_true,
    Option.pure_def,Option.bind_eq_bind,Option.bind_some,t,ticket_cost,b,Option.isNone_none,
    paid_again h,show (granted j (finishI j)).bridge = none from rfl,e,run_empty,
    List.append_nil,List.map_singleton,strict_later]
  change (((run k (j+5) (j+4) (route j p ++ [(j+4,(finishI j).axis)]) ts).bind fun rs =>
    (settle (j+5) ⟨lo j,I⟩ rs).bind fun tail => some (delayedRow j (j+3) :: tail)).bind
    fun a => some (own j :: a)) = _
  simp only [Option.bind_assoc,Option.bind_some]

/-- 任意深度的同名低接。首子实际记录落在更晚父时，两点以后不插入副列。 -/
theorem joined_later {p : Path} {j k v : ℕ} (h : p.length = j) (ts : List YTree)
    {a : Addr} {rs : Symbol} {tail : List Symbol} (l : j+2 < v)
    (r : run k (j+5) (j+4) (route j p ++ [(j+4,(finishI j).axis)]) ts = some ((entry v a :: rs)::tail)) :
    run (k+2) (j+3) (j+2) (route j p) [joined j ts] =
      some (own j :: delayedRow j (j+3) :: (entry v a :: rs) :: tail) := by
  rw [joined_step h,r,Option.bind_eq_bind,Option.bind_some,settle_later _ _ l];rfl

/-- 若没有接续，则在末尾补回同父同组的第一次，不凭空抹掉末价。 -/
theorem joined_exit {p : Path} {j : ℕ} (h : p.length = j) (k : ℕ) :
    run (k+2) (j+3) (j+2) (route j p) [joined j []] =
      some [own j,delayedRow j (j+3),own j] := by
  rw [joined_step h,run_empty,Option.bind_eq_bind,Option.bind_some,settle]
  rfl
end R5ZSelfWriteY

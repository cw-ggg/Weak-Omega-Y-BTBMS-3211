import R5HighReadbackTest
import R5HighReadbackPay
import R5HighReadbackRead
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 10000
namespace R5HighReadback
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches
open R5WFreeze hiding Child Step push_load zero_load inherit_slots
open R5WCrossStep (Below Valid)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
noncomputable section
variable {U K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} [LinearOrder K]
  {x y r t f : Old V} {z w i j : Num V} {a b : O H}
  {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V} {A₀ : Raw (Tests V)}
  (M : R5HighRoot.Request R H A d A₀) (keys : Keys V (WithBot K))


variable {q : Old V} (posA : zero H < a)
  (moms : ∀ x, Mother H q x → (M.slice keys).selected x ∧ (M.slice keys).short a x)
  (issue : Issued H a q) (domG : Graph.OnDomain (part V) q (NatPlus.wObj H))
variable {I J : Type} [LinearOrder I] [LinearOrder J] {T : R5KProgram.BitTest (good k)}
  {ord : R5WKeys.TextOrder R H I} {parts : R5WKeys.Parts H I J}
  (full : R5WKeys.Complete R ord parts) (read : R5WKeys.Reads R parts keys)
  (scale : R5WRender.Scale R ord K) (value : ∀ x i, keys.value x i = ↑(scale.value (x,.cut i)))
  {Q : R5WHistory.Extra k} {c : Num V → Num V}
  (cert : Certified A T) (book : R5WHistory.Book R H A (R5WJoin.checks A (R5WCrossJoin.query A Q)) d c)

include posA moms issue domG full read value cert book
open R5WTerminal (equal_key array)

/-- 母域固定为签发原图的值域，末切仅使用读到实长时的键。 -/
theorem make (last : Fibre H (WithBot K) (O H))
    (done : ∀ x, Mother H q x → last.key x = keys.value x (R5WKeys.lengthAt R H x))
    (selected : let S := M.slice keys; let F := M.raw keys; let P := M.inputs
      letI := numOrder H; letI := numBot (H := H) P.h
      ∀ t, S.selected t → F.selected P.D t) :
    let Z := R5WBlocks.pool R d H M.key M.r
    let F := M.raw keys
    let P := M.inputs
    letI := numOrder H
    letI := numBot (H := H) P.h
    Nonempty (R5WRead.Body P.D F last Z P.slots a (Mother H q)) := by
  have actual := fun {x} (h : Mother H q x) => moms x h
  have load (r) (h : Mother H q r) := (liveStock M keys).loaded (present (actual h).1)
  have unique (r) (h : Mother H q r) (j) (l : j < lenAt R H r) : ∃! x, Output R H a r j x := by
    obtain ⟨_,_,v⟩ := load r h
    unfold lenAt at l;rw [address_eq R v] at l
    exact (classify M keys a (actual h).1 v l).1
  obtain ⟨rows⟩ := array R M.names load unique
  obtain ⟨test⟩ := equal_rule M keys A (R5WKeys.localKey M.names read) (cut_local M)
  have real := fun x (h : Mother H q x) => retained M keys moms h
  have paid' := fun x (h : Mother H q x) j (l : j < lenAt R H x) =>
    paid M keys posA moms full read scale value cert book h l
  obtain ⟨_,film,_⟩ := R5WTapes.checked M.names book M.old M.fall M.src.marked
  obtain ⟨_,law,dec,colors,_⟩ := R5WRebase.checked R M.names (R5WTapes.terminal book) M.old M.fall M.src.marked
  have app := R5WRebase.append_of R M.names cert M.src M.old M.fall
  have child := fromScripts M keys posA moms full read colors (scripts M keys posA moms issue domG film)
  have sight := fun x (h : Mother H q x) i (v : i < lenAt R H x) => point M keys a
    (moms x h) posA v
  have closed (x) (h : Mother H q x) (j) (l : j < lenAt R H x) (eq : (M.raw keys).name (kid R H a x j) = ⊥) :
      kid R H a x j = numeral H (R5WBranches.index R (address R H x) j) ∧
        InPool R d (R5WBranches.index R (address R H x) j) := by
    rcases paid' x h j l with ⟨_,k,t,_⟩|⟨_,_,_,_,s,_⟩|⟨s,_⟩
    · exact ⟨k,t⟩
    · exact (WithBot.bot_ne_coe (eq.symm.trans s)).elim
    exact (WithBot.bot_ne_coe (eq.symm.trans s)).elim
  have isClosed (x) (h : Mother H q x) (j) (l : j < lenAt R H x) (eq : (M.raw keys).name (kid R H a x j) = ⊥) :
      ∃ z, kid R H a x j = numeral H z ∧ InPool R d z := ⟨_,closed _ h _ l eq⟩
  have read' : R5WRebase.Reads R A (address R H) (Mother H q)
      (fun r j => R5WRead.letter (M.raw keys) (R5WBlocks.pool R d H M.key M.r) (M.raw keys).name
        (markHigh R H) (kid R H a r j)) last.key := by
    refine actual_reads M keys posA moms full read app colors last done M.cmp
      ?_ ?_ child.self child.pair dec
    · intro x h i v;unfold R5WRebase.scope;rw [← (sight x h i v).2.1];exact (sight x h i v).1
    intro x h i v eq
    exact ⟨_,(sight x h i v).2.1,closed _ h _ v eq⟩
  have ord (i j : Num V) : (letI := numOrder H;i < j) ↔ i < j :=
    (num_lt M.names i j).symm.trans (Iff.of_eq (congrFun (congrFun R.less i) j))
  intro Z F P
  let lens := lenAt R H
  let children := kid R H a
  let flags := markHigh R H
  let direct := Fresh R H a
  have comp := fun {x y} => equal_key (p := M.r) (x := x) (y := y) M.cmp (M.raw keys)
  have weak := fun r (hr : Mother H q r) i j (l : i ≤ j) (h : j < lens r) => read'.weak R law real hr l h
  have diff := fun r s (hr : Mother H q r) (hs : Mother H q s) l => read'.firstDiff R law real hr hs l
  have en (q) (v : Issued H a q) (h : Graph.OnDomain (part V) q (NatPlus.wObj H)) (i r) (p : At H q i r) (x) (l : direct r x) : (M.raw keys).member x ∧ (M.raw keys).name x = ↑a := by
    obtain ⟨_,_,_,b,w,rfl⟩ := l
    exact M.enroll keys posA v h p ⟨_,_,w,.inr ⟨posA,_,b,rfl⟩⟩
  have members := fun r j (t : InPool R d (R5WBranches.index R (R5WFreeze.address R H r) j)) => (inPool_iff H R d _).mp t
  have cell := rows.cell
  have dom := rows.dom
  let row := rows.row
  let testRow := rows.test
  let testRule := rows.form
  have lookup := rows.read
  have leOrd (i j : Num V) : (letI := numOrder H;i ≤ j) → i ≤ j := fun le => le_of_not_gt fun l => @not_lt_of_ge _ (numOrder H).toPreorder _ _ le ((ord _ _).mpr l)
  have low := name_low (data M keys) ()
  have best := M.closed
  have sizeFirst := M.r.sizeFirst
  let u := M.u
  letI := numOrder H
  letI := numBot (H := H) P.h
  refine ⟨⟨row,lens,children,F.name,flags,direct,
    low,dom,fun r hr j hj => cell r hr j ((ord _ _).mp hj),
    testRow,testRule,lookup,_,test,?_,?_,?_,?_,?_⟩⟩
  · intro r s hr hs j h k
    exact comp (isClosed r hr j ((ord _ _).mp h)) (isClosed s hs j ((ord _ _).mp k))
  · intro r hr i j le hj
    exact weak r hr i j (leOrd _ _ le) ((ord _ _).mp hj)
  · intro r s hr hs l
    obtain ⟨i,t,u,b⟩ := diff r s hr hs l
    refine ⟨i,(ord _ _).mpr t,fun j h => ?_,fun h => b ((ord _ _).mp h)⟩
    obtain ⟨a,b,c⟩ := u j ((ord _ _).mp h)
    exact ⟨(ord _ _).mpr a,(ord _ _).mpr b,c⟩
  · intro r hr j hj
    rcases paid' r hr j ((ord _ _).mp hj) with ⟨tag,k,t,i,lt,sm⟩|reuse|fresh
    · exact .inl ⟨tag,by unfold children;rw [k]; exact members _ _ t,u i,best.selected sizeFirst i,lt,sm⟩
    · obtain ⟨i,b,t,slot,name,live,chosen,tag,lt,sm⟩ := reuse
      refine .inr (.inl ⟨i,b,t,?_,name,live,name,selected t chosen,tag,lt,sm⟩)
      exact slot
    exact .inr (.inr fresh)
  exact fun q v h i r p _ x l => en q v h i r p x l

end
end R5HighReadback

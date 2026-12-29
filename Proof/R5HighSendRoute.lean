import R5WReselectSend
import R5HighPayChoose

/-! 只在当切的实际选集上找回复。数字零表示没有出口，序数零是初始记录名。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5HighSend
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open OneY.PairPTO.ACA Second Function R5WDescent R5WChoose R5HighCuts
open R5WChanges R5WHistory R5WInternal
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {T : E → Fibre H K S}
  {P : Inputs H} {β : E → Label H} {F : O H → E → Prop} {e : E} {a : O H} {x : Old V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}

omit [LinearOrder (Num V)] [Zero (Num V)] in
lemma enroll (kept : (P.event T β F e).kept a) (t : Ticket H a x) :
    (P.event T β F e).selected x := by
  obtain ⟨y,q,j,h⟩ := t
  obtain ⟨_,_,_,r,_,s⟩ := ((P.event T β F e).solved _).mp kept
  obtain rfl := issued_unique q r
  exact (s j x h).1

omit [LinearOrder (Num V)] [Zero (Num V)] in
lemma higher (p : (P.event T β F e).selected x) (l : β e < (T e).name x) :
    ∃ a : O H, (T e).name x = ↑a ∧ (P.event T β F e).kept a := by
  rcases p with h|⟨a,k,h⟩
  · exact (l.ne (P.name h).symm).elim
  exact ⟨_,P.name h,k⟩

/-- 以最小实位取代外部有限归纳。`start` 和 `follow` 都包含无出口情形。 -/
theorem find (names : BareRun.Named H) (rd : Slice.Readable {C.code} (P.event T β F))
    (keep : (P.event T β F e).kept a) (le : β e ≤ (T e).name x) (drop : (T e).name x < ↑a)
    {s t k m y : Num V} (row : CheckRow R s t (get R s t))
    (ok : Correct R (query R s t k) t) (prior : Parent R (get R s t) k m)
    (current : Answer R (get R s t) (R.S k) y) (book : Ledger R H)
    (source : R.S m ∈ book.used) (target : y ∈ book.used)
    (former : book.name (R.S m) = ↑a) (now : book.name y = (T e).name x)
    (align : ∀ i z, i < t → book.rel i z → (P.event T β F e).selected z →
      let p := reply R (query R s t k) i
      p ∈ book.used ∧ book.name p = (T e).name z ∧ ∀ j, p = R.S j → j < i) :
    ∃ i z, Reaches R (query R s t k) m i ∧ book.rel i z ∧ (P.event T β F e).selected z ∧
      reply R (query R s t k) i = y ∧ (T e).name z = (T e).name x := by
  let A := P.event T β F e
  let q := query R s t k
  have init := R5WChanges.start ok row prior current (fun h =>
    drop.ne (now.symm.trans ((congrArg book.name h).trans former)))
  obtain ⟨r,atM,ticket⟩ := book.ticket _ _ ((A.solved _).mp keep).1 source former
  have pick : Def V (up {nat} old) (fun z : Num V × Old V => A.selected z.2) := by
    refine rd.selected_def (π := fun _ => e) ?_ Prod.snd (Term.snd _ _)
    rintro _ rfl
    exact Term.const _
  obtain ⟨i,⟨w,z,h,p⟩,minimal⟩ := leastNum H
    ((route_def R names q t m y).and ((book.read.and pick).ex (olds H)))
    ⟨m,init,r,atM,enroll keep ticket⟩
  obtain ⟨u,eq,smaller⟩ := align i z w.1 h p
  by_cases hit : reply R q i = y
  · exact ⟨i,z,w.2.1,h,p,hit,eq.symm.trans ((congrArg book.name hit).trans now)⟩
  obtain ⟨j,l,step,next⟩ := follow ok init.1 w smaller hit
  have lt : y < R.S j := by
    rcases R.cases_num y with zero|⟨b,f⟩
    · rw [zero,R.z,R.s,R.M.lt_next_iff]; exact R.M.zero _
    rw [f,R.s,R.M.lt_next_iff,R.M.next]
    exact (next.2.2 b f).1
  have useJ : R.S j ∈ book.used := step ▸ u
  have high : β e < (T e).name z := le.trans_lt (now ▸
    (book.strict target u (lt.trans_eq step.symm)).trans_eq eq)
  obtain ⟨b,name,kept⟩ := higher p high
  obtain ⟨v,along,tk⟩ := book.ticket j b ((A.solved _).mp kept).1 useJ
    ((congrArg book.name step.symm).trans (eq.trans name))
  exact (minimal j ((R5WKeys.num_order names _ _ R.less).mpr l)
    ⟨next,v,along,enroll kept tk⟩).elim

#print axioms find
end R5HighSend

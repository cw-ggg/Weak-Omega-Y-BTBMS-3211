import R5ZHZYRouteChain
/-! 直接孩子的三种来源及输出唯一性。 -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WFreeze R5WBranches R5ZHZYCover R5ZHZYScan.Times
noncomputable section
variable {U I : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m b : ℕ} {d : Num V → Num V} {u : Num V → Old V}
  [LinearOrder I] {key : Old V → I} {r : Ranking H}
namespace Input
open R5WHistory (Answer Parent Listed reply Attached Reaches)
open R5WChanges (Copy used query OnRoute)
open R5WCrossStep (Below depth)
open R5WReselectSend (Record Bill)
open R5WRender (entire originAt)
variable (X : Input H R d u m b) {W : X.E → Row H} (run : X.Done W)
  {x y f h : Old V} {z w s t v i j k r₀ : Num V}
open R5WCrossStep (Child Step Valid below_pr zero_load push_load inherit_slots)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
variable {a a₀ : O H} {q t₀ : Old V}
open R5WHistory (FirstEdge old_iff)
include run
theorem physicalAt (pick : (W X.startCut).take x) (l : Load R H x z f) :
    R5WInternal.Physical R 1 (R.left z) := by
  obtain ⟨i,e,_⟩ := X.sourceAt run pick l
  rw [e];exact (X.src.marked i).2.1

theorem layerBound (pick : (W X.startCut).take x) (l : Load R H x z f) :
    word R z ≤ R.left z := by
  obtain ⟨v,_⟩ := X.layer_of run pick l
  obtain ⟨_,w,_,eq,_⟩ := R5WCrossStep.Valid.walk R v
  rw [eq];exact R5WBlocks.walk_physical R (X.physicalAt run pick l) w _ le_rfl

theorem move (pick : (W X.startCut).take x) (l : Load R H x z f) (dj : Direct R z j) :
    Below R z (replace R z j) ∧ loc R (replace R z j) = site R (word R z) (R5WBranches.base R z) j := by
  obtain ⟨v,i,s,_,ls,atZ,_⟩ := X.layer_of run pick l
  obtain ⟨val,eq,fl,c⟩ := R5WCrossStep.Valid.move R v dj.2.1
  have sp := R5WTerminal.span R ⟨s,ls,atZ⟩ (X.src.inspect i) (X.src.simple i) dj.1 dj.2.1 dj.2.2
  refine ⟨⟨v,val,eq,.inl ⟨fl,by rw [c];exact dj.1,by rw [c];exact sp⟩⟩,?_⟩
  rw [fl.2.2.1,fl.2.2.2]
  conv_rhs => arg 4; rw [← c]
  unfold word R5WBranches.base col layer R5WPool.bottom site;rw [R.pair_unpair,R.pair_unpair]

theorem outcomes (pick : (W X.startCut).take x) (l : Load R H x z f) (dj : Direct R z j) :
    (R5WBlocks.Closed R (word R z) j ∧ ∀ q, ¬Reply R (get R (word R z) j) q) ∨
    (¬R5WBlocks.Closed R (word R z) j ∧ ∃ i, Reply R (get R (word R z) j) i ∧
      (i = phys R z ∨ Has R H x i)) := by
  have live := Plan.present run.run pick
  obtain ⟨_,n,s,eq,ls,att,lines⟩ := X.layer_of run pick l
  have bound := (layerBound X run pick l).trans_eq eq
  have arr := (X.src.marked n).2.1.1
  by_cases c : R5WBlocks.Closed R (word R z) j
  · exact .inl ⟨c,none_of_closed R arr bound c⟩
  right;refine ⟨c,?_⟩
  by_cases bare' : R.right (get R (get R (word R z) j) R.zero) = R.zero
  case neg => exact ⟨_,.inr ⟨bare',dj.2.2⟩,.inl rfl⟩
  have pos : R.zero < R.one := (R5WBlocks.lt_next R).mpr le_rfl
  have next : R.one < len R (get R (word R z) j) := by
    refine ((R5WBlocks.next R).mpr dj.2.2.1).lt_of_ne ?_
    intro e; exact c ⟨dj.2.1,.inr ⟨e.symm,(bare R arr bound dj.2.1 dj.2.2.1).mpr bare'⟩⟩
  obtain ⟨len',_,line⟩ := att
  let T := add R (R5WBranches.base R z) j
  have lt : T < len R s := by rw [len']; exact R5WBlocks.shift_strict R _ dj.2.1
  have atT : get R s T = get R (word R z) j := line _ dj.2.1
  have tm : phys R z < T := R5WBlocks.shift_strict R _ dj.1
  have edge : FirstEdge R s T (phys R z) := by rw [FirstEdge,atT];exact dj.2.2
  obtain ⟨p,w⟩ := (X.src.inspect n).laws (X.src.simple n) ls lt (base_le R _ _) (k := R.one) (by rw [atT];exact next)
  have pm : p ≤ phys R z := by
    obtain ⟨q,_,path,e|⟨i,_,idx,h⟩⟩ := w.cut
    · exact (pos.ne' e.1).elim
    obtain rfl : R.zero = i := R.succ_injective idx
    exact (via_le R path).trans_eq (first_eq R h edge)
  refine ⟨p,.inl ⟨bare',by rw [← atT];exact w.parent⟩,?_⟩
  rcases pm.eq_or_lt with h|h
  · exact .inl h
  have old := w.support _ tm ⟨_,tm,edge,fun _ _ b _ => b⟩ h
  have simple := (X.src.simple n).simple ls lt
  have row := (((X.src.inspect n).layer ls).2 _ lt (base_le R _ _)).1
  exact .inr (X.earlierSlot run live l lines simple row.2.1 w.lower tm.le
    ((old_iff simple row tm.le w.lower).mpr old))

omit run in
def Reused (W : X.E → Row H) (x y : Old V) (z w : Num V) :=
  ∃ b t q h p, Chain H x t ∧ (W X.startCut).take t ∧ Load R H t q h ∧ Load R H y w h ∧
    Below R q w ∧ Slot R H x p b ∧ (Reply R (head R w) p ∧ Reply R (head R q) p) ∧ p < phys R z ∧
    (X.T W X.startCut).name t = ↑b ∧ (X.T W X.startCut).member y ∧ (X.T W X.startCut).name y = ↑b

/-- 直接孩子沿实际地址右移。旧回复额外保存同一日志的两次读取与两个回复。 -/
theorem classify (a : O H) (pick : (W X.startCut).take x) (l : Load R H x z f)
    (valid : j < count R z) :
    let i := pos R z j
    let y := kid R H a x j
    let w := R5WBranches.index R z j
    (∃! v, Output R H a x j v) ∧
    ((R5WBlocks.Closed R (word R z) i ∧ y = numeral H w ∧ ∀ p, ¬Reply R (head R w) p) ∨
      (¬R5WBlocks.Closed R (word R z) i ∧ ((R5WCrossStep.Step R z w ∧ y = pack H a x w (put H f (phys R z) a)) ∨
       (R.right (get R (head R w) R.zero) = R.zero ∧ X.Reused W x y z w)))) := by
  intro i y w
  have dj := direct R valid
  obtain ⟨sub,eq⟩ := move X run pick l dj
  have headEq : head R w = get R (word R z) i := by
    simp only [w,i,R5WBranches.index,head,word,col,eq,site,layer,R.left_pair,R.right_pair]
  have one (v) (e : ∀ t, R5WTerminal.Make R H a x (numeral H z) (numeral H w) t ↔ t = v) :
      (∃! t, Output R H a x j t) ∧ y = v := by
    refine ⟨?_,R5WTerminal.chosen R l e⟩
    simp only [R5WTerminal.Output,address_eq R l]
    exact ⟨v,(e _).mpr rfl,fun t => (e _).mp⟩
  rcases outcomes X run pick l dj with ⟨c,no⟩|⟨c,k,rep,t⟩
  · have h : ∀ p, ¬Reply R (head R w) p := by rw [headEq];exact no
    have q := one _ (fun _ => R5WTerminal.make_none R a h)
    exact ⟨q.1,.inl ⟨c,q.2,h⟩⟩
  have rep' : Reply R (head R w) k := by rw [headEq];exact rep
  rcases t with rfl|old
  · have q := one (pack H a x w (put H f (phys R z) a)) (by
      intro t;rw [R5WTerminal.make_reply R a l rep'];simp)
    refine ⟨q.1,.inr ⟨c,.inl ⟨?_,q.2⟩⟩⟩
    exact ⟨sub,rep'⟩
  obtain ⟨b,v⟩ := old
  have ne := (l.1 _ _ ((Load.slot R l).mp v)).1.ne'
  obtain ⟨t,inh,u⟩ := (X.exactSlot run k w pick).2 ⟨b,v⟩
  have q := one t (by
    intro v;rw [R5WTerminal.make_reply R a l rep'];simp only [ne,false_and,false_or,ne_eq,not_false_eq_true,true_and]
    exact ⟨u v,by rintro rfl;exact inh⟩)
  have bare : R.right (get R (head R w) R.zero) = R.zero := by
    rw [headEq];exact (rep.resolve_right fun v => ne (first_eq R dj.2.2 v.2)).1
  obtain ⟨live,b',t',_,_,r,h,slot,path,sel,_,eqP,send,_,down,_,_,ld,ly,_,tag,name⟩ :=
    X.open_source run pick l sub rep' inh
  refine ⟨q.1,.inr ⟨c,.inr ⟨bare,?_⟩⟩⟩
  rw [q.2];exact ⟨b',t',r,h,k,path,sel,ld,ly,down,slot,⟨rep',eqP ▸ send.2⟩,(l.1 _ _ ((Load.slot R l).mp v)).1,tag,live,name⟩
end Input
end
end R5ZHZYScan

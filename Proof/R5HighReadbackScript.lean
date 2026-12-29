import R5HighReadbackRow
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
  (M : R5HighRoot.Request R H A d A₀) (keys : Keys V K)


open R5WTerminal (Scale OriginSlot Tapes Script Cited Supported Transfer)
open R5WHistory (Parent)
open R5WRebase (limit)
open Classical
variable {h : Old V}
theorem zero_slot (pick : (M.slice keys).selected x) : ∃ i, Slot R H x i (zero H) := by
  have low : Def V {old} (fun x => ∃ i, Slot R H x i (zero H)) := by
    refine exN H ?_
    intro Y Δ π n i p
    exact slot_def R M.names (x := π) (i := i) (a := fun _ => zero H) (n.term (.inl rfl)) p (Term.const _)
  refine (stock M keys).ascend low ?_ ?_ pick
  · intro p q st _ _;exact ⟨_,(Load.slot R (R5WCrossStep.zero_load R st)).mpr (one_entry.mpr ⟨rfl,rfl⟩)⟩
  rintro b s p q h _ _ l st _ ⟨i,t⟩
  exact ⟨i,(R5WCrossStep.inherit_slots R l st).mpr (.inl t)⟩

theorem under (pick : (M.slice keys).selected x) : ∃ a, R5WTerminal.Under R H x a := by
  obtain ⟨b,r,_,_,v,w,step,t⟩ := (present pick)
  refine ⟨HeadClock.next H b,?_⟩
  intro i a h
  apply (HeadClock.lt_next_iff H _ _).mpr
  rcases t with ⟨rfl,_,rfl⟩|⟨_,_,l,rfl⟩
  · exact (one_entry.mp ((Load.slot R (R5WCrossStep.zero_load R step)).mp h)).2.le
  rcases (R5WCrossStep.inherit_slots R l step).mp h with e|e
  · have high := (R5WCrossStep.inherit_slots R (a := b) l step).mpr (.inr ⟨rfl,rfl⟩)
    exact ((stock M keys).slot_lt pick (l.1 _ _ ((Load.slot R l).mp e)).1 h high).le
  exact e.2.le

/-- 将发送者日志读入覆盖孩子的恒等表。保序性只在真实槽上使用。 -/
theorem scale (pick : (M.slice keys).selected x) (hx : R5WTerminal.Under R H x a)
    (le : limit R H x ≤ w) (table : ∀ j ≤ w, get R i j = j) :
    ∃ r, Scale R H x a i w r := by
  have less (k b j c) (v : OriginSlot R H x a k b) (w : OriginSlot R H x a j c) (lt : k < j) : b < c := by
    rcases v with v|⟨rfl,rfl⟩ <;> rcases w with w|⟨rfl,rfl⟩
    · exact (stock M keys).slot_lt pick lt v w
    · exact hx k b v
    · exact (lt.asymm (R5WTerminal.slot_lt w)).elim
    exact lt.false.elim
  have unique (k b c) (v : OriginSlot R H x a k b) (w : OriginSlot R H x a k c) : b = c := by
    rcases v with v|⟨rfl,rfl⟩ <;> rcases w with w|⟨eq,rfl⟩
    · exact R5WFreeze.single R v w
    · exact ((R5WTerminal.slot_lt v).ne eq).elim
    · exact (R5WTerminal.slot_lt w).false.elim
    rfl
  let r := fun b => if h : ∃ k, OriginSlot R H x a k b then h.choose else R.S (limit R H x)
  have eq (k b) (v : OriginSlot R H x a k b) : r b = k := by
    have h : ∃ j, OriginSlot R H x a j b := ⟨k,v⟩
    rw [show r b = _ from dif_pos h]
    exact le_antisymm (le_of_not_gt fun t => (less _ _ _ _ v h.choose_spec t).false)
      (le_of_not_gt fun t => (less _ _ _ _ h.choose_spec v t).false)
  have bound (k b) (v : OriginSlot R H x a k b) : k ≤ limit R H x := v.elim (fun q => (R5WTerminal.slot_lt q).le) (fun q => q.1.le)
  refine ⟨r,fun k b v => by rw [eq _ _ v];exact ⟨table k ((bound _ _ v).trans le),(bound _ _ v).trans le⟩,?_⟩
  intro k b v c t
  rw [eq _ _ v]; unfold r;split
  · rename_i h
    exact lt_of_not_ge fun w => w.eq_or_lt.elim
      (fun e => t.ne (unique k _ _ v (e ▸ h.choose_spec))) (fun u => t.asymm (less _ _ _ _ h.choose_spec v u))
  exact (R5WBlocks.lt_next R).mpr (bound _ _ v)
theorem issued (live : Live M keys y) (l : Load R H y w h) :
    ∃ p a, Reply R (head R w) p ∧ Entry H h p a := by
  obtain ⟨_,_,_,_,c⟩ := live
  obtain ⟨_,_,_,st,ld,slot,_⟩ := R5WCrossStep.Child.read R c
  obtain ⟨rfl,rfl⟩ := Load.unique R ld l
  exact ⟨_,_,st.2,slot⟩

theorem script (film : Tapes R d) (live : Live M keys x) (l : Load R H x w f)
    (val : R5WCrossStep.Valid R w) {t : Num V} (e : R.left w = d t) (i cap : Num V) :
    Script R H x (M.cut x) i (R.S cap) := by
  obtain ⟨j,_,reply,_⟩ := issued M keys live l
  have cut := show M.cut x = R5WFreeze.start R w from init R M.names l reply
  have bound := val.2.1
  obtain ⟨s,listed,atW,atRow⟩ := R5WCrossStep.visible R (e.symm ▸ M.src.inspect t) val
  rw [e] at listed
  have tape := film t s w listed atW bound j reply i cap
  have high : phys R w < len R s := by rw [atW.1];exact R5WBlocks.shift_strict R _ bound
  have simple := (M.src.simple t).simple listed high
  have row := (((M.src.inspect t).layer listed).2 _ high (base_le R _ _)).1
  have line : get R s (phys R w) = head R w := atW.2.2 _ bound
  have support (v) (c : Cited R s w v) : Supported R H x v := by
    intro k h r j e lt
    unfold R5WRebase.limit at lt;rw [address_eq R l] at lt
    exact (liveStock M keys).prior M.src M.mem live l atRow simple row.2.1 lt le_rfl (c k h r j e lt)
  rw [cut]
  constructor
  · unfold R5WRebase.rootCode R5WKeys.lengthAt;rw [address_eq R l];exact tape.size
  · intro k h
    unfold R5WRebase.rootCode at h ⊢
    rw [address_eq R l] at h ⊢
    obtain ⟨⟨j,par,code⟩,paint,ok⟩ := tape.entry _ h
    refine ⟨⟨j,par,?_,code⟩,by unfold R5WRebase.limit;rw [address_eq R l];exact paint,support _ ok⟩
    let a := add R (start R w) k
    obtain ⟨v,law⟩ := (M.src.inspect t).laws (M.src.simple t) listed high (base_le R _ _) (k := a) (by rw [line];exact par.1)
    obtain rfl : v = j := first_eq R law.parent (line.symm ▸ par : Parent R (get R s (phys R w)) a j)
    have keep : R.zero < a ∨ R.right (get R (get R s (phys R w)) R.zero) ≠ R.zero := by
      rw [line];by_cases e : R.right (get R (head R w) R.zero) = R.zero
      · left;apply lt_of_lt_of_le _ (base_le R _ _)
        rw [R5WFreeze.start,if_pos e];exact (R5WBlocks.lt_next R).mpr le_rfl
      exact .inr e
    exact (liveStock M keys).prior M.src M.mem live l atRow simple row.2.1 law.lower le_rfl
      ((R5WHistory.old_iff simple row le_rfl law.lower).mpr (law.root keep))
  intro k h
  unfold R5WRebase.paintAt R5WRebase.limit
  rw [address_eq R l] at h ⊢
  exact ⟨(tape.body k h).1,support _ (tape.body k h).2⟩

end
end R5HighReadback

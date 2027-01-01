import R5ZHZYFrontOpenScale
/-! 从 R5WCrossOpenScript 移至单点初切。 -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace R5ZHZYFront.Start
open R5WCrossOpen R5WCrossStep
open OneY.PairPTO.ACA R5WInternal R5WBlocks R5WPool R5WBranches R5WFreeze R5WCrossStep
open R5WHistory (Attached Listed Reaches Correct once Simple Parent)
noncomputable section
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WTerminal (Chain)
variable {U X K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K]
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {x y r t f h : Old V} {z w i j s q : Num V} {a b : O H}
variable (F : Start R names ad keys)
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
open R5WTerminal (Tapes Script Cited Supported Transfer)
open R5WChanges (Live present)
open R5WRebase (limit)

theorem issued (live : F.live y) (l : Load R H y w h) :
    ∃ p a, Reply R (head R w) p ∧ Entry H h p a := by
  obtain ⟨_,_,_,c⟩ := F.readLive live
  obtain ⟨_,_,_,st,ld,slot,_⟩ := R5WCrossStep.Child.read R c
  obtain ⟨rfl,rfl⟩ := Load.unique R ld l
  exact ⟨_,_,st.2,slot⟩

include src pool in
theorem script (film : Tapes R d) (live : F.live x) (l : Load R H x w f)
    (val : R5WCrossStep.Valid R w) {t : Num V} (e : R.left w = d t) (i cap : Num V) :
    Script R H x (cursor R names x) i (R.S cap) := by
  obtain ⟨j,_,reply,_⟩ := F.issued live l
  have cut := R5WFreeze.init R names l reply
  have bound := val.2.1
  obtain ⟨s,listed,atW,atRow⟩ := R5WCrossStep.visible R (e.symm ▸ src.inspect t) val
  rw [e] at listed
  have tape := film t s w listed atW bound j reply i cap
  have high : phys R w < len R s := by rw [atW.1];exact R5WBlocks.shift_strict R _ bound
  have simple := (src.simple t).simple listed high
  have row := (((src.inspect t).layer listed).2 _ high (base_le R _ _)).1
  have line : get R s (phys R w) = head R w := atW.2.2 _ bound
  have support (v) (c : Cited R s w v) : Supported R H x v := by
    intro k h r j e lt
    unfold R5WRebase.limit at lt;rw [address_eq R l] at lt
    exact F.prior src pool live l atRow simple row.2.1 lt le_rfl (c k h r j e lt)
  rw [cursor,cut]
  constructor
  · unfold R5WRebase.rootCode R5WKeys.lengthAt;rw [address_eq R l];exact tape.size
  · intro k h
    unfold R5WRebase.rootCode at h ⊢
    rw [address_eq R l] at h ⊢
    obtain ⟨⟨j,par,code⟩,paint,ok⟩ := tape.entry _ h
    refine ⟨⟨j,par,?_,code⟩,by unfold R5WRebase.limit;rw [address_eq R l];exact paint,support _ ok⟩
    let a := add R (start R w) k
    obtain ⟨v,law⟩ := (src.inspect t).laws (src.simple t) listed high (base_le R _ _) (k := a) (by rw [line];exact par.1)
    obtain rfl : v = j := first_eq R law.parent (line.symm ▸ par : Parent R (get R s (phys R w)) a j)
    have keep : R.zero < a ∨ R.right (get R (get R s (phys R w)) R.zero) ≠ R.zero := by
      rw [line];by_cases e : R.right (get R (head R w) R.zero) = R.zero
      · left;apply lt_of_lt_of_le _ (base_le R _ _)
        rw [R5WFreeze.start,if_pos e];exact (R5WBlocks.lt_next R).mpr le_rfl
      exact .inr e
    exact F.prior src pool live l atRow simple row.2.1 law.lower le_rfl
      ((R5WHistory.old_iff simple row le_rfl law.lower).mpr (law.root keep))
  intro k h
  unfold R5WRebase.paintAt R5WRebase.limit
  rw [address_eq R l] at h ⊢
  exact ⟨(tape.body k h).1,support _ (tape.body k h).2⟩
end
end R5ZHZYFront.Start

import R5WTerminalOpen
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WTerminal
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WChanges (Live present shortest same_step earlier_head)
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (m : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
open R5WRebase (Prints limit paidRoot)
open R5WKeys (has sheet expr column rise)
open R5WHistory (Prior Parent Listed Attached)

section
variable (M : RawModel (Tests V))

def Cited (s w t : Num V) := ∀ i < len M t, M.left (get M t i) = M.S M.one →
  ∀ j, M.right (get M t i) = M.S j → j < phys M w → Prior M s (phys M w) (phys M w) j

structure Tape (s w f B : Num V) : Prop where
  size : ∀ k, k < len M (paidRoot M w f B) ↔ add M (start M w) k < len M (head M w)
  entry : ∀ k < len M (paidRoot M w f B),
    let u := get M (paidRoot M w f B) k
    let h := add M (start M w) k
    (∃ j, Parent M (head M w) h j ∧ M.left u = M.S (get M f j)) ∧
      Prints M f B (phys M w) (rise M w h) (expr M (M.right u)) ∧ Cited M s w (rise M w h)
  body : ∀ k, has M w k → Prints M f B (phys M w) (sheet M w k)
    (column M (R5WRebase.value M (loc M w) f B k)) ∧ Cited M s w (sheet M w k)
end

include m first run src pool

theorem script {s t base cap : Num V} (live : Live F g x) (l : Load R H x w f)
    (listed : Listed R (d t) base s) (eq : base = R5WBranches.base R w)
    (atW : Attached R s base (word R w) s) (tape : Tape R s w i cap) :
    Script R H x (B.cut F.first x) i cap := by
  subst base
  obtain ⟨b,r,_,child⟩ := readLive m first live
  obtain ⟨_,_,_,step,load,_⟩ := Child.read R child
  have cut := first.first x _ f l _ (show Reply R (head R w) _ from
    (Load.unique R load l).1 ▸ step.2.2.2.2)
  have bound := (R5WChanges.layer_of m first run src pool live l).1
  have high : phys R w < len R s := by rw [atW.1];exact R5WBlocks.shift_strict R _ bound
  have simple := (src.simple t).simple listed high
  have row := (((src.inspect t).layer listed).2 _ high (base_le R _ _)).1
  have line : get R s (phys R w) = head R w := atW.2.2 _ bound
  have support (v) (c : Cited R s w v) : Supported R H x v := by
    intro k h r j e lt
    unfold R5WRebase.limit at lt;rw [address_eq R l] at lt
    exact prior m first run src pool live l atW.2.2 simple row.2.1 lt le_rfl (c k h r j e lt)
  rw [m.first,cut]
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
    exact prior m first run src pool live l atW.2.2 simple row.2.1 law.lower le_rfl
      ((R5WHistory.old_iff simple row le_rfl law.lower).mpr (law.root keep))
  intro k h
  unfold R5WRebase.paintAt R5WRebase.limit
  rw [address_eq R l] at h ⊢
  exact ⟨(tape.body k h).1,support _ (tape.body k h).2⟩

omit m first run src pool in
def Tapes (R : RawModel (Tests V)) (d : Num V → Num V) :=
  ∀ t s w, Listed R (d t) (R5WBranches.base R w) s → Attached R s (R5WBranches.base R w) (word R w) s →
    col R w < len R (word R w) → ∀ j, Reply R (head R w) j → ∀ f b, Tape R s w f (R.S b)

theorem scripts (tapes : Tapes R d) {q : Old V} {e : R5WChart.Event P} (keep : F.kept (view V g) a e)
    (issue : Issued H a q) : Scripts R B F g a q := by
  intro x h i lt y tag f b _
  have mom := receive run keep issue h
  have k := R5WChanges.retained run keep (F.bottom e)
  obtain ⟨z,r,l⟩ := loaded m first (present run mom.1)
  have obs := point m first run src pool a mom ((F.request run _ _).mp k).1 lt
  unfold lenAt at lt
  rw [address_eq R l] at lt obs
  obtain ⟨u,p⟩ := h
  have live : Live F g y := by
    rcases (classify m first run src pool a mom.1 l lt).2 with ⟨c,_⟩|⟨_,⟨st,t⟩|⟨_,reuse⟩⟩
    · apply False.elim;apply tag;apply obs.1.shut.mp
      rw [obs.2.1,R5WRebase.atKid,address_eq R l]
      simp only [R5WRebase.childSite,R5WMixedRows.entry,R5WMixed.Shut,layer,site,R.left_pair,R.right_pair];exact c
    · have dom := ((F.request run _ _).mp k).2.2
      obtain ⟨d,q',e,w,_⟩ := dom
      obtain rfl := issued_unique e issue
      unfold y;rw [t];exact (enroll m first run k e w.1 p l st).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,v,_⟩ := reuse
    exact v
  obtain ⟨_,_,_,child⟩ := readLive m first live
  obtain ⟨p,w,_,st,r,_⟩ := Child.read R child
  obtain ⟨bound,t,s,ls,att⟩ := R5WChanges.layer_of m first run src pool live r
  exact script m first run src pool live r ls rfl att (tapes _ _ _ ls att bound _ st.2.2.2.2 f b)
end
end R5WTerminal

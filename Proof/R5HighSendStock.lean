import R5HighSendRoute

/-! 首切冻结记录。仅要求已选项的生成式，不要求对整个旧数域作外部归纳。 -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace R5HighSend
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WTerminal
open R5WFreeze hiding Child Step push_load zero_load inherit_slots
open R5WCrossStep (Below below_pr Step Child push_load zero_load inherit_slots)
open R5WChanges (phys_def Copy Ticket Ledger copy_def used lookup here)
open R5WReselectSend (Record record_def)
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {u : Num V → Old V} {L : Old V → Prop}
  {x y r t f : Old V} {z w i j : Num V} {a b : O H}

structure Stock (R : RawModel (Tests V)) (H : HeadData V)
    (u : Num V → Old V) (L : Old V → Prop) : Prop where
  names : BareRun.Named H
  ad : Admissible H u
  read : Def V {old} L
  generate : ∀ x, L x → ∃ a r, Child R H a r x ∧
    (a = zero H → ∃ i, u i = r) ∧ (zero H < a → L r ∧ Ticket H a r ∧
      ∀ j b, Slot R H r j b → b < a)

namespace Stock
variable (S : Stock R H u L)
include S

lemma loaded (l : L x) : ∃ z f, Load R H x z f := by
  obtain ⟨_,_,c,_⟩ := S.generate _ l
  obtain ⟨_,_,_,_,h,_⟩ := Child.read R c
  exact ⟨_,_,h⟩

theorem shortest (l : L x) {f : Old V} (a : Load R H x z f)
    {J : Old V → Prop} (read : Def V {old} J) (init : J x) :
    ∃ y w h, L y ∧ Load R H y w h ∧ J y ∧
      ∀ r v k, L r → Load R H r v k → J r → ¬phys R v < phys R w := by
  let Q := fun i => ∃ y w h, L y ∧ Load R H y w h ∧ J y ∧ phys R w = i
  have d : Def V {nat} Q := by
    have t : Term {nat} (nat (V := V)) := .inl rfl
    refine exOld H ?_
    intro Z Δ π m y b
    refine exN H ?_
    intro W Θ ρ o w c
    refine exOld H ?_
    intro A Λ σ p h e
    have v := (o.trans p).term b
    have live : Def V Λ (fun r => L (y (ρ (σ r)))) := by
      exact S.read.comp (y ∘ ρ ∘ σ) (by rintro _ rfl; exact v)
    exact live.and ((load_def R S.names (x := y ∘ ρ ∘ σ) (z := w ∘ σ) v (p.term c) e).and
      (
        ((read.comp (y ∘ ρ ∘ σ) (by rintro _ rfl;exact v)).and
          (phys_def R S.names (s := w ∘ σ) (t := π ∘ ρ ∘ σ) (p.term c) ((m.trans (o.trans p)).term t)))))
  obtain ⟨_,⟨y,w,h,ly,wy,jy,rfl⟩,min⟩ := leastNum H d ⟨_,x,z,f,l,a,init,rfl⟩
  refine ⟨_,_,_,ly,wy,jy,fun r v k f1 f2 f3 lt => ?_⟩
  rw [← congrFun (congrFun R.less _ ) _] at lt
  exact min _ ((num_lt S.names _ _).mp lt) ⟨_,_,_,f1,f2,f3,rfl⟩


theorem ascend {J : Old V → Prop} (low : Def V {old} J)
    (base : ∀ p q, Step R p q → (∃ i, u i = numeral H p) → L (numeral H q) →
      J (numeral H q))
    (next : ∀ b s p q h, zero H < b → (∀ j b', Slot R H s j b' → b' < b) → Load R H s p h →
      Step R p q → L (pack H b s q (put H h (phys R p) b)) →
      J s → J (pack H b s q (put H h (phys R p) b)))
    (pick : L x) : J x := by
  have d := pick
  obtain ⟨_,_,a⟩ := S.loaded d
  by_contra fail
  have sel := S.read
  obtain ⟨y,w,h,l,load,⟨hit,bad⟩,mn⟩ := S.shortest d a (sel.and low.neg) ⟨pick,fail⟩
  obtain ⟨b,s,⟨p,q,st,c⟩,baseReg,reg⟩ := S.generate _ l
  rcases c with ⟨rfl,rfl,rfl⟩|⟨pos,t,sl,rfl⟩
  · exact bad (base p q st (baseReg rfl) hit)
  apply bad (next b s p q t pos (reg pos).2.2 sl st hit ?_)
  have old := (reg pos).1
  have e := (Load.unique R (push_load R sl st) load).1
  by_contra n
  exact mn s p t old sl ⟨old,n⟩ (e ▸ Below.lt R st.1)


theorem slot_lt (pick : L x) (l : i < j)
    (p : Slot R H x i a) (q : Slot R H x j b) : a < b := by
  by_contra bad
  let J := fun r => Slot R H r i a ∧ Slot R H r j b
  have low : Def V {old} J :=
    (slot_def R S.names (Γ := {old}) (x := id) (i := fun _ => i) (a := fun _ => a) (.inl rfl) (Term.const _) (Term.const _)).and
    (slot_def R S.names (Γ := {old}) (x := id) (i := fun _ => j) (a := fun _ => b) (.inl rfl) (Term.const _) (Term.const _))
  refine S.ascend low.neg ?_ ?_ pick ⟨p,q⟩
  · rintro u v st _ _ ⟨h,k⟩
    have lr := zero_load (H := H) R st
    rw [Load.slot R lr,one_entry] at h k
    exact l.ne (h.1.trans k.1.symm)
  rintro c r u v f pos req load st _ no ⟨h,k⟩
  rw [inherit_slots R load st] at h k
  have bound : j ≤ phys R u := k.elim (fun s => (load.1 _ _ ((Load.slot R load).mp s)).1.le)
    (fun s => s.1.le)
  have old := h.resolve_right fun s => (l.trans_le bound).ne s.1
  obtain ⟨_,rfl⟩ := k.resolve_left fun s => no ⟨old,s⟩
  exact bad (req i a old)

theorem ordered (pick : L x) : R5WPrices.Ordered R H x := by
  rintro i (rfl|⟨a,p,rfl,h⟩) j (rfl|⟨b,q,rfl,k⟩) lt
  · exact (lt_irrefl _ lt).elim
  · rw [R5WChanges.none,R5WChanges.here R k];exact WithBot.bot_lt_coe _
  · exact ((R5WBlocks.zero_le R _).not_gt lt).elim
  rw [R5WChanges.here R h,R5WChanges.here R k,WithBot.coe_lt_coe]
  exact S.slot_lt pick ((R5WBlocks.next R).mp ((R5WBlocks.lt_next R).mp lt)) h k


theorem locate (pick : L x) {f : Old V} (l : Load R H x z f)
    (slot : Slot R H x i a) (pos : zero H < a) : ∃ r, Record R H x z i r ∧ Ticket H a r := by
  let J := fun y => (R5WFreeze.address R H y = z ∨ Below R (R5WFreeze.address R H y) z) ∧
    Slot R H y i a ∧ Copy R H x y i
  have read : Def V {old} J := by
    have t : Term {old} (old (V := V)) := .inl rfl
    refine Def.and ?_ ((slot_def R S.names (x := id) (i := fun _ => i) (a := fun _ => a) t (Term.const _)
      (Term.const _)).and (copy_def R S.names x (q := id) (t := fun _ => i) t (Term.const _)))
    refine (address_read R S.names).bind (numbers H) (S := fun y => y.2 = z ∨ Below R y.2 z) ?_
    have e := R5WFreeze.test_def R S.names ((Raw.PR.id.left.eq Raw.PR.id.right).or below_pr)
      (z := Prod.snd) (y := fun _ => z) (Γ := up {old (V := V)} nat) (Term.snd _ _) (Term.const _)
    simpa only [R.left_pair,R.right_pair] using e
  obtain ⟨y,w,h,ly,load,⟨eq,hit,cp⟩,mn⟩ := S.shortest pick l read
    ⟨.inl (address_eq R l),slot,fun _ _ _ => Iff.rfl⟩
  rw [address_eq R load] at eq
  obtain ⟨b,s,⟨p,q,step,c⟩,_,hq⟩ := S.generate _ ly
  rcases c with ⟨rfl,_,rfl⟩|⟨hi,t,sl,rfl⟩
  · exact (pos.ne' (one_entry.mp ((Load.slot R (R5WCrossStep.zero_load R step)).mp hit)).2).elim
  obtain ⟨old,⟨u,pay,k,entry⟩,_⟩ := hq hi
  obtain rfl := (Load.unique R (R5WCrossStep.push_load R sl step) load).1
  have down : Below R p z := eq.elim (fun e => e ▸ step.1) (Below.trans R step.1)
  have prev (j) (e : j < phys R p) (c) : Slot R H s j c ↔
      Slot R H (pack H b s q (put H t (phys R p) b)) j c := by
    rw [R5WCrossStep.inherit_slots R sl step,or_iff_left]; exact fun w => e.ne w.1
  rcases (R5WCrossStep.inherit_slots R sl step).mp hit with inherited|⟨rfl,rfl⟩
  · have lt := (sl.1 _ _ ((Load.slot R sl).mp inherited)).1
    exact (mn _ _ _ old sl ⟨.inr (by rw [address_eq R sl];exact down),inherited,
      fun j h b => (prev _ (h.trans lt) b).trans (cp j h b)⟩ (Below.lt R step.1)).elim
  exact ⟨s,⟨_,_,sl,down,rfl,fun j h b => (prev _ h b).trans (cp j h b)⟩,u,pay,k,entry⟩

def ledger (pick : L x) {f : Old V} (l : Load R H x z f) : Ledger R H where
  rel := Record R H x z
  read := record_def R S.names _ _
  name := lookup R H x
  used := used R H x
  strict := S.ordered pick
  ticket := by
    rintro i b pos (zero|⟨a,j,eq,h⟩) name
    · rw [zero,R5WChanges.none] at name;exact (WithBot.bot_ne_coe name).elim
    obtain rfl := R.succ_injective eq
    obtain rfl := WithBot.coe_eq_coe.mp ((here R h).symm.trans name)
    exact S.locate pick l h pos

theorem anchor (pick : L x) (l : Load R H x z f) :
    ∃ i p, u i = numeral H p ∧ Below R p z := by
  let J := fun x => ∃ i p, u i = numeral H p ∧ Below R p (R5WFreeze.address R H x)
  have small : Def V {old} J := by
    obtain ⟨q,rep⟩ := S.ad
    refine exN H ?_
    intro Y Δ π n i t
    refine exN H ?_
    intro Z Θ ρ w p b
    have e := at_def H (g := fun _ => q) (j := i ∘ ρ) (r := numeral H ∘ p)
      (Term.const _) (w.term t) b
    refine (e.congr (fun _ => rep.2 _ _)).and ?_
    have read := (address_read R S.names).comp (π ∘ ρ) (by rintro _ rfl; exact (n.trans w).term (.inl rfl))
    refine read.bind (numbers H) (S := fun v => Below R (p v.1) v.2) ?_
    have h := R5WFreeze.test_def R S.names below_pr (z := p ∘ Prod.fst) (y := Prod.snd)
      (b.fst nat) (Term.snd _ _)
    simpa only [comp_apply,R.left_pair,R.right_pair] using h
  rw [← address_eq R l]
  refine S.ascend small ?_ ?_ pick
  · rintro p q st ⟨i,h⟩ _
    exact ⟨i,p,h,by rw [address_eq R (zero_load R st)];exact st.1⟩
  rintro b s p q h _ _ a st _ ⟨i,t,c,w⟩
  rw [address_eq R a] at w
  exact ⟨i,t,c,by rw [address_eq R (push_load R a st)];exact Below.trans R w st.1⟩


open R5WHistory (Reaches Prior Simple once)
variable {k : ℕ} {D : R5WCode.Decoder k} {d : Num V → Num V}
  (src : Source R D d) (pool : ∀ i, R5WBlocks.member H R d (u i))
include src pool
theorem prior (live : L x) (l : Load R H x z f) {s T : Num V}
    (row : ∀ p, p = z ∨ Below R p z → get R s (phys R p) = head R p)
    (simple : Simple R s T) (ok : R5WHistory.Correct R (once R s T) T)
    (it0 : i < T) (lt : phys R z ≤ T) (p : Prior R s T (phys R z) i) : Has R H x i := by
  let J := fun r => let u := phys R (R5WFreeze.address R H r)
                    (u ≤ T ∧ Prior R s T u i) ∧ ¬Has R H r i
  have low : Def V {old} J := by
    have has : Def V {old} (fun r => Has R H r i) := by
      refine exOrd ?_
      intro Y Δ π k b h
      exact slot_def R S.names (x := π) (i := fun _ => i) (k.term (.inl rfl)) (Term.const _) h
    refine Def.and ?_ has.neg
    refine (column_read R S.names phys_pr).bind (numbers H) (S := fun v => v.2 ≤ T ∧ Prior R s T v.2 i) ?_
    have a := Raw.PR.id.left
    have b := Raw.PR.id.right
    have u := (a.left.left.lt b).neg.and (R5WHistory.prior_pr a.right a.left.left b a.left.right)
    have q := R5WFreeze.test_def R S.names u (z := fun _ => R.pair (R.pair T i) s) (y := Prod.snd)
      (Γ := up {old (V := V)} nat) (Term.const _) (Term.snd _ _)
    simpa only [R.left_pair,R.right_pair,not_lt] using q
  let A := fun y => R5WFreeze.address R H y = z ∨ Below R (R5WFreeze.address R H y) z
  have read : Def V {old} A := by
    refine (address_read R S.names).bind (numbers H) (S := fun y => y.2 = z ∨ Below R y.2 z) ?_
    have e := R5WFreeze.test_def R S.names ((Raw.PR.id.left.eq Raw.PR.id.right).or below_pr)
      (z := Prod.snd) (y := fun _ => z) (Γ := up {old (V := V)} nat) (Term.snd _ _) (Term.const _)
    simpa only [R.left_pair,R.right_pair] using e
  by_contra fail
  obtain ⟨y,w,_,ly,load,⟨eq,⟨u,path⟩,miss⟩,min⟩ := S.shortest live l (read.and low) (by
    unfold J A;rw [address_eq R l];exact ⟨.inl rfl,⟨lt,p⟩,fail⟩)
  unfold A at eq
  rw [address_eq R load] at u path eq
  obtain ⟨k,klt,krep,sub⟩ := path
  have edge := (simple.once u k).mp krep
  rw [rep_iff,row w eq] at edge
  obtain ⟨a,r,⟨p,q,st,c⟩,baseReg,reg⟩ := S.generate _ ly
  have qw : q = w := by
    rcases c with ⟨_,_,rfl⟩|⟨_,_,h,rfl⟩
    · exact (Load.unique R (zero_load R st) load).1
    exact (Load.unique R (push_load R h st) load).1
  subst q
  obtain rfl : k = phys R p := reply_unique R edge st.2
  have ik := R5WChanges.bound ok (klt.trans_le u) it0 sub
  have lower : i < phys R p := by
    refine ik.lt_of_ne ?_
    intro h; apply miss;rw [h];refine ⟨a,?_⟩
    rcases c with ⟨rfl,_,rfl⟩|⟨_,_,ll,rfl⟩
    · exact (Load.slot R (zero_load R st)).mpr (one_entry.mpr ⟨rfl,rfl⟩)
    exact (inherit_slots R ll st).mpr (.inr ⟨rfl,rfl⟩)
  have align : Below R p z := eq.elim (fun e => e ▸ st.1) (Below.trans R st.1)
  rcases c with ⟨rfl,rfl,_⟩|⟨pos,t,ll,rfl⟩
  · obtain ⟨b,e⟩ := baseReg rfl
    obtain ⟨⟨n,e',_⟩,root⟩ := rooted src pool e
    obtain ⟨_,_,rep',_⟩ := ((ok _ (klt.trans_le u) _ it0).mp sub).resolve_left lower.ne'
    rw [simple.once (klt.trans_le u).le,rep_iff,row p (.inr align)] at rep'
    exact none_of_closed R (src.marked n).2.1.1 (root.bound.trans_eq e') root.closed _ rep'
  apply min r p t (reg pos).1 ll _ klt
  unfold J A;rw [address_eq R ll]
  refine ⟨.inr align,⟨(klt.trans_le u).le,((ok _ (klt.trans_le u) _ it0).mp sub).resolve_left lower.ne'⟩,?_⟩
  rintro ⟨b,v'⟩; exact miss ⟨_,(inherit_slots R ll st).mpr (.inl v')⟩



#print axioms ledger
#print axioms prior
end Stock
end
end R5HighSend

import R5ZHZYScanMotion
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
open R5WCrossStep (Child Step Below Valid below_pr zero_load push_load inherit_slots visible)
open R5WTerminal (Has)
open R5WChanges (phys_def)
open R5WHistory (Reaches Prior Inspect Simple OnceEdge once Prior old_iff FirstEdge)
variable (X : Input H R d u m b) {W : X.E → Row H} (v : X.Done W)
  {x y f : Old V} {z i j : Num V} {a : O H}


def request (W : X.E → Row H) (a : O H) (x : Old V) :=
  (R5WCrossStep.origin R X.names X.ad).source a x ∧ (a = zero H ∨ (W X.startCut).keep a)

theorem readLive (l : (X.T W X.startCut).member x) : ∃ a t, X.request W a t ∧ R5WCrossStep.Child R H a t x := by
  obtain ⟨a,t,r,c⟩ := l.1.1 rfl
  have n : (X.plan.raw X.startCut).name x = ↑a := R5WCrossStep.first_label R c (X.initial x)
  refine ⟨a,t,⟨r,?_⟩,c⟩
  rcases l.2 rfl with e|⟨b,k,e⟩
  · exact .inl (WithBot.coe_eq_coe.mp (n.symm.trans e))
  exact .inr ((WithBot.coe_eq_coe.mp (n.symm.trans e)).symm ▸ k)

include v

theorem chosen (pos : zero H < a) (req : X.request W a x) :
    (W X.startCut).take x ∧ (X.T W X.startCut).name x < ↑a ∧ ∀ i b, Slot R H x i b → b < a := by
  obtain ⟨_,g,q,_,m⟩ := req.1.resolve_left fun t => pos.ne' t.1
  exact Plan.enrolled v.run (req.2.resolve_left pos.ne') ⟨g,q,m⟩
theorem shortest (l : (X.T W X.startCut).member x) {f : Old V} (a : Load R H x z f)
    {J : Old V → Prop} (read : Def V {old} J) (init : J x) :
    ∃ y w h, (X.T W X.startCut).member y ∧ Load R H y w h ∧ J y ∧
      ∀ r v k, (X.T W X.startCut).member r → Load R H r v k → J r → ¬phys R v < phys R w := by
  let Q := fun i => ∃ y w h, (X.T W X.startCut).member y ∧ Load R H y w h ∧ J y ∧ phys R w = i
  have d : Def V {nat} Q := by
    have t : Term {nat} (nat (V := V)) := .inl rfl
    refine exOld H ?_
    intro Z Δ π m y b
    refine exN H ?_
    intro W₀ Θ ρ o w c
    refine exOld H ?_
    intro A Λ σ p h e
    have v₀ := (o.trans p).term b
    have live : Def V Λ (fun r => (X.T W X.startCut).member (y (ρ (σ r)))) := by
      apply (v.visible.table (P := X.plan) X.data).member.comp (fun r => (X.startCut,y (ρ (σ r))))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact v₀
      exact Term.const (j X.startCut)
    exact live.and ((load_def R X.names (x := y ∘ ρ ∘ σ) (z := w ∘ σ) v₀ (p.term c) e).and
      (
        ((read.comp (y ∘ ρ ∘ σ) (by rintro _ rfl;exact v₀)).and
          (phys_def R X.names (s := w ∘ σ) (t := π ∘ ρ ∘ σ) (p.term c) ((m.trans (o.trans p)).term t)))))
  obtain ⟨_,⟨y,w,h,ly,wy,jy,rfl⟩,min⟩ := leastNum H d ⟨_,x,z,f,l,a,init,rfl⟩
  refine ⟨_,_,_,ly,wy,jy,fun r v k f1 f2 f3 lt => ?_⟩
  rw [← congrFun (congrFun R.less _ ) _] at lt
  exact min _ ((num_lt X.names _ _).mp lt) ⟨_,_,_,f1,f2,f3,rfl⟩

theorem ascend {J : Old V → Prop} (low : Def V {old} J)
    (base : ∀ p q, R5WCrossStep.Step R p q → (∃ i, u i = numeral H p) → (W X.startCut).take (numeral H q) →
      J (numeral H q))
    (next : ∀ b s p q h, zero H < b → X.request W b s → Load R H s p h →
      R5WCrossStep.Step R p q → (W X.startCut).take (pack H b s q (put H h (phys R p) b)) →
      J s → J (pack H b s q (put H h (phys R p) b)))
    (pick : (W X.startCut).take x) : J x := by
  have d := Plan.present v.run pick
  obtain ⟨_,_,a,_⟩ := X.loaded v x pick
  by_contra fail
  have sel := v.visible.atCut X.startCut
  obtain ⟨y,w,h,l,load,⟨hit,bad⟩,mn⟩ := X.shortest v d a (sel.and low.neg) ⟨pick,fail⟩
  obtain ⟨b,s,reg,p,q,st,c⟩ := X.readLive l
  rcases c with ⟨rfl,rfl,rfl⟩|⟨pos,t,sl,rfl⟩
  · exact bad (base p q st (reg.1.resolve_right fun u => lt_irrefl _ u.1).2 hit)
  apply bad (next b s p q t pos reg sl st hit ?_)
  have old := (X.chosen v pos reg).1
  have e := (Load.unique R (R5WCrossStep.push_load R sl st) load).1
  by_contra n
  exact mn s p t (Plan.present v.run old) sl ⟨old,n⟩ (e ▸ R5WCrossStep.Below.lt R st.1)

theorem earlierSlot (live : (X.T W X.startCut).member x) (l : Load R H x z f) {s T : Num V}
    (row : ∀ p, p = z ∨ R5WCrossStep.Below R p z → get R s (phys R p) = head R p)
    (simple : Simple R s T) (ok : R5WHistory.Correct R (once R s T) T)
    (it0 : i < T) (lt : phys R z ≤ T) (p : Prior R s T (phys R z) i) : Has R H x i := by
  let J := fun r => let u := phys R (R5WFreeze.address R H r)
                    (u ≤ T ∧ Prior R s T u i) ∧ ¬Has R H r i
  have low : Def V {old} J := by
    have has : Def V {old} (fun r => Has R H r i) := by
      refine exOrd ?_
      intro Y Δ π k b h
      exact slot_def R X.names (x := π) (i := fun _ => i) (k.term (.inl rfl)) (Term.const _) h
    refine Def.and ?_ has.neg
    refine (column_read R X.names phys_pr).bind (numbers H) (S := fun v => v.2 ≤ T ∧ Prior R s T v.2 i) ?_
    have a := Raw.PR.id.left
    have b := Raw.PR.id.right
    have u := (a.left.left.lt b).neg.and (R5WHistory.prior_pr a.right a.left.left b a.left.right)
    have q := R5WFreeze.test_def R X.names u (z := fun _ => R.pair (R.pair T i) s) (y := Prod.snd)
      (Γ := up {old (V := V)} nat) (Term.const _) (Term.snd _ _)
    simpa only [R.left_pair,R.right_pair,not_lt] using q
  let A := fun y => R5WFreeze.address R H y = z ∨ R5WCrossStep.Below R (R5WFreeze.address R H y) z
  have read : Def V {old} A := by
    refine (address_read R X.names).bind (numbers H) (S := fun y => y.2 = z ∨ R5WCrossStep.Below R y.2 z) ?_
    have e := R5WFreeze.test_def R X.names ((Raw.PR.id.left.eq Raw.PR.id.right).or R5WCrossStep.below_pr)
      (z := Prod.snd) (y := fun _ => z) (Γ := up {old (V := V)} nat) (Term.snd _ _) (Term.const _)
    simpa only [R.left_pair,R.right_pair] using e
  by_contra fail
  obtain ⟨y,w,_,ly,load,⟨eq,⟨u,path⟩,miss⟩,min⟩ := X.shortest v live l (read.and low) (by
    unfold J A;rw [address_eq R l];exact ⟨.inl rfl,⟨lt,p⟩,fail⟩)
  unfold A at eq
  rw [address_eq R load] at u path eq
  obtain ⟨k,klt,krep,sub⟩ := path
  have edge := (simple.once u k).mp krep
  rw [rep_iff,row w eq] at edge
  obtain ⟨a,r,reg,p,q,st,c⟩ := X.readLive ly
  have qw : q = w := by
    rcases c with ⟨_,_,rfl⟩|⟨_,_,h,rfl⟩
    · exact (Load.unique R (R5WCrossStep.zero_load R st) load).1
    exact (Load.unique R (R5WCrossStep.push_load R h st) load).1
  subst q
  obtain rfl : k = phys R p := reply_unique R edge st.2
  have ik := R5WChanges.bound ok (klt.trans_le u) it0 sub
  have lower : i < phys R p := by
    refine ik.lt_of_ne ?_
    intro h; apply miss;rw [h];refine ⟨a,?_⟩
    rcases c with ⟨rfl,_,rfl⟩|⟨_,_,ll,rfl⟩
    · exact (Load.slot R (R5WCrossStep.zero_load R st)).mpr (one_entry.mpr ⟨rfl,rfl⟩)
    exact (R5WCrossStep.inherit_slots R ll st).mpr (.inr ⟨rfl,rfl⟩)
  have align : R5WCrossStep.Below R p z := eq.elim (fun e => e ▸ st.1) (R5WCrossStep.Below.trans R st.1)
  rcases c with ⟨rfl,rfl,_⟩|⟨pos,t,ll,rfl⟩
  · obtain ⟨_,b,e⟩ := reg.1.resolve_right (fun n => lt_irrefl _ n.1)
    obtain ⟨⟨n,e',_⟩,root⟩ := R5WTerminal.rooted X.src X.mem e
    obtain ⟨_,_,rep',_⟩ := ((ok _ (klt.trans_le u) _ it0).mp sub).resolve_left lower.ne'
    rw [simple.once (klt.trans_le u).le,rep_iff,row p (.inr align)] at rep'
    exact none_of_closed R (X.src.marked n).2.1.1 (root.bound.trans_eq e') root.closed _ rep'
  apply min r p t (Plan.present v.run (X.chosen v pos reg).1) ll _ klt
  unfold J A;rw [address_eq R ll]
  refine ⟨.inr align,⟨(klt.trans_le u).le,((ok _ (klt.trans_le u) _ it0).mp sub).resolve_left lower.ne'⟩,?_⟩
  rintro ⟨b,v'⟩; exact miss ⟨_,(R5WCrossStep.inherit_slots R ll st).mpr (.inl v')⟩


theorem anchor (pick : (W X.startCut).take x) (l : Load R H x z f) :
    ∃ i p, u i = numeral H p ∧ R5WCrossStep.Below R p z := by
  let J := fun x => ∃ i p, u i = numeral H p ∧ R5WCrossStep.Below R p (R5WFreeze.address R H x)
  have small : Def V {old} J := by
    obtain ⟨q,rep⟩ := X.ad
    refine exN H ?_
    intro Y Δ π n i t
    refine exN H ?_
    intro Z Θ ρ w p b
    have e := at_def H (g := fun _ => q) (j := i ∘ ρ) (r := numeral H ∘ p)
      (Term.const _) (w.term t) b
    refine (e.congr (fun _ => rep.2 _ _)).and ?_
    have read := (address_read R X.names).comp (π ∘ ρ) (by rintro _ rfl; exact (n.trans w).term (.inl rfl))
    refine read.bind (numbers H) (S := fun v => R5WCrossStep.Below R (p v.1) v.2) ?_
    have h := R5WFreeze.test_def R X.names R5WCrossStep.below_pr (z := p ∘ Prod.fst) (y := Prod.snd)
      (b.fst nat) (Term.snd _ _)
    simpa only [comp_apply,R.left_pair,R.right_pair] using h
  rw [← address_eq R l]
  refine X.ascend v small ?_ ?_ pick
  · rintro p q st ⟨i,h⟩ _
    exact ⟨i,p,h,by rw [address_eq R (R5WCrossStep.zero_load R st)];exact st.1⟩
  rintro b s p q h _ _ a st _ ⟨i,t,c,w⟩
  rw [address_eq R a] at w
  exact ⟨i,t,c,by rw [address_eq R (R5WCrossStep.push_load R a st)];exact R5WCrossStep.Below.trans R w st.1⟩

theorem layer_of (pick : (W X.startCut).take x) (l : Load R H x z f) :
    R5WCrossStep.Valid R z ∧ ∃ a s, R.left z = d a ∧ R5WHistory.Listed R (d a) (R5WBranches.base R z) s ∧
      R5WHistory.Attached R s (R5WBranches.base R z) (word R z) s ∧
      ∀ p, p = z ∨ R5WCrossStep.Below R p z → get R s (phys R p) = head R p := by
  obtain ⟨i,p,e,h⟩ := X.anchor v pick l
  obtain ⟨⟨a,t,_⟩,_⟩ := R5WTerminal.rooted X.src X.mem e
  have eq := h.2.2.1.symm.trans t
  obtain ⟨s,r,w⟩ := R5WCrossStep.visible R (eq.symm ▸ X.src.inspect a) h.2.1
  exact ⟨h.2.1,a,s,eq,eq ▸ r,w⟩

variable {a₀ : O H}
theorem slot_lt (pick : (W X.startCut).take x) (l : i < j)
    (p : Slot R H x i a) (q : Slot R H x j a₀) : a < a₀ := by
  by_contra bad
  let J := fun r => Slot R H r i a ∧ Slot R H r j a₀
  have low : Def V {old} J :=
    (slot_def R X.names (Γ := {old}) (x := id) (i := fun _ => i) (a := fun _ => a) (.inl rfl) (Term.const _) (Term.const _)).and
    (slot_def R X.names (Γ := {old}) (x := id) (i := fun _ => j) (a := fun _ => a₀) (.inl rfl) (Term.const _) (Term.const _))
  refine X.ascend v low.neg ?_ ?_ pick ⟨p,q⟩
  · rintro u v₀ st _ _ ⟨h,k⟩
    have lr := R5WCrossStep.zero_load (H := H) R st
    rw [Load.slot R lr,one_entry] at h k
    exact l.ne (h.1.trans k.1.symm)
  rintro c r u v₀ f pos req load st _ no ⟨h,k⟩
  rw [R5WCrossStep.inherit_slots R load st] at h k
  have bound : j ≤ phys R u := k.elim (fun s => (load.1 _ _ ((Load.slot R load).mp s)).1.le)
    (fun s => s.1.le)
  have old := h.resolve_right fun s => (l.trans_le bound).ne s.1
  obtain ⟨_,rfl⟩ := k.resolve_left fun s => no ⟨old,s⟩
  have mom := X.chosen v pos req

  exact bad (mom.2.2 i a old)

theorem ordered (pick : (W X.startCut).take x) : R5WPrices.Ordered R H x := by
  rintro i (rfl|⟨a,p,rfl,h⟩) j (rfl|⟨b,q,rfl,k⟩) lt
  · exact (lt_irrefl _ lt).elim
  · rw [R5WChanges.none,R5WChanges.here R k];exact WithBot.bot_lt_coe _
  · exact ((R5WBlocks.zero_le R _).not_gt lt).elim
  rw [R5WChanges.here R h,R5WChanges.here R k,WithBot.coe_lt_coe]
  exact X.slot_lt v pick ((R5WBlocks.next R).mp ((R5WBlocks.lt_next R).mp lt)) h k


open R5WKeys (lengthAt Profile)
variable (test : ∀ n, Profile R (d n))
include test
theorem all_logged (pick : (W X.startCut).take x) (load : Load R H x z f) (lt : i < lengthAt R H x) :
    R5WPrices.Logged R H x (R5WPrices.val R (R5WPrices.col R H x) i) := by
  obtain ⟨val,n,s,_,ls,att,rows⟩ := X.layer_of v pick load
  have uz := val.2.1
  have lt' : phys R z < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ uz
  have row := (((X.src.inspect n).layer ls).2 _ lt' (base_le R _ _)).1
  have atZ : get R s (phys R z) = head R z := att.2.2 _ uz
  have simple := (X.src.simple n).simple ls lt'
  obtain ⟨j,jl,e⟩ := ls
  have check := test n j jl
  simp only [e,R.left_pair,R.right_pair] at check
  rw [lengthAt,address_eq R load] at lt
  have q := check _ lt' (base_le R _ _).not_gt i (by rw [atZ];exact lt)
  rw [atZ] at q
  rw [R5WPrices.Logged,R5WPrices.val,R5WPrices.col,address_eq R load]
  intro k l
  unfold R5WPrices.TokenOK
  rcases q _ l with ⟨tag,hi|⟨p,w,r,b⟩⟩|⟨tag,r⟩
  · rw [if_pos tag,R5WPrices.baseAt,address_eq R load];exact .inl hi
  · rw [if_pos tag]
    obtain ⟨b,c⟩ := X.earlierSlot v (Plan.present v.run pick) load rows simple row.2.1 w le_rfl b
    exact .inr ⟨b,p,r,c⟩
  rw [if_neg tag];exact r



theorem old_price (pick : (W X.startCut).take x) : R5WPrices.Physical R decoder H x := by
  obtain ⟨z,f,load,_⟩ := X.loaded v x pick
  obtain ⟨val,j,_,eq,_⟩ := X.layer_of v pick load
  obtain ⟨u,w,_,wordEq,baseEq⟩ := R5WCrossStep.Valid.walk R val
  rw [eq] at w
  have ok := R5ZHZYCover.cert R _ (X.src.marked j).1
  have atZ := R5WKeys.walk_at R ok w
  rw [← wordEq,← baseEq] at atZ
  have q := ok.2.2 _ atZ.1 _ atZ.2.1 atZ _ val.2.1
  refine ⟨X.ordered v pick,fun _ => X.all_logged v test pick load,?_⟩
  rw [lengthAt,R5WPrices.col,R5WPrices.baseAt,address_eq R load]
  exact fun i l => (q i l).1.2.2.2.2.1

omit test in
theorem row (p : (W X.startCut).take x) (load : Load R H x z f) : R5WKeys.Row R decoder H x z := by
  obtain ⟨val,j,s,eq,ls,att,lines⟩ := X.layer_of v p load
  obtain ⟨u,v₀,_,a,b⟩ := R5WCrossStep.Valid.walk R val
  rw [eq] at v₀
  have ok := R5ZHZYCover.cert R _ (X.src.marked j).1
  have t := R5WKeys.walk_at R ok v₀
  rw [← a,← b] at t
  have w := ok.2.2 _ t.1 _ t.2.1 t _ val.2.1
  have l (i) (e : R.S i < len R (head R z)) :=
    (w i (((R5WBlocks.lt_next R).mpr le_rfl).trans e)).2 e
  refine ⟨?_,fun i _ e => le_of_not_gt (fun r => l i e (.inl r)),fun i _ e q r => l i e (.inr ⟨q.symm,r⟩)⟩
  intro i lo hi
  have lt : phys R z < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ val.2.1
  have layer := (((X.src.inspect j).layer ls).2 _ lt (base_le R _ _)).1
  have atZ : get R s (phys R z) = head R z := att.2.2 _ val.2.1
  obtain ⟨k,kl,h,_,_,reg,_⟩ := layer.2.2 i (by rw [atZ];exact hi)
  rw [atZ] at h reg
  have old : Prior R s (phys R z) (phys R z) k := by
    apply reg
    by_cases t : R.right (get R (head R z) R.zero) = R.zero
    · rw [R5WFreeze.start,if_pos t] at lo;exact .inl ((R5WBlocks.next R).mp lo)
    exact .inr t
  obtain ⟨b,e⟩ := X.earlierSlot v (Plan.present v.run p) load lines
    ((X.src.simple j).simple ls lt) layer.2.1 kl le_rfl old
  exact ⟨k,b,h,e⟩


theorem columns : X.Columns W :=
  ⟨fun _ p => X.old_price v test p,fun _ p _ _ l => X.row v p l⟩
end Input
end
end R5ZHZYScan

namespace R5ZHZYScan.Input
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WDescent R5WInternal R5WPool R5WFreeze R5WBranches R5ZHZYCover
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m b : ℕ} {d : Num V → Num V} {u : Num V → Old V}
  (X : Input H R d u m b) {W : X.E → Row H} (v : X.Done W)
include v

theorem covered {x} (pick : (W X.startCut).take x) : R5WRebase.Covered R d (address R H x) := by
  obtain ⟨z,f,l,_⟩ := X.loaded v x pick
  obtain ⟨i,p,e,h⟩ := X.anchor v pick l
  obtain ⟨⟨a,t,o⟩,root⟩ := R5WTerminal.rooted X.src X.mem e
  have eq := h.2.2.1.symm.trans t
  obtain ⟨s,r,w⟩ := R5WCrossStep.visible R (eq.symm ▸ X.src.inspect a) h.2.1
  have ok := (X.src.marked a).2.1
  have z' := R5WBranches.root R ok (X.src.inspect a) t o
  have small : R.zero < d a := ((R5WBlocks.zero_le R _).trans_lt z'.closed.1).trans_le
    ((ok.1 _ z'.bound).1.trans z'.bound)
  rw [address_eq R l]
  exact ⟨h.2.1.2.1,a,small.ne',s,eq ▸ r,w.1⟩
end R5ZHZYScan.Input

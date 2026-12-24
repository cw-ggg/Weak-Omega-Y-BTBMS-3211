import R5WTerminalAnchor
import R5WCrossStepSource
import R5WCrossStepStack
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WCrossStep
open R5WTerminal
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WChanges (Live present)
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
open R5WHistory (Reaches Prior Inspect Readable Simple OnceEdge once Prior old_iff FirstEdge)
include m first run src pool

theorem prior (live : Live F g x) (l : Load R H x z f) {s T : Num V}
    (row : ∀ p, p = z ∨ Below R p z → get R s (phys R p) = head R p)
    (simple : Simple R s T) (ok : R5WHistory.Correct R (once R s T) T)
    (it0 : i < T) (lt : phys R z ≤ T) (p : Prior R s T (phys R z) i) : Has R H x i := by
  let J := fun r => let u := phys R (R5WFreeze.address R H r)
                    (u ≤ T ∧ Prior R s T u i) ∧ ¬Has R H r i
  have low : Def V {old} J := by
    have has : Def V {old} (fun r => Has R H r i) := by
      refine exOrd ?_
      intro Y Δ π k b h
      exact slot_def R names (x := π) (i := fun _ => i) (k.term (.inl rfl)) (Term.const _) h
    refine Def.and ?_ has.neg
    refine (column_read R names phys_pr).bind (numbers H) (S := fun v => v.2 ≤ T ∧ Prior R s T v.2 i) ?_
    have a := Raw.PR.id.left
    have b := Raw.PR.id.right
    have u := (a.left.left.lt b).neg.and (R5WHistory.prior_pr a.right a.left.left b a.left.right)
    have q := R5WFreeze.test_def R names u (z := fun _ => R.pair (R.pair T i) s) (y := Prod.snd)
      (Γ := up {old (V := V)} nat) (Term.const _) (Term.snd _ _)
    simpa only [R.left_pair,R.right_pair,not_lt] using q
  let A := fun y => R5WFreeze.address R H y = z ∨ Below R (R5WFreeze.address R H y) z
  have read : Def V {old} A := by
    refine (address_read R names).bind (numbers H) (S := fun y => y.2 = z ∨ Below R y.2 z) ?_
    have e := R5WFreeze.test_def R names ((Raw.PR.id.left.eq Raw.PR.id.right).or below_pr)
      (z := Prod.snd) (y := fun _ => z) (Γ := up {old (V := V)} nat) (Term.snd _ _) (Term.const _)
    simpa only [R.left_pair,R.right_pair] using e
  by_contra fail
  obtain ⟨y,w,_,ly,load,⟨eq,⟨u,path⟩,miss⟩,min⟩ := shortest R live l (read.and low) (by
    unfold J A;rw [address_eq R l];exact ⟨.inl rfl,⟨lt,p⟩,fail⟩)
  unfold A at eq
  rw [address_eq R load] at u path eq
  obtain ⟨k,klt,krep,sub⟩ := path
  have edge := (simple.once u k).mp krep
  rw [rep_iff,row w eq] at edge
  obtain ⟨a,r,reg,p,q,st,c⟩ := readLive m first ly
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
  · obtain ⟨_,b,e⟩ := reg.1.resolve_right (fun n => lt_irrefl _ n.1)
    obtain ⟨⟨n,e',_⟩,root⟩ := rooted src pool e
    obtain ⟨_,_,rep',_⟩ := ((ok _ (klt.trans_le u) _ it0).mp sub).resolve_left lower.ne'
    rw [simple.once (klt.trans_le u).le,rep_iff,row p (.inr align)] at rep'
    exact none_of_closed R (src.marked n).2.1.1 (root.bound.trans_eq e') root.closed _ rep'
  apply min r p t (present run ((origin R names ad).chosen F run pos reg).1) ll _ klt
  unfold J A;rw [address_eq R ll]
  refine ⟨.inr align,⟨(klt.trans_le u).le,((ok _ (klt.trans_le u) _ it0).mp sub).resolve_left lower.ne'⟩,?_⟩
  rintro ⟨b,v'⟩; exact miss ⟨_,(inherit_slots R ll st).mpr (.inl v')⟩


omit src pool in
theorem anchor (pick : F.picked (view V g) F.first x) (l : Load R H x z f) :
    ∃ i p, u i = numeral H p ∧ Below R p z := by
  let J := fun x => ∃ i p, u i = numeral H p ∧ Below R p (R5WFreeze.address R H x)
  have small : Def V {old} J := by
    obtain ⟨q,rep⟩ := ad
    refine exN H ?_
    intro Y Δ π n i t
    refine exN H ?_
    intro Z Θ ρ w p b
    have e := at_def H (g := fun _ => q) (j := i ∘ ρ) (r := numeral H ∘ p)
      (Term.const _) (w.term t) b
    refine (e.congr (fun _ => rep.2 _ _)).and ?_
    have read := (address_read R names).comp (π ∘ ρ) (by rintro _ rfl; exact (n.trans w).term (.inl rfl))
    refine read.bind (numbers H) (S := fun v => Below R (p v.1) v.2) ?_
    have h := R5WFreeze.test_def R names below_pr (z := p ∘ Prod.fst) (y := Prod.snd)
      (b.fst nat) (Term.snd _ _)
    simpa only [comp_apply,R.left_pair,R.right_pair] using h
  rw [← address_eq R l]
  refine ascend m first run small ?_ ?_ pick
  · rintro p q st ⟨i,h⟩ _
    exact ⟨i,p,h,by rw [address_eq R (zero_load R st)];exact st.1⟩
  rintro b s p q h _ _ a st _ ⟨i,t,c,w⟩
  rw [address_eq R a] at w
  exact ⟨i,t,c,by rw [address_eq R (push_load R a st)];exact Below.trans R w st.1⟩

theorem layer_of (pick : F.picked (view V g) F.first x) (l : Load R H x z f) :
    Valid R z ∧ ∃ a s, R.left z = d a ∧ R5WHistory.Listed R (d a) (R5WBranches.base R z) s ∧
      R5WHistory.Attached R s (R5WBranches.base R z) (word R z) s ∧
      ∀ p, p = z ∨ Below R p z → get R s (phys R p) = head R p := by
  obtain ⟨i,p,e,h⟩ := anchor m first run pick l
  obtain ⟨⟨a,t,_⟩,_⟩ := rooted src pool e
  have eq := h.2.2.1.symm.trans t
  obtain ⟨s,r,w⟩ := visible R (eq.symm ▸ src.inspect a) h.2.1
  exact ⟨h.2.1,a,s,eq,eq ▸ r,w⟩

/-- 在走到母的同一可见栈中检验其早引用，再把子栈限制到这段栈。 -/
theorem old_slot (pick : F.picked (view V g) F.first x) (l : Load R H x z f)
    (hk : i < len R (head R z)) (hj : j < len R (height R z i))
    (e : Reply R (get R (height R z i) j) w) (lt : w < phys R z) : Has R H x w := by
  obtain ⟨val,a,s,_,ls,att,rows⟩ := layer_of m first run src pool pick l
  have bound : phys R z < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ val.2.1
  have row := rows z (.inl rfl)
  have inspect := src.inspect a
  have read := src.simple a
  obtain ⟨t,ls',at'⟩ := inspect.child ls bound (base_le R _ _) (k := i) (by rw [row];exact hk)
  rw [row] at at'
  let r := add R (R.S (phys R z)) j
  have high : r < len R t := by rw [at'.1];exact R5WBlocks.shift_strict R _ hj
  have lo : R.S (phys R z) ≤ r := base_le R _ _
  have loc : get R t r = get R (height R z i) j := at'.2.2 _ hj
  have par : ∃ q, R5WHistory.Parent R (get R t r) q w := by
    rw [loc];exact e.elim (fun h => ⟨_,h.2⟩) (fun h => ⟨_,h.2⟩)
  obtain ⟨q,h⟩ := par
  obtain ⟨_,law⟩ := inspect.laws read ls' high lo h.1
  obtain rfl := first_eq R law.parent h
  have early := (R5WBlocks.next R).mp lo
  have old := law.support _ early (inspect.owner read ls' high lo) lt
  have simple := read.simple ls' high
  have ok := ((inspect.layer ls').2 _ high lo).1
  refine prior m first run src pool (present run pick) l ?_ simple ok.2.1 (lt.trans early) early.le
    ((old_iff simple ok early.le (lt.trans early)).mpr old)
  intro b left
  have le : phys R b ≤ phys R z := left.elim (fun e => e ▸ le_rfl) (fun d => (Below.lt R d).le)
  exact (at'.2.1 _ ((R5WBlocks.lt_next R).mpr le)).trans (rows b left)
end
end R5WCrossStep

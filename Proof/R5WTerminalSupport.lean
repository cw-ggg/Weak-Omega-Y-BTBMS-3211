import R5WTerminalAnchor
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
open R5WHistory (Reaches Prior Inspect Readable Simple OnceEdge once Prior old_iff FirstEdge)
include m first run src pool

theorem prior (live : Live F g x) (l : Load R H x z f) {s T : Num V}
    (line : ∀ j, j < len R (word R z) → get R s (add R (R5WBranches.base R z) j) = get R (word R z) j)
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
  by_contra fail
  obtain ⟨y,w,_,ly,load,eq,⟨⟨u,path⟩,miss⟩,min⟩ := shortest R live l low (by
    unfold J;rw [address_eq R l];exact ⟨⟨lt,p⟩,fail⟩)
  rw [address_eq R load] at u path
  obtain ⟨k,klt,krep,sub⟩ := path
  have edge := (simple.once u k).mp krep
  have row (p : Num V) (a : R5WChanges.same R p z) (b : col R p < len R (word R p)) :
      get R s (phys R p) = head R p := by
    change get R s (add R (R5WBranches.base R p) (col R p)) = get R (word R p) (col R p)
    rw [a.1,a.2];exact line _ (a.1 ▸ b)
  rw [rep_iff,row w eq (R5WChanges.layer_of m first run src pool ly load).1] at edge
  obtain ⟨a,r,reg,p,q,st,c⟩ := readLive m first ly
  have qw : q = w := by
    rcases c with ⟨_,_,rfl⟩|⟨_,_,h,rfl⟩
    · exact (Load.unique R (zero_load R st) load).1
    exact (Load.unique R (push_load R h st) load).1
  subst q
  obtain rfl : k = phys R p := reply_unique R edge st.2.2.2.2
  have ik := R5WChanges.bound ok (klt.trans_le u) it0 sub
  have lower : i < phys R p := by
    refine ik.lt_of_ne ?_
    intro h; apply miss;rw [h];refine ⟨a,?_⟩
    rcases c with ⟨rfl,_,rfl⟩|⟨_,_,ll,rfl⟩
    · exact (Load.slot R (zero_load R st)).mpr (one_entry.mpr ⟨rfl,rfl⟩)
    exact (inherit_slots R ll st).mpr (.inr ⟨rfl,rfl⟩)
  have align := earlier_head st eq
  rcases c with ⟨rfl,rfl,_⟩|⟨pos,t,ll,rfl⟩
  · obtain ⟨_,b,e⟩ := reg.1.resolve_right (fun n => lt_irrefl _ n.1)
    obtain ⟨⟨n,e',_⟩,root⟩ := rooted src pool e
    obtain ⟨_,_,rep',_⟩ := ((ok _ (klt.trans_le u) _ it0).mp sub).resolve_left lower.ne'
    rw [simple.once (klt.trans_le u).le,rep_iff,row p align root.closed.1] at rep'
    exact none_of_closed R (src.marked n).2.1.1 (root.bound.trans_eq e') root.closed _ rep'
  apply min r p t (present run ((origin R names ad).chosen F run pos reg).1) ll align _ klt
  unfold J;rw [address_eq R ll]
  refine ⟨⟨(klt.trans_le u).le,((ok _ (klt.trans_le u) _ it0).mp sub).resolve_left lower.ne'⟩,?_⟩
  rintro ⟨b,v'⟩; exact miss ⟨_,(inherit_slots R ll st).mpr (.inl v')⟩

theorem outcomes (pick : F.picked (view V g) F.first x) (l : Load R H x z f) (dj : Direct R z j) :
    (R5WBlocks.Closed R (word R z) j ∧ ∀ q, ¬Reply R (get R (word R z) j) q) ∨
    (¬R5WBlocks.Closed R (word R z) j ∧ ∃ i, Reply R (get R (word R z) j) i ∧
      (i = phys R z ∨ Has R H x i)) := by
  have live := present run pick
  obtain ⟨a,p,e,w⟩ := anchor m first run src pool pick l
  obtain ⟨⟨n,eq,_⟩,root⟩ := rooted src pool e
  have same := anchor_same w root
  have seen := root.listed
  rw [eq,same.1,same.2] at seen
  have bound := same.1.symm.le.trans (root.bound.trans_eq eq)
  have arr := (src.marked n).2.1.1
  by_cases c : R5WBlocks.Closed R (word R z) j
  · exact .inl ⟨c,none_of_closed R arr bound c⟩
  right;refine ⟨c,?_⟩
  by_cases bare' : R.right (get R (get R (word R z) j) R.zero) = R.zero
  case neg => exact ⟨_,.inr ⟨bare',dj.2.2⟩,.inl rfl⟩
  have pos : R.zero < R.one := (R5WBlocks.lt_next R).mpr le_rfl
  have next : R.one < len R (get R (word R z) j) := by
    refine ((R5WBlocks.next R).mpr dj.2.2.1).lt_of_ne ?_
    intro e; exact c ⟨dj.2.1,.inr ⟨e.symm,(bare R arr bound dj.2.1 dj.2.2.1).mpr bare'⟩⟩
  obtain ⟨s,ls,len',_,line⟩ := seen
  let T := add R (R5WBranches.base R z) j
  have lt : T < len R s := by rw [len']; exact R5WBlocks.shift_strict R _ dj.2.1
  have atT : get R s T = get R (word R z) j := line _ dj.2.1
  have tm : phys R z < T := R5WBlocks.shift_strict R _ dj.1
  have edge : FirstEdge R s T (phys R z) := by rw [FirstEdge,atT];exact dj.2.2
  obtain ⟨p,w⟩ := (src.inspect n).laws (src.simple n) ls lt (base_le R _ _) (k := R.one) (by rw [atT];exact next)
  have pm : p ≤ phys R z := by
    obtain ⟨q,_,path,e|⟨i,_,idx,h⟩⟩ := w.cut
    · exact (pos.ne' e.1).elim
    obtain rfl : R.zero = i := R.succ_injective idx
    exact (via_le R path).trans_eq (first_eq R h edge)
  refine ⟨p,.inl ⟨bare',by rw [← atT];exact w.parent⟩,?_⟩
  rcases pm.eq_or_lt with h|h
  · exact .inl h
  have old := w.support _ tm ⟨_,tm,edge,fun _ _ b _ => b⟩ h
  have simple := (src.simple n).simple ls lt
  have row := (((src.inspect n).layer ls).2 _ lt (base_le R _ _)).1
  exact .inr (prior m first run src pool live l line simple row.2.1 w.lower tm.le
    ((old_iff simple row tm.le w.lower).mpr old))
end
end R5WTerminal

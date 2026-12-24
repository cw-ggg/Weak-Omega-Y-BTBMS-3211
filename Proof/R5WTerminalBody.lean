import R5WTerminalEqual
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
variable {L : Type} [LinearOrder L] {key : Old V → L} {p p' : Ranking H} {e : R5WChart.Event P} {q : Old V}
  (cmp : Compares H R A d key) (price : Priced H R p) (cost : F.p = rank R names p')
  (keep : F.kept (view V g) a e) (issue : Issued H a q)

omit [LinearOrder (Num V)] [Zero (Num V)] in
include run keep issue in
theorem receive (h : Mother H q x) : F.mother (view V g) F.first a x :=
  R5WChanges.enrolled run (R5WChanges.retained run keep (F.bottom e)) ⟨q,issue,h⟩

include m first run src pool keep issue cmp price in
theorem paid (h : Mother H q x) (hj : j < lenAt R H x) :
    let T := F.actual (view V g) F.first
    let y := kid R H a x j
    let w := R5WBranches.index R (R5WFreeze.address R H x) j
    (T.name y = ⊥ ∧ y = numeral H w ∧ InPool R d w ∧
      ∃ i, key y < key (u i) ∧ p.size y < p.size (u i)) ∨
      (Reused R F g x y w ∧ Direct R (R5WFreeze.address R H x) (col R w) ∧ R.right (get R (head R w) R.zero) = R.zero) ∨ (T.name y = ↑a ∧ New R H a x y) := by
  have v := receive run keep issue h
  have pos := ((F.request run _ _).mp keep).1
  have sight := point m first run src pool a v pos hj
  obtain ⟨z,f,l⟩ := loaded m first (present run v.1)
  unfold lenAt at hj; rw [address_eq R l] at hj sight ⊢
  intro T y w
  rcases (classify m first run src pool a v.1 l hj).2 with ⟨c,y',_⟩|⟨_,⟨st,eq⟩|⟨bare,old⟩⟩
  · obtain ⟨ip,i,lt,sm⟩ := pay_closed m first run src pool cmp price v.1 l (direct R hj) c
    refine .inl ⟨sight.1.shut.mp ?_,y',ip,i,by rw [show y = _ from y'];exact lt,by rw [show y = _ from y'];exact sm⟩
    rw [sight.2.1,R5WRebase.atKid,address_eq R l]
    simp only [R5WRebase.childSite,R5WMixedRows.entry,R5WMixed.Shut,layer,site,R.left_pair,R.right_pair];exact c
  · exact .inr (.inr ⟨signed m first _ x y ⟨_,_,st,.inr ⟨pos,_,l,eq.symm⟩⟩,_,_,_,l,st,eq⟩)
  have dj := direct R hj
  have eq := (moved m first run src pool v.1 l dj.2.1).1
  refine .inr (.inl ⟨old,?_,bare⟩)
  rw [col,eq,site,R.right_pair];exact dj

abbrev First (F : Setup C H n K (O H)) (g : U) := F.actual (view V g) F.first

def OldPrice (R : RawModel (Tests V)) (F : Setup C H n K (O H)) (g : U) :=
  ∀ b t y r z w p h x v f, F.picked (view V g) F.first x → Load R H x v f → Chain H x t →
    Direct R v (col R w) → R.right (get R (head R w) R.zero) = R.zero → F.picked (view V g) F.first t → Load R H t z h →
    Step R p z → Step R p w → col R z < col R w → Child R H b r t → Child R H b r y →
    CopyAt H t (numeral H w) y → Live F g y → (First F g).key y < (First F g).key t

variable (cheap : OldPrice R F g)
  (law : R5WRebase.Laws R A d) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
  (localKey : R5WFreeze.Safe.LocalKey H keys) (cut : Bare.Endpoint.Local.Calc H {old} (B.cut F.first))

include m first run src pool keep issue cmp price cost cheap law fall localKey cut

theorem body (read : R5WRebase.Reads R A (R5WFreeze.address R H) (Mother H q)
    (fun r j => R5WRead.letter (First F g) (R5WBlocks.pool R d H key p) (First F g).name
      (markHigh R H) (kid R H a r j)) (F.actual (view V g) e).key)
    (best : let Z := R5WBlocks.pool R d H key p; letI := numOrder H; letI := numBot (H := H) F.h
      Best Z F.D p.rank () u)
    (selected : letI := numOrder H; letI := numBot (H := H) F.h
      ∀ t, F.picked (view V g) F.first t → (First F g).selected F.D t) :
    let Z := R5WBlocks.pool R d H key p
    letI := numOrder H
    letI := numBot (H := H) F.h
    Nonempty (R5WRead.Body F.D (First F g) (F.actual (view V g) e) Z
      F.slots a (Mother H q)) := by
  have actual := fun {x} (h : Mother H q x) => receive run keep issue h
  have load (r) (h : Mother H q r) := loaded m first (present run (actual h).1)
  have unique (r) (h : Mother H q r) (j) (l : j < lenAt R H r) : ∃! x, Output R H a r j x := by
    obtain ⟨_,_,v⟩ := load r h
    unfold lenAt at l;rw [address_eq R v] at l
    exact (classify m first run src pool a (actual h).1 v l).1
  obtain ⟨rows⟩ := array R names load unique
  obtain ⟨test⟩ := equal_rule m A localKey cut
  have real := fun x (h : Mother H q x) => R5WRebase.retained m first run src pool fall keep issue h
  have paid' := fun x (h : Mother H q x) j (l : j < lenAt R H x) => paid m first run src pool cmp price keep issue h l
  have isClosed (x) (h : Mother H q x) (j) (l : j < lenAt R H x) (eq : (First F g).name (kid R H a x j) = ⊥) :
      ∃ z, kid R H a x j = numeral H z ∧ InPool R d z := by
    rcases paid' x h j l with ⟨_,k,t,_⟩|⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,s⟩,_⟩|⟨s,_⟩
    · exact ⟨_,k,t⟩
    · exact (WithBot.bot_ne_coe (eq.symm.trans s)).elim
    exact (WithBot.bot_ne_coe (eq.symm.trans s)).elim
  have ord (i j : Num V) : (letI := numOrder H;i < j) ↔ i < j :=
    (num_lt names i j).symm.trans (Iff.of_eq (congrFun (congrFun R.less i) j))
  intro Z
  let lens := lenAt R H
  let children := kid R H a
  let flags := markHigh R H
  let direct := New R H a
  have comp := fun {x y} => equal_key (p := p) (x := x) (y := y) cmp (First F g)
  have weak := fun r (hr : Mother H q r) i j (l : i ≤ j) (h : j < lens r) => read.weak R law real hr l h
  have diff := fun r s (hr : Mother H q r) (hs : Mother H q s) l => read.firstDiff R law real hr hs l
  have payment := fun {t z f i w y} => pay_size (t := t) (z := z) (f := f) (i := i) (w := w) (y := y) m cost
  have en (q) (v : Issued H a q) (h : Graph.OnDomain (part V) q (NatPlus.wObj H)) (i r) (p : At H q i r) (x) (l : direct r x) : Live F g x ∧ (F.raw F.first).name x = ↑a := by
    obtain ⟨_,_,_,b,w,rfl⟩ := l
    have result := enroll m first run (R5WChanges.retained run keep (F.bottom e)) v h (i := i) p b w
    exact And.intro result.1 result.2.1
  have loadedAt (r) (h : Mother H q r) : ∃ f, Load R H r (R5WFreeze.address R H r) f := by
    obtain ⟨_,_,l⟩ := load r h; rw [address_eq R l]; exact ⟨_,l⟩
  have members := fun r j (t : InPool R d (R5WBranches.index R (R5WFreeze.address R H r) j)) => (inPool_iff H R d _).mp t
  have cell := rows.cell
  have dom := rows.dom
  let row := rows.row
  let testRow := rows.test
  let testRule := rows.form
  have lookup := rows.read
  have leOrd (i j : Num V) : (letI := numOrder H;i ≤ j) → i ≤ j := fun le => le_of_not_gt fun l => @not_lt_of_ge _ (numOrder H).toPreorder _ _ le ((ord _ _).mpr l)
  have slots := m.slots
  let position := phys R
  letI := numOrder H
  letI := numBot (H := H) F.h
  refine ⟨⟨row,lens,children,(First F g).name,flags,direct,
    name_low (F.table g) F.first,dom,fun r hr j hj => cell r hr j ((ord _ _).mp hj),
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
    · exact .inl ⟨tag,by unfold children;rw [k]; exact members _ _ t,u i,best.selected p.sizeFirst i,lt,sm⟩
    · obtain ⟨⟨b,t,z,h,v,path,chosen,l,st,lt,slot,step,r',cp,cy,copy,tag,live,name⟩,dj,bare⟩ := reuse
      refine .inr (.inl ⟨position v,b,t,?_,name,live,name,selected t chosen,tag,
        cheap b t _ r' z _ v h r _ _ (actual hr).1 (loadedAt r hr).choose_spec path dj bare chosen l st step lt cp cy copy live,payment l st lt step copy⟩)
      rw [slots];exact slot
    exact .inr (.inr fresh)
  exact fun q v h i r p _ x l => en q v h i r p x l
end
end R5WTerminal

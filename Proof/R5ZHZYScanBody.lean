import R5ZHZYScanLink
import R5ZHZYScanLimit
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
variable (X : Input H R d u m b) {W : X.E → Row H}
open R5WTerminal (MatchKey Form local_form high_form beats_form High equal_key array lenAt kid markHigh)

open R5WRegister
theorem localFirst : Bare.Endpoint.Local.Calc H {old} (X.cursor X.startCut) := by
  apply Safe.locate
  have bound : Bare.Endpoint.Local.Def H (up {old} nat)
      (fun z : Old V × Num V => smallLt H z.2 (num H 1)) :=
    Bare.Endpoint.Local.Def.mem (Bare.Endpoint.Local.Term.snd H _ _)
      (Bare.Endpoint.Local.Term.const H (.old (numeral H (num H 1)).property))
  apply ((Safe.below (Safe.clear_read R X.names)).and bound).congr
  intro z
  have e := X.layout.first_cut X.rising z.1
  letI := numOrder H
  unfold smallLt
  exact lt_min_iff.symm.trans (iff_of_eq (congrArg (fun i => z.2 < i) e.symm))
theorem firstTest  :
    let T := X.T W X.startCut
    Bare.Endpoint.Local.Def H (up {old} old) (fun z => T.name z.1 = T.name z.2 ∧
      (T.name z.1 = ⊥ ∨ T.key z.1 = T.key z.2)) := by
  have n := R5WArrivals.equal R X.names X.localFirst
  have t : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
  have b := R5WFreeze.Safe.key (R5WKeys.localKey X.names X.read) X.localFirst
  have a := b.comp (fun z : Old V × Old V => (z.2,z.1)) (Δ := up {old (V := V)} old) (by
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact t.fst _
    obtain rfl : j = old := hj;exact Bare.Endpoint.Local.Term.snd H _ _)
  exact n.and (((R5WFreeze.Safe.name R X.names X.localFirst ⊥).fst old).or ((b.neg.and a.neg).congr fun _ =>
    ⟨fun v => le_antisymm (not_lt.mp v.1) (not_lt.mp v.2),fun v => ⟨v.symm.not_lt,v.not_lt⟩⟩))


theorem equal_rule  :
    Nonempty (R5WRead.Rule V (MatchKey R decoder (X.T W X.startCut))) := by
  apply Form.rule H
  let Δ := ({Prod.fst,Prod.snd} : Set (Old V × Old V → Old V))
  have t : Term Δ Prod.fst := .inl (.inl rfl)
  have s : Term Δ Prod.snd := .inl (.inr rfl)
  have bot : Form V Δ (fun z => (X.T W X.startCut).name z.1 = ⊥) := by
    apply local_form (H := H) (P := fun x _ => (X.T W X.startCut).name x = ⊥)
    exact (R5WFreeze.Safe.name R X.names X.localFirst ⊥).fst old
  have test := local_form (H := H) (P := fun x y => (X.T W X.startCut).name x = (X.T W X.startCut).name y ∧
    ((X.T W X.startCut).name x = ⊥ ∨ (X.T W X.startCut).key x = (X.T W X.startCut).key y)) (X.firstTest)
  exact (test.and ((high_form (R := R) (names := X.names) t).iff (high_form (names := X.names) s))).and
    (bot.imp ((beats_form (R := R) (A := decoder) (names := X.names) t s).neg.and (beats_form (names := X.names) s t).neg))


variable (key : Old V → I) (r : Ranking H)

abbrev Z := R5WBlocks.pool R d H key r

structure Exit (W : X.E → Row H) (a : O H) (g : Old V) : Prop where
  unique : ∀ x, Mother H g x → ∀ j, j < lenAt R H x → ∃! y, R5WTerminal.Output R H a x j y
  reads : let F := X.T W X.startCut
    R5WRebase.Reads R decoder (address R H) (Mother H g)
      (fun x j => R5WRead.letter F (Z key r (R := R) (d := d)) F.name (markHigh R H) (kid R H a x j))
      (fun x => X.k.value x (R5WKeys.lengthAt R H x))
  pay : ∀ x, Mother H g x → ∀ j, j < lenAt R H x →
    let y := kid R H a x j
    let F := X.T W X.startCut
    let C := Z key r (R := R) (d := d)
    (F.name y = ⊥ ∧ ∃ w, y = numeral H w ∧ InPool R d w ∧
      ∃ i, C.key y < C.key (u i) ∧ C.size y < C.size (u i)) ∨
    (∃ i b z, Slot R H x i b ∧ F.name y = ↑b ∧ F.member y ∧ (W X.startCut).take z ∧
      F.name z = ↑b ∧ F.key y < F.key z ∧ F.size y < F.size z) ∨
    (F.name y = ↑a ∧ R5WReselectBody.Fresh R H a x y)

variable {key r} (v : X.Done W)

theorem sizes (e) (x y) (_ : (X.T W e).member x) (_ : (X.T W e).member y)
    (_ : (X.T W e).name x = (X.T W e).name y) (le : X.cost.rank x ≤ X.cost.rank y) :
    (X.T W e).size x ≤ (X.T W e).size y := X.cost.sizeFirst x y le

include v in
theorem body (cmp : Compares H R decoder d key) (law : R5WRebase.Laws R decoder d)
    (trace : Choice.Trace (X.T W) X.cost R.toRaw X.h)
    {a : O H} {q : Old V} (keep : (W X.terminal).keep a) (issue : Issued H a q)
    (out : X.Exit key r W a q) :
    let P := X.plan
    let C := Z key r (R := R) (d := d)
    let F := X.T W X.startCut
    let L := X.T W X.terminal
    letI := numOrder H
    letI := numBot (H := H) P.h
    (∀ i, C.selected P.D (u i)) →
    Nonempty (R5WRead.Body P.D F L C P.slots a (Mother H q)) := by
  let F := X.T W X.startCut
  have table := v.visible.table (P := X.plan) X.data
  have kept := Plan.retained v.run keep (bottom _ _)
  have pos := ((Plan.request v.run _ _).mp kept).1
  have load (x) (m : Mother H q x) : ∃ z f, Load R H x z f := by
    obtain ⟨z,f,l,_⟩ := X.loaded v x (Plan.enrolled v.run kept ⟨_,issue,m⟩).1
    exact ⟨_,_,l⟩
  obtain ⟨rows⟩ := array R X.names load out.unique
  obtain ⟨test⟩ := X.equal_rule (W := W)
  have closed (x) (h : Mother H q x) j (l : j < lenAt R H x) (eq : F.name (kid R H a x j) = ⊥) :
      ∃ w, kid R H a x j = numeral H w ∧ InPool R d w := by
    rcases out.pay x h j l with ⟨_,w,k,t,_⟩|⟨_,_,_,_,s,_⟩|⟨s,_⟩
    · exact ⟨_,k,t⟩
    · exact (WithBot.bot_ne_coe (eq.symm.trans s)).elim
    exact (WithBot.bot_ne_coe (eq.symm.trans s)).elim
  have en (g) (i : Issued H a g) (dom : Graph.OnDomain (part V) g (NatPlus.wObj H))
      (n x) (p : At H g n x) (y) (f : R5WReselectBody.Fresh R H a x y) :
      F.member y ∧ F.name y = ↑a := by
    obtain ⟨z,t,w,l,s,rfl⟩ := f
    exact X.child W ⟨z,w,s,.inr ⟨pos,t,l,rfl⟩⟩ (.inr ⟨pos,g,i,dom,n,p⟩) (.inr kept)
  have real := fun x (h : Mother H q x) => X.covered v (Plan.enrolled v.run kept ⟨_,issue,h⟩).1
  have diff (x y) (hx : Mother H q x) (hy : Mother H q y)
      (h : (X.T W X.terminal).key y < (X.T W X.terminal).key x) := by
    change X.k.value y (X.cursor X.terminal y) < X.k.value x (X.cursor X.terminal x) at h
    rw [X.exhausted v (Plan.enrolled v.run keep ⟨_,issue,hy⟩).1,
      X.exhausted v (Plan.enrolled v.run keep ⟨_,issue,hx⟩).1] at h
    exact out.reads.firstDiff R law real hx hy h
  have ord (i j : Num V) : (letI := numOrder H;i < j) ↔ i < j :=
    (num_lt X.names i j).symm.trans (Iff.of_eq (congrFun (congrFun R.less i) j))
  have leOrd (i j : Num V) : (letI := numOrder H;i ≤ j) → i ≤ j := fun le => le_of_not_gt fun l =>
    @not_lt_of_ge _ (numOrder H).toPreorder _ _ le ((ord _ _).mpr l)
  have comp := fun {x y} => equal_key (p := r) (x := x) (y := y) cmp F
  have members := fun w => (inPool_iff H R d w).mp
  have select := Choice.picked X.names X.h table trace (X.sizes (W := W)) X.D X.adm
  let lens := lenAt R H
  let children := kid R H a
  let flags := markHigh R H
  let direct := R5WReselectBody.Fresh R H a
  have weak := fun x (hx : Mother H q x) i j (le : i ≤ j) (l : j < lenAt R H x) => out.reads.weak R law real hx le l
  have pay := out.pay
  let row := rows.row
  have dom := rows.dom
  have cell := rows.cell
  have rule := rows.form
  have lookup := rows.read
  let first := X.startCut
  have h := X.plan.h
  have pick := Plan.picked v.run
  letI := numOrder H
  letI := numBot (H := H) h
  intro _ _ _ _ selected
  refine ⟨⟨row,lens,children,F.name,flags,direct,
    name_low table first,dom,fun x hx j hj => cell x hx j ((ord _ _).mp hj),
    _,rule,lookup,_,test,?_,?_,?_,?_,?_⟩⟩
  · intro x y hx hy j h k
    exact comp (closed x hx j ((ord _ _).mp h)) (closed y hy j ((ord _ _).mp k))
  · intro x hx i j le hj
    exact weak x hx i j (leOrd _ _ le) ((ord _ _).mp hj)
  · intro x y hx hy l
    obtain ⟨i,t,u,b⟩ := diff x y hx hy l
    refine ⟨i,(ord _ _).mpr t,fun j h => ?_,fun h => b ((ord _ _).mp h)⟩
    obtain ⟨a,b,c⟩ := u j ((ord _ _).mp h)
    exact ⟨(ord _ _).mpr a,(ord _ _).mpr b,c⟩
  · intro x hx j hj
    rcases pay x hx j ((ord _ _).mp hj) with ⟨tag,w,k,t,i,lt,sm⟩|reuse|fresh
    · exact .inl ⟨tag,by unfold children;rw [k];exact members _ t,u i,selected i,lt,sm⟩
    · obtain ⟨i,b,t,slot,name,live,chosen,tag,lt,sm⟩ := reuse
      exact .inr (.inl ⟨i,b,t,slot,name,live,name,select _ _ _ ((pick _ _).mp chosen),tag,lt,sm⟩)
    exact .inr (.inr fresh)
  exact fun g i h n x p _ y l => en g i h n x p y l
end Input
end
end R5ZHZYScan

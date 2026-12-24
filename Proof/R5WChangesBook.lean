import R5WChangesSender
import R5WFreezeRows

/-! Recover a real historical record from any positive slot, using the
least physical end of a live matching prefix in the actual first table. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WChanges
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V)) {Γ : Set (Y → U)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r : Old V} {z w i j : Num V} {a b : O H}

abbrev same (z w : Num V) := word R z = word R w ∧ base R z = base R w

def Copy (H : HeadData V) (x y : Old V) (i : Num V) := ∀ j, j < i → ∀ a,
  Slot R H y j a ↔ Slot R H x j a

def Record (H : HeadData V) (x : Old V) (z i : Num V) (y : Old V) := ∃ w f,
  Load R H y w f ∧ same R w z ∧ phys R w = i ∧ Copy R H x y i

variable (names₀ : BareRun.Named H) {s : Y → Num V} {q : Y → Old V} {t : Y → Num V}
include names₀

theorem same_def (z : Num V) (d : Term Γ (nat ∘ s)) : Def V Γ (fun v => same R (s v) z) := by
  have a := loc_pr.comp Raw.PR.id.left
  have b := loc_pr.comp Raw.PR.id.right
  have h := R5WFreeze.test_def R names₀ ((a.left.left.eq b.left.left).and (a.left.right.eq b.left.right))
    d (y := fun _ => z) (Term.const _)
  simpa only [R.left_pair,R.right_pair] using h

theorem phys_def (d : Term Γ (nat ∘ s)) (l : Term Γ (nat ∘ t)) :
    Def V Γ (fun v => phys R (s v) = t v) := by
  have h := R5WFreeze.test_def R names₀ ((phys_pr.comp Raw.PR.id.left).eq Raw.PR.id.right) d l
  simpa only [R.left_pair,R.right_pair] using h

theorem copy_def (x : Old V) (p : Term Γ (old ∘ q)) (l : Term Γ (nat ∘ t)) :
    Def V Γ (fun v => Copy R H x (q v) (t v)) := by
  refine allNum H ?_
  intro Z Δ π m j d
  have lt := R5WFreeze.test_def R names₀ (Raw.PR.id.left.lt Raw.PR.id.right) (z := j) (y := t ∘ π) d (m.term l)
  simp only [R.left_pair,R.right_pair,comp_apply] at lt
  refine lt.imp (allOrd ?_)
  intro W Θ ρ o c e
  have f := (m.trans o).term p
  exact (slot_def R names₀ (x := q ∘ π ∘ ρ) (i := j ∘ ρ) f (o.term d) e).iff
    (slot_def R names₀ (x := fun _ => x) (i := j ∘ ρ) (Term.const _) (o.term d) e)

theorem record_def (x : Old V) (z : Num V) : Def V (up {nat} old) (fun v => Record R H x z v.1 v.2) := by
  have t : Term {nat} (nat (V := V)) := .inl rfl
  refine exN H ?_
  intro Z Δ π m w d
  refine exOld H ?_
  intro W Θ ρ o f e
  have a := (m.trans o).term (t.fst old)
  have b := (m.trans o).term (Term.snd {nat} (old (V := V)))
  exact (load_def R names₀ (x := Prod.snd ∘ π ∘ ρ) (z := w ∘ ρ) b (o.term d) e).and
    ((same_def R names₀ z (s := w ∘ ρ) (o.term d)).and
      ((phys_def R names₀ (s := w ∘ ρ) (t := Prod.fst ∘ π ∘ ρ) (o.term d) a).and
        (copy_def R names₀ x (q := Prod.snd ∘ π ∘ ρ) (t := Prod.fst ∘ π ∘ ρ) b a)))
omit names₀

variable {R}
theorem same_step (e : Step R z w) : same R z w := by
  have a := e.2.2.1
  unfold same word R5WBranches.base layer R5WPool.bottom
  simp only [a,site,R.left_pair,R.right_pair,word,R5WBranches.base,layer,R5WPool.bottom]; trivial

theorem earlier_head (e : Step R z w) (h : same R w i) : same R z i :=
  ⟨(same_step e).1.trans h.1,(same_step e).2.trans h.2⟩

def Live (F : Setup C H n K (O H)) (g : U) (x : Old V) := (F.actual (view V g) F.first).member x

theorem shortest (R : RawModel (Tests V)) (l : Live F g x) {f : Old V} (a : Load R H x z f)
    {J : Old V → Prop} (read : Def V {old} J) (init : J x) :
    ∃ y w h, Live F g y ∧ Load R H y w h ∧ same R w z ∧ J y ∧
      ∀ r v k, Live F g r → Load R H r v k → same R v z → J r → ¬phys R v < phys R w := by
  let Q := fun i => ∃ y w h, Live F g y ∧ Load R H y w h ∧ same R w z ∧ J y ∧ phys R w = i
  have d : Def V {nat} Q := by
    have t : Term {nat} (nat (V := V)) := .inl rfl
    refine exOld H ?_
    intro Z Δ π m y b
    refine exN H ?_
    intro W Θ ρ o w c
    refine exOld H ?_
    intro A Λ σ p h e
    have v := (o.trans p).term b
    have live : Def V Λ (fun r => Live F g (y (ρ (σ r)))) := by
      apply (F.table g).member.comp (fun r => (F.first,y (ρ (σ r))))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact v
      exact Term.const (j F.first)
    exact live.and ((load_def R F.names (x := y ∘ ρ ∘ σ) (z := w ∘ σ) v (p.term c) e).and
      ((same_def R F.names z (s := w ∘ σ) (p.term c)).and
        ((read.comp (y ∘ ρ ∘ σ) (by rintro _ rfl;exact v)).and
          (phys_def R F.names (s := w ∘ σ) (t := π ∘ ρ ∘ σ) (p.term c) ((m.trans (o.trans p)).term t)))))
  obtain ⟨_,⟨y,w,h,ly,wy,eq,jy,rfl⟩,min⟩ := leastNum H d ⟨_,x,z,f,l,a,⟨rfl,rfl⟩,init,rfl⟩
  refine ⟨_,_,_,ly,wy,eq,jy,fun r v k f1 f2 f3 f4 lt => ?_⟩
  rw [← congrFun (congrFun R.less _ ) _] at lt
  exact min _ ((num_lt F.names _ _).mp lt) ⟨_,_,_,f1,f2,f3,f4,rfl⟩

variable (matchF : Matches R names ad B keys F) (physical : R5WFreeze.Physical R B) (v : F.run g)
include matchF physical v

theorem locate (d : Live F g x) {f : Old V} (l : Load R H x z f) (a0 : Slot R H x i a) :
    (∀ j, j < i → ∀ b, Slot R H x j b → b < a) ∧
      (zero H < a → ∃ r, Record R H x z i r ∧ Ticket H a r) := by
  let J := fun y => Slot R H y i a ∧ Copy R H x y i
  have read : Def V {old} J := by
    have t : Term {old} (old (V := V)) := .inl rfl
    exact (slot_def R names (x := id) (i := fun _ => i) (a := fun _ => a) t (Term.const _) (Term.const _)).and
      (copy_def R names x (q := id) (t := fun _ => i) t (Term.const _))
  obtain ⟨y,w,h,ly,load,eq,⟨hit,cp⟩,min⟩ := shortest R d l read ⟨a0,fun _ _ _ => Iff.rfl⟩
  have mem := ((F.bottom_mem _ y).mp ly).1
  rw [matchF.table] at mem
  obtain ⟨b,r,_,child⟩ := mem
  have signedY := signed matchF physical _ _ _ child
  obtain ⟨s,hq,p,q,step,c⟩ := (pool_iff matchF physical g b y).mp ⟨ly,signedY⟩
  rcases c with ⟨rfl,_,rfl⟩|⟨pos,t,sl,rfl⟩
  · have one := one_entry.mp ((Load.slot R (zero_load R step)).mp hit)
    refine ⟨fun j lt b e => ?_,fun hi => (hi.ne' one.2).elim⟩
    exact (lt.ne ((one_entry.mp ((Load.slot R (zero_load R step)).mp ((cp _ lt _).mpr e))).1.trans one.1.symm)).elim
  have old := (origin R names ad).chosen F v pos hq
  have source := hq.1.resolve_left fun u => pos.ne' u.1
  obtain ⟨_,u,pay,_,k,entry⟩ := source
  have aligned := earlier_head step ((Load.unique R (push_load R sl step) load).1.symm ▸ eq)
  have prev (j) (e : j < phys R p) (c) : Slot R H s j c ↔
      Slot R H (pack H b s q (put H t (phys R p) b)) j c := by
    rw [inherit_slots R sl step,or_iff_left]; exact fun w => e.ne w.1
  rcases (inherit_slots R sl step).mp hit with inherited|⟨rfl,rfl⟩
  · have lt := (sl.1 _ _ ((Load.slot R sl).mp inherited)).1
    apply False.elim
    apply min _ _ _ (present v old.1) sl aligned
      ⟨inherited,fun j h b => (prev _ (h.trans lt) b).trans (cp j h b)⟩
    rw [← (Load.unique R (push_load R sl step) load).1]
    exact Step.lt R step
  have cp' : Copy R H x s (phys R p) := fun j h b => (prev _ h b).trans (cp j h b)
  refine ⟨fun j h b m => old.2.2 j b ?_,fun _ => ⟨s,⟨_,_,sl,aligned,rfl,cp'⟩,u,pay,k,entry⟩⟩
  rw [matchF.slots]; exact (cp' j h b).mpr m

variable {m : Nat} {A : R5WCode.Decoder m} {d : Num V → Num V}

theorem layer_of (src : R5WBranches.Source R A d) (w : ∀ j, R5WBlocks.member H R d (u j))
    (live : Live F g x) {f : Old V} (load : Load R H x z f) :
    col R z < len R (word R z) ∧ ∃ j, Seen R (d j) (R5WBranches.base R z) (word R z) := by
  have mem := ((F.bottom_mem _ x).mp live).1
  rw [matchF.table] at mem
  obtain ⟨_,_,_,child⟩ := mem
  obtain ⟨p,q,_,step,l,_⟩ := Child.read R child
  constructor
  · rw [← (Load.unique R l load).1,← (same_step step).1];exact step.2.1
  have t : Def V {old} (fun _ : Old V => True) := by
    have b : Term {old} (old (V := V)) := .inl rfl
    exact (Def.eq b b).congr fun _ => iff_of_true rfl trivial
  obtain ⟨y,s,_,ly,load',eq,_,min⟩ := shortest R live load t trivial
  have mem' := ((F.bottom_mem _ y).mp ly).1
  rw [matchF.table] at mem'
  obtain ⟨a,r,_,c⟩ := mem'
  obtain ⟨r,hq,p,q,st,ext⟩ := (pool_iff matchF physical g a y).mp ⟨ly,signed matchF physical _ _ _ c⟩
  rcases ext with ⟨rfl,rfl,rfl⟩|⟨pos,_,r0,rfl⟩
  · obtain ⟨_,i,e⟩ := hq.1.resolve_right fun h => (lt_irrefl _ h.1)
    have a := w i
    rw [e] at a
    have pool := (inPool_iff H R d p).mpr a
    have root := R5WBranches.Source.atRoot R src pool
    obtain ⟨j,f,_⟩ := pool
    have b := earlier_head st ((Load.unique R (zero_load R st) load').1.symm ▸ eq)
    refine ⟨j,?_⟩
    rw [← b.1,← b.2,← f]; exact root.listed
  have old := (origin R names ad).chosen F v pos hq
  have e := (Load.unique R (push_load R r0 st) load').1
  exact (min _ _ _ (present v old.1) r0 (earlier_head st (e.symm ▸ eq)) trivial
    (e ▸ Step.lt R st)).elim

omit matchF physical v
open Classical
variable (R)

def named (H : HeadData V) (x : Old V) (j : Num V) (a : O H) := ∃ i, j = R.S i ∧ Slot R H x i a

def lookup (H : HeadData V) (x : Old V) (j : Num V) : Label H :=
  if h : ∃ a, named R H x j a then ↑h.choose else ⊥

theorem here (h : Slot R H x i a) : lookup R H x (R.S i) = ↑a := by
  have e : ∃ b, named R H x (R.S i) b := ⟨_,_,rfl,h⟩
  rw [lookup,dif_pos e]
  obtain ⟨k,f,p⟩ := e.choose_spec
  obtain rfl := R.succ_injective f
  exact congrArg _ (single R p h)

theorem none : lookup R H x R.zero = ⊥ := by
  rw [lookup,dif_neg];rintro ⟨_,j,f,_⟩
  exact (R5WBlocks.zero_le R j).not_gt ((R5WBlocks.next R).mp f.ge)

def used (H : HeadData V) (x : Old V) (j : Num V) := j = R.zero ∨ ∃ a, named R H x j a

variable {R}

def book (live : Live F g x) {f : Old V} (l : Load R H x z f) : Ledger R H where
  rel := Record R H x z
  read := record_def R names _ _
  name := lookup R H x
  used := used R H x
  strict := by
    rintro i (rfl|⟨a,p,rfl,h⟩) j (rfl|⟨b,q,rfl,k⟩) lt
    · exact (lt_irrefl _ lt).elim
    · rw [none,here R k];exact WithBot.bot_lt_coe _
    · exact ((R5WBlocks.zero_le R _).not_gt lt).elim
    rw [here R h,here R k,WithBot.coe_lt_coe]
    exact (locate matchF physical v live l k).1 _ ((R5WBlocks.next R).mp ((R5WBlocks.lt_next R).mp lt)) _ h
  ticket := by
    rintro i b pos (zero|⟨a,j,eq,h⟩) name
    · rw [zero,none] at name; exact (WithBot.bot_ne_coe name).elim
    obtain rfl := R.succ_injective eq
    obtain rfl := WithBot.coe_eq_coe.mp ((here R h).symm.trans name)
    exact (locate matchF physical v live l h).2 pos
end
end R5WChanges

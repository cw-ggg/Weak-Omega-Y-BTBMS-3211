import R5WFreezeRead
import R5WMixedIssue
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WFreeze
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
open R5WChart (Event Scan)
variable {n : ℕ} {K : Type} [LinearOrder K] {P : R5WChart.Source H n X}
  {D : Five H (n+2)} {u : Num V → Old V} {p : Ranking H}

/-- Key depends on the record and the internal cursor. Its comparison graph
is required only in the old-object and numerical coordinates, before time coding. -/
structure Keys (V : ℕ → U → U → Prop) (K : Type) [LinearOrder K] where
  value : Old V → Num V → K
  less : Def V (up (up (up {old} nat) old) nat)
    (fun z => value z.1.1.1 z.1.1.2 < value z.1.2 z.2)

structure Physical (B : Scan P D) : Prop where
  first : ∀ x z g, Load R H x z g → ∀ j, Reply R (head R z) j → B.cut (R5WChart.first P) x = start R z

variable (names : BareRun.Named H) (adm : Admissible H u) (B : Scan P D) (k : Keys V K)

def raw (p : Ranking H) := (origin R names adm).raw
  (fun e x => label R H x (B.cut e x)) (fun e x => k.value x (B.cut e x)) (fun _ => p.size)

theorem data (p : Ranking H) : TableData (R5WChart.events P D) (raw R names adm B k p) := by
  let C := R5WChart.events P D
  have t : Term {C.code} C.code := .inl rfl
  apply Origin.data
  · refine (B.read.fst mark).bind (numbers H) (S := fun z => R5WChoose.tag
      (label R H z.1.1.2 z.2) = z.1.2) ?_
    exact label_def R names (u := fun z : ((Event P × Old V) × O H) × Num V => z.1.1.2) (t := Prod.snd) (d := fun z : ((Event P × Old V) × O H) × Num V => z.1.2)
      (((Term.snd _ _).fst _).fst _) (Term.snd _ _) ((Term.snd _ _).fst _)
  let Δ := up (up {C.code} (old (V := V))) (old (V := V))
  have r : Calc H Δ (fun z => B.cut z.1.1 z.2) := by
    apply B.read.comp (fun z : (Event P × Old V) × Old V => (z.1.1,z.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.snd _ _
    obtain rfl : j = C.code := hj
    exact (t.fst _).fst _
  refine (B.read.fst old).bind (numbers H) (S := fun z => k.value z.1.1.2 z.2 <
    k.value z.1.2 (B.cut z.1.1.1 z.1.2)) ?_
  refine (r.fst nat).bind (numbers H) (S := fun z => k.value z.1.1.1.2 z.1.2 <
    k.value z.1.1.2 z.2) ?_
  apply k.less.comp (fun z : (((Event P × Old V) × Old V) × Num V) × Num V => (((z.1.1.1.2,z.1.2),z.1.1.2),z.2))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩⟩,rfl⟩)
  · exact Term.snd _ _
  · exact ((Term.snd _ _).fst _).fst _
  · exact (Term.snd _ _).fst _
  obtain rfl : j = old := hj
  exact (((Term.snd _ _).fst _).fst _).fst _

section
variable {M : Thin.Model true (n+1) V} (names' : BareRun.Named M.toHeadData)
  (ad : Admissible M.toHeadData u) {F : R5WChart.Source M.toHeadData n X}
  (scan : Scan F (R5WChart.grid M))

def stage (p : Ranking M.toHeadData) : R5WModelReview.Stage M (Event F) K (O M.toHeadData) :=
  R5WChart.stage F (slots R names') (raw R names' ad scan k p) (data R names' ad scan k p) p
end

variable {C : Events V (Event P)} (S : Setup C H n K (O H))

structure Matches : Prop where
  first : S.first = R5WChart.first P
  slots : S.slots = R5WFreeze.slots R names
  table : S.raw = raw R names adm B k S.p

variable {R names adm B k S} {g : U}

theorem frozen (m : Matches R names adm B k S) (W : Bits V) : S.Frozen W := by
  intro e x _
  rw [m.table,m.slots]
  exact support R _ _

theorem size (m : Matches R names adm B k S) (W : Bits V) (e : Event P) (x y : Old V)
    (h : S.p.rank x ≤ S.p.rank y) : (S.actual W e).size x ≤ (S.actual W e).size y := by
  change (S.raw e).size x ≤ (S.raw e).size y
  rw [m.table]
  exact S.p.sizeFirst _ _ h

def cursors (m : Matches R names adm B k S) (W : Bits V) : Cursors H (S.actual W) := by
  apply B.cursors
  intro e t _ r _ eq
  change (S.raw e).name r = (S.raw t).name r ∧ (S.raw e).key r = (S.raw t).key r
  rw [m.table]
  exact ⟨congrArg (label R H r) eq,congrArg (k.value r) eq⟩

theorem spent (m : Matches R names adm B k S) (x : Old V)
    (endAt : ∀ z f, Load R H x z f → B.cut (R5WChart.last P) x = len R (head R z)) :
    (S.raw (R5WChart.last P)).name x = ⊥ := by
  rw [m.table]
  exact last_label R (k := B.cut (R5WChart.last P) x) endAt

theorem signed (m : Matches R names adm B k S) (h : Physical R B) (a : O H) (r x : Old V)
    (c : Child R H a r x) : (S.raw S.first).name x = ↑a := by
  rw [m.first,m.table]
  exact first_label R c (h.first x)

theorem pool_iff (m : Matches R names adm B k S) (h : Physical R B) (g : U) (a : O H) (x : Old V) :
    ((S.actual (view V g) S.first).member x ∧ (S.raw S.first).name x = ↑a) ↔
      ∃ r, (origin R names adm).request S g a r ∧ Child R H a r x :=
  (origin R names adm).pool S (by rw [m.table]; rfl) (signed m h) g a x

variable {a : O H} {r x q : Old V} {z y i : Num V}

theorem enroll (m : Matches R names adm B k S) (h : Physical R B) (v : S.run g)
    (keep : S.kept (view V g) a S.first) (t : Issued H a q)
    (dom : Graph.OnDomain (part V) q (NatPlus.wObj H)) (hit : At H q i r)
    {f : Old V} (l : Load R H r z f) (w : Step R z y) :
    let x := pack H a r y (put H f (phys R z) a)
    (S.actual (view V g) S.first).member x ∧ (S.raw S.first).name x = ↑a ∧
      ∀ j b, S.slots.atSlot x j b ↔ S.slots.atSlot r j b ∨ j = phys R z ∧ b = a := by
  have pos := ((S.request v _ _).mp keep).1
  have c : Child R H a r (pack H a r y (put H f (phys R z) a)) := ⟨_,_,w,.inr ⟨pos,_,l,rfl⟩⟩
  have b := (pool_iff m h g a _).mpr ⟨_,(origin R names adm).ad S keep v q t dom i r hit,c⟩
  refine ⟨b.1,b.2,?_⟩
  rw [m.slots]
  exact fun _ _ => inherit_slots R l w

theorem mother (m : Matches R names adm B k S) (h : Physical R B) (v : S.run g)
    (live : (S.actual (view V g) S.first).member x) (pos : zero H < a)
    (tag : (S.raw S.first).name x = ↑a) :
    ∃ r z y f, S.mother (view V g) S.first a r ∧ Load R H r z f ∧ Step R z y ∧
      pack H a r y (put H f (phys R z) a) = x ∧
      ∀ j b, S.slots.atSlot x j b ↔ S.slots.atSlot r j b ∨ j = phys R z ∧ b = a := by
  obtain ⟨r,o,z,y,w,c⟩ := (pool_iff m h g a x).mp ⟨live,tag⟩
  obtain ⟨_,f,l,rfl⟩ := c.resolve_left fun t => pos.ne' t.1
  refine ⟨_,_,_,_,(origin R names adm).chosen S v pos o,l,w,rfl,?_⟩
  rw [m.slots]
  exact fun _ _ => inherit_slots R l w

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem earlier (S : Setup C H n K (O H)) (v : S.run g) {e : Event P}
    (live : (S.actual (view V g) e).member x) : (S.actual (view V g) S.first).member x := by
  letI := numOrder H
  letI := numBot (H := H) S.h
  rcases (S.bottom e).eq_or_lt with t|l
  · exact t.symm ▸ live
  obtain ⟨d,c,rfl⟩ := S.picked_bad v ((S.inter v e ⟨⟨_,l⟩⟩ _).mp live S.first l)
  exact (c.2.1 ⊥).1

variable {m : ℕ} {A : R5WCode.Decoder m} {d : Num V → Num V}

theorem ticket (s : Source R A d) (w : ∀ i, R5WBlocks.member H R d (u i))
    (t : Ticket R H u x) : ∃ i, Child R H (zero H) (u i) x := by
  obtain ⟨i,z,j,e,l,b,p,rfl⟩ := t
  have a := w i
  rw [e] at a
  exact ⟨i,_,_,step_of_move R (s.atRoot R ((inPool_iff H R d z).mpr a)) l b p,.inl ⟨rfl,e,rfl⟩⟩

theorem of_zero (c : Child R H (zero H) (u i) x) : Ticket R H u x := by
  obtain ⟨z,y,h,t⟩ := c
  obtain ⟨_,q,rfl⟩ := t.resolve_right fun p => lt_irrefl _ p.1
  refine ⟨i,z,col R y,q,h.1,h.2.1,?_,congrArg _ h.2.2.2.1.symm⟩
  have e := h.2.2.2.2
  unfold row at e
  have eq : word R y = word R z := by
    unfold word
    rw [h.2.2.1,layer,site,R.left_pair,R.left_pair]
  rw [eq] at e
  exact e

theorem posts (names : BareRun.Named H) (adm : Admissible H u) (k : Keys V K) (p : Ranking H)
    (h : Physical R B) (s : Source R A d) (w : ∀ i, R5WBlocks.member H R d (u i)) :
    Posts R u (raw R names adm B k p (R5WChart.first P)) := by
  intro x t
  obtain ⟨i,c⟩ := ticket s w t
  exact ⟨⟨_,_,.inl ⟨rfl,i,rfl⟩,c⟩, first_label R c (h.first x)⟩

theorem zero_iff (m : Matches R names adm B k S) (h : Physical R B)
    (s : Source R A d) (w : ∀ i, R5WBlocks.member H R d (u i)) (x : Old V) :
    ((S.raw S.first).member x ∧ (S.raw S.first).name x = ↑(zero H)) ↔ Ticket R H u x := by
  constructor
  · rintro ⟨l,t⟩
    rw [m.table] at l
    obtain ⟨a,r,z,c⟩ := l
    obtain rfl := WithBot.coe_eq_coe.mp ((signed m h a r x c).symm.trans t)
    obtain ⟨_,i,rfl⟩ := z.resolve_right fun p => lt_irrefl _ p.1
    exact of_zero c
  rw [m.table,m.first]
  exact posts names adm k S.p h s w x
end
end R5WFreeze

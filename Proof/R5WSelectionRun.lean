import R5WModelReviewRun

/-! 名、键仅需在池内一致。贪心证书的前驱也由同一证书保证在池内。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5WSelection
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : ℕ}
  {P : Setup C H n K S} {g : U} {T : E → Fibre H K S} {B D : Fibre H K S}

structure Agree (B D : Fibre H K S) : Prop where
  mem : ∀ x, B.member x ↔ D.member x
  val : ∀ x, B.member x → B.name x = D.name x ∧ B.key x = D.key x

namespace Agree
variable (w : Agree B D) (P : Setup C H n K S)
include w

omit [LinearOrder K] in
theorem symm : Agree D B := ⟨fun x => (w.mem x).symm,fun x m =>
  let q := w.val x ((w.mem x).mpr m); ⟨q.1.symm,q.2.symm⟩⟩

theorem candidate (a : Label H) (d : Num V → Old V) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    B.candidate P.D a d → D.candidate P.D a d := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  rintro ⟨ok,h,l⟩
  have v (i) := w.val _ (h i).1
  exact ⟨ok,fun i => ⟨(w.mem _).mp (h i).1,(v i).1.symm.trans (h i).2⟩,
    (show B.key ∘ d = D.key ∘ d from funext fun i => (v i).2) ▸ l⟩

theorem bad (a : Label H) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    B.bad P.D a = D.bad P.D a := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  funext x
  exact propext (exists_congr fun d => and_congr_left' ⟨w.candidate P a d,w.symm.candidate P a d⟩)

theorem hit_imp (a : Label H) (x : Old V) : P.hit B a x → P.hit D a x := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  rintro ⟨i,t,r,h⟩
  have valid (j y) (f : At H t j y) : B.member y := by
    have ok : B.bad P.D a y := by
      rcases P.h.pred j with rfl|⟨k,rfl⟩
      · exact ((r _ _ f).1 rfl).1
      obtain ⟨_,_,l⟩ := (r _ _ f).2 _ rfl
      exact l.1.1
    obtain ⟨_,q,rfl⟩ := ok
    exact (q.2.1 _).1
  refine ⟨i,t,fun j y f => ⟨fun e => ?_,fun k e => ?_⟩,h⟩
  · change Opt P.p (D.bad P.D a) y
    rw [← w.bad P a]
    exact (r _ _ f).1 e
  obtain ⟨z,m,q⟩ := (r _ _ f).2 k e
  have eq : BelowBad P.D B a z = BelowBad P.D D a z := by
    funext v
    apply propext
    unfold BelowBad
    rw [← w.bad P a]
    refine and_congr_right fun s => ?_
    obtain ⟨_,c,rfl⟩ := s
    rw [(w.val _ (c.2.1 _).1).2,(w.val z (valid _ _ m)).2]
  refine ⟨z,m,?_⟩
  change Opt P.p (BelowBad P.D D a z) y
  rw [← eq]
  exact q

theorem hit (a : Label H) (x : Old V) : P.hit B a x ↔ P.hit D a x :=
  ⟨w.hit_imp P a x,w.symm.hit_imp P a x⟩
end Agree

def refill (P : Setup C H n K S) (T : E → Fibre H K S) (d : TableData C T) : Setup C H n K S :=
  { P with raw := T, data := d }

structure Covers (P : Setup C H n K S) (g : U) (T : E → Fibre H K S) : Prop where
  first : P.raw P.first = T P.first
  val : ∀ e x, (P.base (view V g) e).member x →
    (P.raw e).name x = (T e).name x ∧ (P.raw e).key x = (T e).key x

namespace Covers
variable (w : Covers P g T) (d : TableData C T)
include w

theorem base (e : E) : Agree (P.base (view V g) e) ((refill P T d).base (view V g) e) := by
  refine ⟨fun x => and_congr_left' ?_,w.val e⟩
  change (e = P.first → (P.raw e).member x) ↔ (e = P.first → (T e).member x)
  exact forall_congr' fun q => by subst e; rw [w.first]

theorem actual (e : E) : Agree (P.actual (view V g) e) ((refill P T d).actual (view V g) e) := by
  refine ⟨fun x => ?_,fun x m => w.val e x m.1⟩
  refine and_congr ((w.base d e).mem x) (forall_congr' fun q => ?_)
  subst e
  simp only [refill,Setup.kept,w.first]

theorem picked (e : E) (x : Old V) : P.picked (view V g) e x ↔ (refill P T d).picked (view V g) e x :=
  or_congr Iff.rfl (exists_congr fun a => and_congr_right' ((w.base d e).hit P ↑a x))

theorem initial (e : E) (x : Old V) : P.initial (view V g) e x ↔ (refill P T d).initial (view V g) e x := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  let B := P.base (view V g) e
  let D := (refill P T d).base (view V g) e
  have same := w.base d e
  have active {z a} (s : P.hit B a z) : B.member z := by
    obtain ⟨_,c,rfl⟩ := (P.hit_bad_name s).2
    exact (c.2.1 _).1
  have f : P.hit B (B.name x) x ↔ P.hit D (D.name x) x := by
    rw [← same.hit P]
    constructor
    · intro a; exact (same.val x (active a)).1 ▸ a
    intro a
    exact (P.hit_bad_name a).1.symm ▸ a
  have bad (z) : B.bad P.D (B.name z) z ↔ D.bad P.D (D.name z) z := by
    rw [← same.bad P]
    constructor <;> rintro ⟨u,c,rfl⟩
    · exact ⟨u,(same.val _ (c.2.1 _).1).1 ▸ c,rfl⟩
    exact ⟨u,(c.2.1 _).2.symm ▸ c,rfl⟩
  unfold Setup.initial
  rw [show P.hit _ ((P.raw e).name x) x = _ from propext f]
  refine and_congr_right fun m => ?_
  have l := (w.val e x (active (f.mpr m))).1
  refine and_congr (forall_congr' fun _ => iff_of_eq (congrArg (· = ↑(zero H)) l)) ?_
  refine forall_congr' fun _ => forall_congr' fun y => ?_
  change (B.bad P.D (B.name y) y → (P.raw e).name x ≤ (P.raw e).name y) ↔
    (D.bad P.D (D.name y) y → (T e).name x ≤ (T e).name y)
  rw [← bad,l]
  refine forall_congr' fun b => ?_
  obtain ⟨_,c,rfl⟩ := b
  rw [(w.val e _ (c.2.1 _).1).1]

theorem mother (r : P.run g) (e : E) (a : O H) (x : Old V) :
    P.mother (view V g) e a x ↔ (refill P T d).mother (view V g) e a x := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  unfold Setup.mother
  rw [← w.picked d]
  refine and_congr_right fun b => ?_
  obtain ⟨_,c,rfl⟩ := P.picked_bad r b
  rw [(w.val e _ (c.2.1 _).1.1).1]
  rfl

theorem run (r : P.run g) : (refill P T d).run g := by
  let Q := refill P T d
  intro i mi l x
  rw [r i mi l x]
  refine exists_congr fun e => or_congr (and_congr_right fun m => ?_) (or_congr
    (and_congr_right fun m => ?_) (exists_congr fun a => and_congr_right fun m => and_congr_right fun _ => ?_))
  · subst i
    unfold Setup.initial
    rw [P.base_prior,show P.tick = Q.tick from rfl,Q.base_prior]
    exact w.initial d e x
  · subst i
    unfold Setup.picked
    rw [P.base_prior,show P.tick = Q.tick from rfl,Q.base_prior]
    exact or_congr Iff.rfl (exists_congr fun a => and_congr_right' ((w.base d e).hit P ↑a x))
  subst i
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun y =>
    and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j =>
      forall_congr' fun z => forall_congr' fun _ => ?_
  exact (P.mother_prior _ e a z).trans ((w.mother d r e a z).trans (Q.mother_prior _ e a z).symm)

omit w in
theorem execute_eq {M : Thin.Model true (n+1) V} {P : Setup C M.toHeadData n K S}
    {T : E → Fibre M.toHeadData K S} (w : Covers P (execute M P).choose T) (d : TableData C T) :
    (execute M (refill P T d)).choose = (execute M P).choose := by
  obtain ⟨r,c,_⟩ := (execute M P).choose_spec
  obtain ⟨s,b,_⟩ := (execute M (refill P T d)).choose_spec
  exact R5WModelReview.run_unique s b (w.run d r) c
end Covers
end
end R5WSelection

import R5ZHZYScanRule
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {A : Raw (Tests V)}
namespace Plan
variable (P : Plan H A E K S) (W : E → Row H) (e : E)

def Runs := ∀ e, W e = P.next W e

def T : Fibre H K S := { P.base W e with
  member := fun x =>
    (P.base W e).member x ∧ (e = P.first → (P.raw e).name x = ↑(zero H) ∨
      ∃ b, (W e).keep b ∧ (P.raw e).name x = ↑b) }

variable {P W e} (run : P.Runs W)
include run

theorem request (e : E) (a : O H) : (W e).keep a ↔ zero H < a ∧
    (∀ u, u < e → (W u).keep a) ∧ ∃ g, Issued H a g ∧ Graph.OnDomain (part V) g (NatPlus.wObj H) ∧
      ∀ x, Mother H g x → (W e).take x ∧ (P.raw e).name x < ↑a ∧
        ∀ i b, P.slots.atSlot x i b → b < a := by
  rw [run e];exact P.decision W e a

theorem retained {a : O H} {t : E} (k : (W t).keep a) (le : e ≤ t) : (W e).keep a := by
  rcases le.eq_or_lt with rfl|l
  · exact k
  exact ((request run _ _).mp k).2.1 _ l

theorem enrolled {x : Old V} {a : O H} (k : (W e).keep a) (t : R5WChanges.Ticket H a x) :
    (W e).take x ∧ (P.raw e).name x < ↑a ∧ ∀ i b, P.slots.atSlot x i b → b < a := by
  obtain ⟨g,v,m⟩ := t
  obtain ⟨_,_,_,u,_,q⟩ := (request run e a).mp k
  obtain rfl := issued_unique v u
  exact q x m

theorem take (e : E) (x : Old V) : (W e).take x ↔ P.initial W e x ∨
    ∃ a, (W e).keep a ∧ P.hit W e a x := by rw [run e];rfl

omit run in
theorem fibre (a : Label H) (ok : e = P.first → a = ↑(zero H) ∨ ∃ b, (W e).keep b ∧ a = ↑b) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    (P.base W e).bad P.D a = (P.T W e).bad P.D a ∧
    Occurs P.D P.p A (P.base W e) a = Occurs P.D P.p A (P.T W e) a := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  have b : (P.base W e).bad P.D a = (P.T W e).bad P.D a := by
    funext x
    apply propext
    refine exists_congr fun d => and_congr_left' (and_congr_right fun _ => and_congr_left' ?_)
    refine forall_congr' fun i => ?_
    constructor
    · rintro ⟨m,q⟩
      have eq : (P.raw e).name (d i) = a := q
      exact ⟨⟨m,fun r => eq.symm ▸ ok r⟩,q⟩
    exact fun m => ⟨m.1.1,m.2⟩
  refine ⟨b,?_⟩
  funext x
  unfold Occurs greedy BelowBad
  rw [b];rfl

theorem bad {x : Old V} (v : (W e).take x) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    (P.T W e).bad P.D ((P.raw e).name x) x := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  have get (a) (t : Occurs P.D P.p A (P.T W e) a x) :
      (P.T W e).bad P.D ((P.raw e).name x) x := by
    obtain ⟨d,q,rfl⟩ := hit_bad P.h P.p _ _ _ P.D t
    rw [show (P.raw e).name (d ⊥) = a from (q.2.1 ⊥).2]; exact ⟨_,q,rfl⟩
  rcases (take run e x).mp v with ⟨a,l,t⟩|⟨a,k,t⟩
  · rw [(fibre (W := W) (P := P) a (fun r => .inl (by simpa [r] using l))).2] at t
    exact get a t
  apply get ↑a
  rw [← (fibre _ (fun _ => .inr ⟨_,k,rfl⟩)).2]
  exact t

theorem present {x : Old V} (v : (W e).take x) : (P.T W e).member x := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  obtain ⟨d,q,rfl⟩ := bad run v
  exact (q.2.1 ⊥).1

theorem picked (e : E) (x : Old V) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    (W e).take x ↔ Pick P.D P.p A (P.T W) (fun a t => (W t).keep a) e x := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  rw [take run,Pick]
  refine or_congr ?_ (exists_congr fun a => and_congr_right fun k =>
    iff_of_eq (congrFun (fibre (P := P) (W := W) ↑a (fun _ => .inr ⟨a,k,rfl⟩)).2 x))
  by_cases f : e = P.first
  · have bot (a) (l : (P.T W e).leastBad P.D a) : a = ↑(zero H) := by
      obtain ⟨_,d,c,rfl⟩ := l.1
      obtain ⟨m,t⟩ := c.2.1 ⊥
      rcases m.2 f with z|⟨b,k,z⟩
      · exact t.symm.trans z
      obtain rfl : a = ↑b := t.symm.trans z
      obtain ⟨_,_,_,_,dom,q⟩ := (request run e b).mp k
      obtain ⟨y,r,_⟩ := dom.2 _ (NatPlus.mem H ⊥)
      have v := q y ⟨_,r⟩
      exact ((l.2 _ _ (bad run v.1)).not_gt v.2.1).elim
    simp only [initial,if_pos f,exists_eq_left]
    rw [(fibre (P := P) (W := W) _ (fun _ => .inl rfl)).2]
    constructor
    · intro o
      refine ⟨_,⟨⟨x,hit_bad P.h P.p _ _ _ P.D o⟩,?_⟩,o⟩
      rintro _ _ ⟨d,c,rfl⟩
      obtain ⟨m,t⟩ := c.2.1 ⊥
      rw [← t]
      rcases m.2 f with z|⟨b,_,z⟩
      · exact z.ge
      exact (WithBot.coe_le_coe.mpr (HeadClock.zero_le H b)).trans_eq z.symm
    rintro ⟨a,l,t⟩;exact bot a l ▸ t
  have eq : P.T W e = P.base W e := by simp [T,f]
  simp only [initial,if_neg f,eq]

omit run in
theorem inter (e : E) (ne : Nonempty (Set.Iio e)) (x : Old V) :
    (P.T W e).member x ↔ ∀ u, u < e → (W u).take x := by
  obtain ⟨⟨u,l⟩⟩ := ne
  have f := ((P.bottom u).trans_lt l).ne'
  exact ⟨fun m => m.1.2,fun m => ⟨⟨fun s => (f s).elim,m⟩,fun s => (f s).elim⟩⟩

theorem survives {u : E} {x : Old V} (a : Adjacent u e) (p : (W u).take x) :
    (P.T W e).member x := by
  apply (inter _ ⟨⟨u,a.1⟩⟩ _).mpr
  intro g l
  rcases (a.2 g l).eq_or_lt with rfl|t
  · exact p
  exact (present run p).1.2 _ t

theorem higher {x : Old V} (p : (W e).take x) :
    letI := numOrder H
    letI := numBot (H := H) P.h
    ∀ b, (P.T W e).leastBad P.D b → b < (P.raw e).name x →
      ∃ a : O H, (P.raw e).name x = ↑a ∧ (W e).keep a := by
  letI := numOrder H
  letI := numBot (H := H) P.h
  intro b low l
  rcases (picked run e x).mp p with ⟨a,q,v⟩|⟨a,k,v⟩
  · obtain ⟨_,d,rfl⟩ := hit_bad P.h P.p _ _ _ P.D v
    obtain ⟨y,t⟩ := low.1
    exact (l.not_ge (((d.2.1 ⊥).2).le.trans (q.2 _ y t))).elim
  obtain ⟨_,d,rfl⟩ := hit_bad P.h P.p _ _ _ P.D v
  exact ⟨a,(d.2.1 ⊥).2,k⟩
end Plan
end
end R5ZHZYScan

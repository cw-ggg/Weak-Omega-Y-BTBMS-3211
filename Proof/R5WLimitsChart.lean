import R5WLimitsSample
import R5WChartScan

/-! Specialize the two local tests to the five actual rows. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WLimits
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WChart
variable {U E K S X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : ℕ} {M : Thin.Model true (n+1) V}
  {g : U} {A : Raw (Tests V)}

noncomputable def bareSample (F : Source H n X) (i : Num V) : Set.Iio (middle F) := by
  classical
  exact if h : Longer H i then ⟨empty F i h true,by_row F (by simp [row,empty,site,middle,R5WChart.single])⟩
    else ⟨first F,by_row F (by simp [row,first,middle,R5WChart.single,site])⟩

theorem bare_cofinal (F : Source H n X) : Cofinal H (bareSample F) := by
  classical
  letI := numOrder H
  intro u l
  rcases cases_event F u with rfl|⟨k,h,b,rfl⟩|rfl|⟨x,b,rfl⟩|rfl
  · exact ⟨num H 0,fun _ _ => bottom F _⟩
  · refine ⟨k,fun i hi => ?_⟩
    have hi' : Longer H i := h.trans_le ((HeadClock.cast_strict H).monotone hi)
    simp only [bareSample,dif_pos hi']
    rcases hi.eq_or_lt with rfl|lt
    · cases b
      · exact (empty_pair F _ _).1.le
      exact le_rfl
    exact ((empty_lt F _ _ _ _ _ _).mpr (.inl ((HeadClock.cast_strict H) lt))).le
  · exact l.false.elim
  all_goals exact (l.not_ge (by_row F (by simp [row,middle,paid,last,R5WChart.single,site])).le).elim

/-- Earlier fixed-name bits are sufficient. A direct unary trace of the
intersection, when available, also suffices. -/
def LocalBits (M : Thin.Model true (n+1) V) {C : Events V E}
    (P : Setup C M.toHeadData n K S) (g : U) (t : E) (a : Label M.toHeadData) :=
  (∀ b, Window b (fun y => (P.actual (view V g) t).member y ∧ (P.raw t).name y = a)) ∨
    ∃ p, Cofinal M.toHeadData p ∧ Sample M P g t a p

theorem local_edge {P : Setup C M.toHeadData n K S} (run : P.run g)
    (cuts : Cursors M.toHeadData (P.actual (view V g))) (q : Physical M P)
    {t : E} (ne : Nonempty (Set.Iio t)) (many : ∀ i, i < t → ∃ j, i < j ∧ j < t)
    (a : Label M.toHeadData) (s : LocalBits M P g t a) :
    OnSquares M (Edge (P.actual (view V g) t) a) := by
  obtain ⟨i⟩ := ne
  have pos : t ≠ P.first := fun e => i.property.not_ge (e.symm ▸ P.bottom i.val)
  apply of_old
  intro b
  have w : Window b (fun y => (P.actual (view V g) t).member y ∧ (P.raw t).name y = a) := by
    rcases s with w|⟨p,c,r⟩
    · exact w b
    exact sample_window run cuts ⟨i⟩ many a p c r b
  obtain ⟨d,r⟩ := w
  obtain ⟨k,u⟩ := (q.later t pos a).restrict b
  obtain ⟨f,v⟩ := restrictTarget M.toHeadData k d
  refine ⟨f,fun x y mx my => ?_⟩
  rw [v,u,r y my]
  change _ ↔ ((_ ∧ (P.raw t).name y = a) ∧ (P.raw t).key y < (P.raw t).key x)
  tauto

variable {F : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {P : Setup (events F D) M.toHeadData n K S}

def PairAt (P : Setup (events F D) M.toHeadData n K S) (g : U) (u e : Event F) :=
  ∀ a, (∃ x, Incoming P g u e a x) → ∀ b, ¬ Few P g u e a b → Window b (Incoming P g u e a)

structure Checks (M : Thin.Model true (n+1) V) {F : Source M.toHeadData n X}
    {D : Five M.toHeadData (n+2)} (P : Setup (events F D) M.toHeadData n K S) (g : U) : Prop where
  raw : Physical M P
  bare : ∀ i h, PairAt P g (empty F i h false) (empty F i h true)
  word : ∀ x, PairAt P g (paid F x false) (paid F x true)
  limit : ∀ t, t = middle F ∨ (∃ x, t = paid F x false) ∨ t = last F →
    Nonempty (Set.Iio t) → (∀ u, u < t → ∃ w, u < w ∧ w < t) →
    ¬ Wide M.toHeadData (events F D) t → ∀ a, Falling (P.actual (view V g) t) a →
      LocalBits M P g t a

/-- The actual scan reduces all change-of-name checks to matching pairs
of left and right cuts. -/
theorem checks (run : P.run g) (B : Scan F D)
    (rest : let T := P.actual (view V g)
      ∀ u e, u ≤ e → ∀ r, (T e).member r → B.cut u r = B.cut e r →
        (T u).name r = (T e).name r ∧ (T u).key r = (T e).key r)
    (c : Checks M P g) : Arrivals P g ∧ Sparse M P g := by
  constructor
  · intro u e adj a hit
    obtain ⟨x,hx,oldName,newName⟩ := hit
    have mem := (P.inter run e ⟨⟨_,adj.1⟩⟩ x).mpr fun j l => prior_pick M P run (adj.2 _ l) _ hx
    have notEq : B.cut u x ≠ B.cut e x := fun eq => oldName ((rest u e adj.1.le x mem eq).1.trans newName)
    have gate := (B.changed adj x notEq).2.2.1
    rcases gate.step adj with ⟨k,h,rfl,rfl⟩|⟨z,rfl,rfl⟩
    · exact c.bare k h a ⟨x,hx,oldName,newName⟩
    exact c.word z a ⟨x,hx,oldName,newName⟩
  intro t ne many narrow a has
  exact local_edge run (B.cursors _ rest) c.raw ne many a
    (c.limit t (limit_cases P.h t ne many) ne many narrow a has)

/-- The three components consumed by `Fields` in this same execution. -/
structure Result (M : Thin.Model true (n+1) V) {F : Source M.toHeadData n X}
    {D : Five M.toHeadData (n+2)} (P : Setup (events F D) M.toHeadData n K S) (g : U) : Prop where
  traces : Traces M (P.actual (view V g)) P.p
  main : letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    let T := P.actual (view V g)
    ∀ b d, P.least (view V g) b → R5WDescent.Readable (events F D) d →
      Output P.D P.p P.A T b d → Limits M d
  special : letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    let T := P.actual (view V g)
    ∀ a, P.kept (view V g) a (last F) → ∀ d, R5WDescent.Readable (events F D) d →
      Output P.D P.p P.A T (fun _ => ↑a) d → Limits M d

theorem five (run : P.run g) (B : Scan F D)
    (rest : let T := P.actual (view V g)
      ∀ u e, u ≤ e → ∀ r, (T e).member r → B.cut u r = B.cut e r →
        (T u).name r = (T e).name r ∧ (T u).key r = (T e).key r)
    (c : Checks M P g) : Result M P g := by
  obtain ⟨inc,lim⟩ := checks run B rest c
  let cuts := B.cursors (P.actual (view V g)) rest
  exact ⟨traces run (stamped F D) cuts c.raw inc lim,
    main run (stamped F D) cuts lim,special run (stamped F D) cuts lim (top F)⟩
end R5WLimits

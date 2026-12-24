import R5WLimitsFinite

/-! Local traces by induction on the actual event stamps. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5WLimits
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest Fusion R5WDescent R5WChoose R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OneY.PairPTO.ACA.Second.Formula
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : ℕ} {M : Thin.Model true (n+1) V}
  {P : Setup C M.toHeadData n K S} {g : U} {A : Raw (Tests V)}

/-- Trace just arrivals from other names at an adjacent step. -/
def Incoming (P : Setup C H n K S) (g : U) (u e : E) (a : Label H) (y : Old V) :=
  P.picked (view V g) u y ∧ (P.raw u).name y ≠ a ∧ (P.raw e).name y = a

structure Physical (M : Thin.Model true (n+1) V) {C : Events V E}
    (P : Setup C M.toHeadData n K S) : Prop where
  priority : OnSquares M (fun x y => P.p.rank x ≤ P.p.rank y)
  bottom : ∀ a, OnSquares M (Edge (P.raw P.first) a)
  later : ∀ e, e ≠ P.first → ∀ a, OnSquares M (fun x y =>
    (P.raw e).name y = a ∧ (P.raw e).key y < (P.raw e).key x)

/-- A fixed finite list suffices separately on each window. -/
def Few (P : Setup C H n K S) (g : U) (u e : E) (a : Label H) (b : Old V) :=
  (∃ l : List (Label H), ∀ y, Mem (part V) y b → Incoming P g u e a y → (P.raw u).name y ∈ l) ∨
  ∃ d i, Eval V {nat} old d ∧ ∀ y, Mem (part V) y b → Incoming P g u e a y → Seen P u d i y

theorem cover (P : Setup C H n K S) (g : U) (u : E) (prev : FixedRows P g u)
    (l : List (Label H)) : ∃ s : Old V, ∀ y,
    Mem (part V) y s ↔ P.picked (view V g) u y ∧ (P.raw u).name y ∈ l := by
  induction l with
  | nil =>
    obtain ⟨z,m,zero⟩ := PacketTower.zero H
    exact ⟨⟨z,H.closed H.shared m⟩,fun y => iff_of_false (zero y.val) (by simp)⟩
  | cons a l ih =>
    obtain ⟨s,h⟩ := FixedRows.get P g _ prev a
    obtain ⟨v,r⟩ := ih
    obtain ⟨z,p⟩ := Image.double H.model s v
    obtain ⟨d,q⟩ := PairLex.unionSet H.model z
    refine ⟨d,fun y => ?_⟩
    rw [q,List.mem_cons]
    constructor
    · rintro ⟨t,mt,b⟩
      rcases (p _).mp mt with rfl|rfl
      · exact ((h _).mp b).imp_right Or.inl
      exact ((r _).mp b).imp_right Or.inr
    rintro ⟨k,a|b⟩
    · exact ⟨s,(p _).mpr (.inl rfl),(h y).mpr ⟨k,a⟩⟩
    exact ⟨v,(p _).mpr (.inr rfl),(r y).mpr ⟨k,b⟩⟩

def Arrivals (P : Setup C H n K S) (g : U) :=
  ∀ u e, Adjacent u e → ∀ a, (∃ x, Incoming P g u e a x) →
    ∀ b, ¬ Few P g u e a b → Window b (Incoming P g u e a)

theorem adjacent (run : P.run g) {u e : E} (adj : Adjacent u e) (prev : FixedRows P g u)
    (inc : Arrivals P g) (a : Label M.toHeadData) (b : Old V) :
    ∃ s : Old V, ∀ y, Mem (part V) y b → (P.raw e).name y = a →
      (Mem (part V) y s ↔ (P.actual (view V g) e).member y) := by
  let W := view V g
  obtain ⟨s,h⟩ := FixedRows.get P g _ prev a
  have f (y) : (P.actual W e).member y ↔ P.picked W u y := by
    rw [P.inter run e ⟨⟨_,adj.1⟩⟩]
    exact ⟨fun r => r _ adj.1,fun r j l => prior_pick M P run (adj.2 j l) _ r⟩
  by_cases fin : Few P g u e a b
  · rcases fin with ⟨l,small⟩|⟨d,i,w,small⟩
    case inr =>
      obtain ⟨v,r⟩ := segment P g u prev w i
      obtain ⟨z,p⟩ := Image.double M.model s v
      obtain ⟨t,q⟩ := PairLex.unionSet M.model z
      refine ⟨t,fun y m n => ?_⟩
      rw [q,f]
      constructor
      · rintro ⟨a,ma,b⟩
        rcases (p _).mp ma with rfl|rfl
        · exact ((h _).mp b).1
        exact ((r _).mp b).1
      intro l
      by_cases eq : (P.raw u).name y = a
      · exact ⟨s,(p _).mpr (.inl rfl),(h y).mpr ⟨l,eq⟩⟩
      exact ⟨v,(p _).mpr (.inr rfl),(r y).mpr ⟨l,small y m ⟨l,eq,n⟩⟩⟩
    obtain ⟨v,r⟩ := cover P g u prev (a :: l)
    refine ⟨v,fun y m n => ?_⟩
    rw [r,f]
    exact and_iff_left_of_imp fun p => List.mem_cons.mpr (or_iff_not_imp_left.mpr
      (fun d => small y m ⟨p,d,n⟩))
  by_cases hits : ∃ x, Incoming P g u e a x
  · obtain ⟨v,r⟩ := inc u e adj a hits b fin
    obtain ⟨z,p⟩ := Image.double M.model s v
    obtain ⟨d,q⟩ := PairLex.unionSet M.model z
    refine ⟨d,fun y m n => ?_⟩
    rw [q,f]
    constructor
    · rintro ⟨t,mt,l⟩
      rcases (p _).mp mt with rfl|rfl
      · exact ((h _).mp l).1
      exact ((r _ m).mp l).1
    intro l
    by_cases eq : (P.raw u).name y = a
    · exact ⟨s,(p _).mpr (.inl rfl),(h y).mpr ⟨l,eq⟩⟩
    exact ⟨v,(p _).mpr (.inr rfl),(r y m).mpr ⟨l,eq,n⟩⟩
  refine ⟨s,fun y _ ny => ?_⟩
  rw [h,f]
  exact and_iff_left_of_imp (fun r => Classical.byContradiction fun no => hits ⟨y,r,no,ny⟩)

theorem edge (run : P.run g) (cuts : Cursors M.toHeadData (P.actual (view V g)))
    (q : Physical M P) (inc : Arrivals P g) (lim : Sparse M P g)
    (e : E) (prev : ∀ u, u < e → FixedRows P g u)
    (a : Label M.toHeadData) (ne : Falling (P.actual (view V g) e) a) : OnSquares M (Edge (P.actual (view V g) e) a) := by
  by_cases first : e = P.first
  · subst e
    obtain ⟨d,_,inside,_⟩ := ne
    let x := d P.A.zero
    obtain ⟨mem,eq⟩ := inside P.A.zero
    have ok := ((P.bottom_mem _ _).mp mem).2
    have name : (P.raw P.first).name x = a := eq
    rw [name] at ok
    suffices same : Edge (P.actual (view V g) P.first) a = Edge (P.raw P.first) a by
      rw [same]
      exact q.bottom a
    funext z y
    apply propext
    unfold Edge
    refine and_congr_left' (and_congr_left fun t => ?_)
    rw [P.bottom_mem]
    have n : (P.raw P.first).name y = a := t
    rw [n]
    exact and_iff_left ok
  have early : Nonempty (Set.Iio e) := ⟨⟨P.first,(P.bottom e).lt_of_ne (Ne.symm first)⟩⟩
  have make (f : ∀ b : Old V, ∃ s : Old V, ∀ y, Mem (part V) y b → (P.raw e).name y = a →
      (Mem (part V) y s ↔ (P.actual (view V g) e).member y)) :
      OnSquares M (Edge (P.actual (view V g) e) a) := by
    apply of_old
    intro b
    obtain ⟨s,h⟩ := f b
    obtain ⟨k,l⟩ := (q.later _ first a).restrict b
    obtain ⟨r,u⟩ := restrictTarget M.toHeadData k s
    refine ⟨r,fun x y mx my => ?_⟩
    rw [u,l,and_iff_right mx,and_iff_right my]
    change _ ↔ ((_ ∧ (P.raw e).name y = a) ∧ (P.raw e).key y < (P.raw e).key x)
    by_cases name : (P.raw e).name y = a
    · rw [h y my name]
      tauto
    tauto
  by_cases many : ∀ u, u < e → ∃ v, u < v ∧ v < e
  swap
  · push Not at many
    obtain ⟨u,l,r⟩ := many
    exact make (adjacent run ⟨l,fun t s => le_of_not_gt fun z => s.not_ge (r _ z)⟩ (prev u l) inc a)
  by_cases w : Wide M.toHeadData C e
  · apply make
    intro b
    obtain ⟨s,f⟩ := wide run cuts e early many w prev a b
    exact ⟨s,fun y m ny => (f y m).trans (and_iff_left ny)⟩
  exact lim e early many w a ne

theorem traces (run : P.run g) (m : Stamped C)
    (cuts : Cursors M.toHeadData (P.actual (view V g)))
    (q : Physical M P) (inc : Arrivals P g) (lim : Sparse M P g) :
    Traces M (P.actual (view V g)) P.p := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) P.h
  have all : ∀ e, FixedRows P g e := by
    apply m.induction M.toHeadData (fixed_def P g)
    intro e prev
    apply fixed run e q.priority
    intro x pick
    obtain ⟨d,c,rfl⟩ := P.picked_bad run pick
    have ok := c.1
    rw [P.adm] at ok
    exact edge run cuts q inc lim e prev _ (falling ok c.2.1 c.2.2)
  refine ⟨q.priority,?_⟩
  rintro e a ⟨d,ad,r,h⟩
  exact edge run cuts q inc lim e (fun u _ => all u) a (falling ad r h)

theorem main (run : P.run g) (m : Stamped C)
    (cuts : Cursors M.toHeadData (P.actual (view V g))) (lim : Sparse M P g) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    let T := P.actual (view V g)
    ∀ b d, P.least (view V g) b → R5WDescent.Readable C d → Output P.D P.p P.A T b d → Limits M d := by
  intro T b d l r
  exact fusion run m cuts lim b d r (fun e ⟨v,c⟩ => .inl (l e ⟨_,v,c⟩))

theorem special (run : P.run g) (m : Stamped C)
    (cuts : Cursors M.toHeadData (P.actual (view V g))) (lim : Sparse M P g)
    {last : E} (top : ∀ e, e ≤ last) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    let T := P.actual (view V g)
    ∀ a, P.kept (view V g) a last → ∀ d, R5WDescent.Readable C d →
      Output P.D P.p P.A T (fun _ => ↑a) d → Limits M d := by
  intro T a k d r
  apply fusion run m cuts lim (fun _ => ↑a) d r
  intro e _
  refine .inr ⟨a,?_,rfl⟩
  rcases (top e).eq_or_lt with rfl|l
  · exact k
  exact ((P.request run _ _).mp k).2.1 _ l
end R5WLimits

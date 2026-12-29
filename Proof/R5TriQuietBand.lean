import R5TriQuietBase

namespace R5TriQuiet
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock OmegaY YNext YNext.TreeBook R5TriFrame

/-- `middle` concerns just the A positions strictly before the root cut that
are not fixed. The final point of X may have been replaced during preparation. -/
structure Cut (k : Block) (K : ℕ) (F : TreeBook.Frame) (X : Diagram) (M : Marks) (c : ℕ) : Prop where
  block : AtBlock k
  layout : Layout K F X M
  pref : X.dropLast <+: k.X.dropLast
  last : M.B (F.width-1) F.limit < X.length
  root : c < F.width
  start : M.B c 0 ≤ k.A
  stop : k.P ≤ M.A c F.limit
  middle : ∀ ⦃s⦄, In F c s → k.A ≤ M.A c s → M.A c s < k.P → width k (M.A c s) = 0

namespace Cut
variable {k : Block} {K c x y i j : ℕ} {F H : TreeBook.Frame} {M N : Marks} {X : Diagram}
  {s : Row} (b : Cut k K F X M c)
include b

theorem room (l : i < X.length) : i < k.X.length := by
  have p := b.pref.length_le
  rw [List.length_dropLast, List.length_dropLast] at p
  have : 0 < k.X.length := b.block.ne
  omega

theorem row (pos : 0 < i) (l : i < X.length) : k.row i = line X i := by
  have a : i ≤ X.dropLast.length := by rw [List.length_dropLast]; omega
  exact (lineInitial (b.pref.trans (List.dropLast_prefix _)) a pos).trans
    (lineInitial (List.dropLast_prefix X) a pos).symm

theorem edge (e : Qedge X i j) (u : j < X.length) : Qedge k.X i j :=
  (e.initial (List.dropLast_prefix _) (by rw [List.length_dropLast]; omega)).lift
    (b.pref.trans (List.dropLast_prefix _))

theorem bound (w : y < F.width) : M.B y F.limit < X.length := by
  rcases (show y ≤ F.width-1 by omega).eq_or_lt with l|l
  · rw [l]; exact b.last
  have t : F.width-1 < F.width := by omega
  exact (b.layout.earlier l t).trans ((b.layout.below t (.inl rfl)).1.trans b.last)

theorem star_bound (w : y+1 < F.width) : M.starB y < X.length :=
  (b.layout.gap (Nat.lt_succ_self _) w).1.trans
    ((b.layout.below w (.inl rfl)).1.trans (b.bound w))

theorem site_le (w : y < F.width) (e : Site F y s) : M.B y s ≤ M.B y F.limit := by
  rcases e with e|rfl
  · exact (b.layout.below w (.inr e)).1.le
  exact le_rfl

theorem high (w : y < F.width) (l : c ≤ y) : k.P ≤ M.A y F.limit := by
  rcases l.eq_or_lt with rfl|l
  · exact b.stop
  exact b.stop.trans ((b.layout.boundary b.root).pair.second.lt.trans
    ((b.layout.earlier l w).trans (b.layout.head w (.inr rfl)))).le

theorem late (w : y < F.width) (l : c < y) : k.P < M.B y 0 :=
  b.stop.trans_lt ((b.layout.boundary b.root).pair.second.lt.trans (b.layout.earlier l w))

theorem early (l : x < c) : M.starB x < k.A := (b.layout.gap l b.root).1.trans_le b.start

theorem early_boundary (l : x < c) : M.B x F.limit < k.A :=
  (b.layout.earlier l b.root).trans_le b.start

theorem send (w : y < F.width) : CanSend k.C (M.B y 0) := by
  rcases lt_or_ge y c with l|l
  · have a := (b.layout.below w (.inl rfl)).1.trans (b.early_boundary l)
    exact fun m _ => (a.not_ge m).elim
  have q := (b.layout.below w (.inl rfl)).2
  have u := b.bound w
  have e := (q.trim (List.dropLast_prefix X) (by rw [List.length_dropLast]; omega)).extend
    (b.pref.trans (List.dropLast_prefix _))
  have hi := (b.high w l).trans (b.layout.boundary w).pair.second.lt.le
  exact Exact.can b.block e (fun _ t => (hi.not_gt t).elim)

/-- The four kinds of marked points whose incoming edge never widens. -/
structure Zero (k : Block) (F : TreeBook.Frame) (M : Marks) (y : ℕ) : Prop where
  site : ∀ ⦃s⦄, Site F y s → width k (M.A y s) = 0
  boundary : width k (M.B y F.limit) = 0
  starA : y+1 < F.width → width k (M.starA y) = 0
  starB : y+1 < F.width → width k (M.starB y) = 0

theorem zero (w : y < F.width) : Zero k F M y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    have prior : ∀ ⦃x⦄, x < y → width k (M.starA x) = 0 ∧
        ∀ ⦃s⦄, Site F x s → width k (M.A x s) = 0 := by
      intro x l
      have z := ih x l (l.trans w)
      exact ⟨z.starA (by omega), z.site⟩
    rcases lt_or_ge y c with l|l
    · have d := b.early_boundary l
      refine ⟨?_, Exact.fixed_width b.block d, ?_, fun _ => Exact.fixed_width b.block (b.early l)⟩
      · intro s e
        exact Exact.fixed_width b.block ((b.layout.pair w e).second.lt.trans_le
          (b.site_le w e) |>.trans d)
      exact fun u => Exact.fixed_width b.block ((b.layout.star u).second.lt.trans (b.early l))
    have a := b.layout.boundary w
    have lo := b.high w l
    have lb := lo.trans a.pair.second.lt.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s e
      have p := b.layout.pair w e
      have u := (p.second.lt.trans_le (b.site_le w e)).trans (b.bound w)
      rcases lt_or_ge (M.A y s) k.P with low|high
      · rcases lt_or_ge (M.A y s) k.A with fixed|mid
        · exact Exact.fixed_width b.block fixed
        rcases l.eq_or_lt with rfl|after
        · rcases e with leaf|rfl
          · exact b.middle leaf mid low
          exact (lo.not_gt low).elim
        exact (low.not_ge ((b.late w after).trans (b.layout.head w e)).le).elim
      apply calm_width (F := F) (M := M) (y := y) b.block high (b.room u) _ prior
      rw [b.row (Nat.zero_lt_of_lt p.first.lt) u]
      exact p.calm
    · exact extra_width (v := fun x => M.B x F.limit) (y := y) b.block lb (b.room (b.bound w))
        (b.row (Nat.zero_lt_of_lt a.pair.second.lt) (b.bound w)) a.extra
        (fun x lt => (ih x lt (lt.trans w)).boundary)
    · intro t
      have p := b.layout.star t
      have u := p.second.lt.trans (b.star_bound t)
      apply calm_width (F := F) (M := M) (y := y) b.block (lb.trans p.first.lt.le) (b.room u) _ prior
      rw [b.row (Nat.zero_lt_of_lt p.first.lt) u]
      exact p.calm
    intro t
    have p := b.layout.star t
    exact extra_width (v := M.starB) (y := y) b.block (lb.trans (p.first.lt.trans p.second.lt).le) (b.room (b.star_bound t))
      (b.row (Nat.zero_lt_of_lt p.second.lt) (b.star_bound t)) p.extra
      (fun x lt => (ih x lt (lt.trans w)).starB (by omega))

theorem calmAt (lo : k.P ≤ i) (hi : i < X.length) (r : Calm F M y (line X i))
    (images : AMap k F H M N y) : Calm H N y (line (out k) (k.φ i)) := by
  apply calm b.block lo (b.room hi) _ images
  rw [b.row (b.block.pos.trans_le lo) hi]
  exact r

theorem calmA (w : y < F.width) (e : Site F y s) (lo : k.P ≤ M.A y s)
    (images : AMap k F H M N y) : Calm H N y (line (out k) (k.φ (M.A y s))) := by
  have p := b.layout.pair w e
  exact b.calmAt lo ((p.second.lt.trans_le (b.site_le w e)).trans (b.bound w)) p.calm images

theorem calmB (w : y < F.width) (e : In F y s) (n : NoIn F s y) (lo : k.P ≤ M.B y s)
    (images : AMap k F H M N y) : Calm H N y (line (out k) (k.φ (M.B y s))) :=
  b.calmAt lo ((b.layout.below w (.inr e)).1.trans (b.bound w)) ((b.layout.leaf w e).root n) images

theorem root_width (w : y < F.width) (e : In F y s) (n : NoIn F s y)
    (lo : k.P ≤ M.B y s) : width k (M.B y s) = 0 := by
  have hi := (b.layout.below w (.inr e)).1.trans (b.bound w)
  apply calm_width (F := F) (M := M) (y := y) b.block lo (b.room hi)
  · rw [b.row (b.block.pos.trans_le lo) hi]
    exact (b.layout.leaf w e).root n
  intro x l
  have z := b.zero (l.trans w)
  exact ⟨z.starA (by omega), z.site⟩

theorem copy_edge (e : Qedge X i j) (lo : k.P ≤ j) (hi : j < X.length) (z : width k j = 0) :
    Qedge (out k) (k.φ i) (k.φ j) := by
  have p := (Exact.inserted_edge b.block lo (b.room hi) (b.edge e hi)).last
  rwa [z, Nat.add_zero] at p

end Cut

variable {k : Block} {K c d : ℕ} {F : TreeBook.Frame} {M : Marks} {X : Diagram} {a t : Row}
  (h : AtBlock k) (g : Layout K F X M) (pref : X.dropLast <+: k.X.dropLast)
  (last : M.B (F.width-1) F.limit < X.length) (root : c < F.width)
include h g pref last root

theorem Cut.horizontal (adj : Adj F c a d) (start : k.A = M.B c a)
    (pivot : k.P = M.A c (Row.bump a d)) : Cut k K F X M c := by
  have hi := g.pair root adj.next
  have l := g.head root (.inl adj.leaf)
  refine ⟨h,g,pref,last,root,?_,?_,?_⟩
  · rw [start]
    exact (l.trans (g.leaf root adj.leaf).pair.second.lt).le
  · rw [pivot]
    rcases adj.next with e|e
    · exact (hi.second.lt.trans (g.toSite root (.inr rfl) (.inr e) (g.frame.bounded root e)).1).le
    rw [e]
  intro s e low high
  rw [start] at low
  rw [pivot] at high
  have prev : s < Row.bump a d := by
    rcases lt_trichotomy s (Row.bump a d) with f|f|f
    · exact f
    · exact (high.ne (congrArg (M.A c) f)).elim
    rcases adj.next with n|n
    · exact (high.not_ge (hi.second.lt.trans (g.toSite root (.inl e) (.inr n) f).1).le).elim
    exact ((g.frame.bounded root e).not_gt (n ▸ f)).elim
  rcases (adj.toTail.maximal e prev).eq_or_lt with rfl|j
  · exact (low.not_gt (g.leaf root e).pair.second.lt).elim
  have u := (g.leaf root e).pair.second.lt.trans (g.toSite root (.inl adj.leaf) (.inr e) j).1
  exact (low.not_gt (u.trans (g.leaf root adj.leaf).pair.second.lt)).elim

theorem Cut.vertical (leaf : In F c t) (start : k.A = M.B c 0) (pivot : k.P = M.A c t)
    (middle : ∀ ⦃s⦄, In F c s → s < t →
      Qedge (out k) (k.φ (M.prior F c s)) (k.φ (M.A c s))) : Cut k K F X M c := by
  have p := (g.leaf root leaf).pair
  refine ⟨h,g,pref,last,root,start.ge,?_,?_⟩
  · rw [pivot]
    exact (p.second.lt.trans (g.toSite root (.inr rfl) (.inr leaf) (g.frame.bounded root leaf)).1).le
  intro s e _ high
  rw [pivot] at high
  have lt : s < t := by
    rcases lt_trichotomy s t with f|rfl|f
    · exact f
    · exact (lt_irrefl _ high).elim
    exact (high.not_ge (p.second.lt.trans (g.toSite root (.inl e) (.inr leaf) f).1).le).elim
  have q := (g.leaf root e).pair.first
  have bound : M.A c s < X.length := high.trans_le p.first.bound
  have u := (q.initial (List.dropLast_prefix X) (by rw [List.length_dropLast]; omega)).lift
    (pref.trans (List.dropLast_prefix _))
  rw [Exact.width_eq u, (middle e lt).inner]
  rfl

#print axioms Cut
#print axioms Cut.Zero
#print axioms Cut.room
#print axioms Cut.row
#print axioms Cut.edge
#print axioms Cut.bound
#print axioms Cut.star_bound
#print axioms Cut.site_le
#print axioms Cut.high
#print axioms Cut.late
#print axioms Cut.early
#print axioms Cut.early_boundary
#print axioms Cut.send
#print axioms Cut.zero
#print axioms Cut.calmAt
#print axioms Cut.calmA
#print axioms Cut.calmB
#print axioms Cut.root_width
#print axioms Cut.copy_edge
#print axioms Cut.horizontal
#print axioms Cut.vertical
end R5TriQuiet

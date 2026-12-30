import R5SeriesFigureZeroNew

/-! 同步定位高位局部指标的首个分歧。这里没有假设两侧整秩相等。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Zero
open R5Translator (EqualRank)
open BTBMS (Forest)
variable {K j r i n : ℕ} {p q s t : Data}

structure Located (K j r : ℕ) (s p : Data) : Prop where
  left : Window K j r s p
  right : ∃ v, Window K j r (v,s.2) p ∧ EqualRank v s.2

theorem flat_index (a : Roof K j r p) : Index K (flat j r p) := by
  rw [flat];split
  · next h => exact .matched (a.bare h).matched
  exact (short_good (a.good.pre a.wide)).1

theorem lift_window (a : Index K s) {v : List ℕ} (w : Window K j r (v,s.2) p) (e : EqualRank v s.2) :
    Located K j r s p := by
  obtain ⟨l,h⟩ := w.ord e
  have g := w.roof.good
  have u := (g.pre w.roof.wide).rank
  have k : (cut p j).1 < v := by
    refine (w.front.symm.trans_le (pre_le _ _)).lt_of_ne ?_
    intro f
    have b := prefix_len w.roof
    rw [f] at b;exact w.long.ne b.symm
  have b := ((short_good (g.pre w.roof.wide)).1.lt a).mpr ((lt u e).mp k)
  have m := (a.lt (short_good g).1).mpr h
  refine ⟨⟨w.roof,le_of_not_gt (fun d => l.not_gt ((a.lt (flat_index w.roof)).mp d)),m,?_⟩,v,w,e⟩
  by_contra! y
  have d := All.take_le m.le (j+2);rw [List.take_of_length_le y] at d;exact b.not_ge d

theorem locate (a : Short K s) (l : (Ord.Jk (K+1)).val.val ≤ s.2) :
    Good K s ∨ ∃ j r p, Located K j r s p := by
  obtain ⟨u,x,rfl,b⟩ := real a
  obtain ⟨v,rfl⟩ := R5WEquality.iso.surjective x
  have e : EqualRank v.val.val (R5WEquality.iso v).val.val :=
    ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso v).symm⟩
  rcases divide ((band_iff (p:=raw v (R5WEquality.iso v)) e K).mpr ⟨l,b.2⟩) with g|⟨j,r,p,w⟩
  · have t : raw u (R5WEquality.iso v) = raw v (R5WEquality.iso v) :=
      Prod.ext ((b.1.equal (short_good g).1).mpr rfl) rfl
    exact .inl (t.symm ▸ g)
  exact .inr ⟨j,r,p,lift_window b.1 w e⟩

theorem Located.both (w : Located K j r s p) (a : Index K s) :
    ∃ x, Window K j r (s.1,x) p ∧ EqualRank s.1 x := by
  obtain ⟨u,_,rfl,_⟩ := a
  have v := w.left
  exact ⟨(R5WEquality.iso u).val.val,⟨v.roof,v.low,v.high,v.long⟩,_,_,rfl,rfl,
    (R5HighIntegrate.rank R5WEquality.iso u).symm⟩

theorem Located.sync (w : Located K j r s p) (a : Index K s) :
    indexY s.1 = j ∧ indexB s.2 = j ∧ stopY s.1 = offset j r ∧ stopB s.2 = offset j r := by
  obtain ⟨_,b,e⟩ := w.both a
  obtain ⟨_,d,f⟩ := w.right
  exact ⟨(b.indices e).1,(d.indices f).2,(b.stops e).1,(d.stops f).2⟩

theorem Located.complete (w : Located K j r s p) (a : Index K s) (h : 0 < r) :
    (spanY s.1 = s.1.length ↔ Occupied K j r p s) ∧ (spanB s.2 = width s ↔ Occupied K j r p s) := by
  have f := w.left.roof
  obtain ⟨u,b,e⟩ := w.both a
  obtain ⟨v,d,m⟩ := w.right
  constructor
  · refine ⟨fun eq => ?_,fun g => (g.whole f h).1⟩
    have z := (b.complete e h).2.mp eq
    have y : (s.1,u) = s := Prod.ext rfl (((Index.matched (z.matched f h)).equal a).mp rfl)
    exact y ▸ z
  refine ⟨fun eq => ?_,fun g => (g.whole f h).2⟩
  have z := (d.complete m h).2.mp ((d.complete m h).1.mpr eq)
  have y : (v,s.2) = s := Prod.ext (((Index.matched (z.matched f h)).equal a).mpr rfl) rfl
  exact y ▸ z

theorem Located.zero (w : Located K j 0 s p) (a : Index K s) : Occupied K j 0 p s ↔ Clean s.1 := by
  obtain ⟨v,d,m⟩ := w.right
  obtain ⟨l,h⟩ := (window_iff w.left.roof m).mp d
  exact occupied_iff w.left.roof a l h

end R5Series.Figure.Gate.Zero

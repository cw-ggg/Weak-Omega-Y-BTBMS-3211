import R5TriFrameChain

namespace R5TriFrame
open OmegaY YNext YNext.TreeBook IBLP IBLP.WF030 IBLP.Shift
open scoped Classical
noncomputable section
variable {K x y z d n i j m p q v c : ℕ} {F : Frame} {X Y : Diagram} {M : Marks} {s t : Row}

structure Kept (X Y : Diagram) (n : ℕ) : Prop where
  bound : n ≤ Y.length
  eq : ∀ i, 0 < i → i ≤ n → line Y i = line X i

namespace Kept
variable (h : Kept X Y n)
include h

theorem edge (e : Qedge X x y) (l : y ≤ n) : Qedge Y x y :=
  ⟨e.lt,l.trans h.bound,by rw [h.eq _ (Nat.zero_lt_of_lt e.lt) l,e.father]⟩

theorem fan (a : Fan X q p v d c) (pos : 0 < v) (b : v + (d-1) ≤ n) :
    Fan Y q p v d c := by
  have z := h.eq _ pos (by omega)
  refine ⟨by rw [z,a.pts],by rw [z,a.period],a.space,?_⟩
  intro i l u
  rw [h.eq _ (by omega) (by omega)]
  exact a.siblings i l u

theorem extra {q p v : ℕ → ℕ} (a : Extra X M q p v y d c)
    (pos : 0 < v y) (b : c ≤ n+1) (e : v y ≤ n) : Extra Y M q p v y d c := by
  rcases a with a|⟨x,l,w⟩
  · exact .inl (h.fan a pos (by have := a.space; omega))
  exact .inr ⟨x,l,by rw [h.eq _ pos e];exact w⟩

theorem pair (a : PairAt F X M y s) (b : M.B y s ≤ n) : PairAt F Y M y s := by
  have t := a.second.lt.le.trans b
  exact ⟨h.edge a.first t,h.edge a.second b,by rw [h.eq _ (Nat.zero_lt_of_lt a.first.lt) t];exact a.calm⟩

theorem star (a : Star F X M y) (b : M.starB y ≤ n) : Star F Y M y := by
  have t := a.second.lt.le.trans b
  exact ⟨h.edge a.first t,h.edge a.second b,by rw [h.eq _ (Nat.zero_lt_of_lt a.first.lt) t];exact a.calm,
    h.extra a.extra (Nat.zero_lt_of_lt a.second.lt) (Nat.succ_le_succ b) b⟩

theorem leaf (a : Layout K F X M) (w : y < F.width) (r : In F y s)
    (b : M.B y F.limit ≤ n) : Leaf F Y M y s := by
  have l := a.leaf w r
  have t := (a.below w (.inr r)).1.le.trans b
  have eb := h.eq _ (Nat.zero_lt_of_lt l.pair.second.lt) t
  have ea := h.eq _ (Nat.zero_lt_of_lt l.pair.first.lt) (l.pair.second.lt.le.trans t)
  refine ⟨h.pair l.pair t,fun x g => by rw [ea,eb];exact l.parent x g,
    fun z => by rw [eb];exact l.root z,?_⟩
  intro z u d f p j e
  have c := l.fan z u d f p j e
  have g := (a.pair w e.next).second.lt
  have k : M.B y (s.bump j) ≤ M.B y F.limit := by
    rcases e.next with m|m
    · exact (a.below w (.inr m)).1.le
    rw [m]
  exact h.fan c (Nat.zero_lt_of_lt l.pair.second.lt) (c.space.le.trans (g.le.trans (k.trans b)))

theorem layout (a : Layout K F X M) (p : IBLP.Path IBLP.D Y)
    (b : ∀ ⦃y⦄, y < F.width → M.B y F.limit < M.starA y ∧ M.starA y ≤ n) :
    Layout K F Y M := by
  have t {y} (w : y < F.width) := (b w).1.le.trans (b w).2
  refine ⟨p,a.frame,a.width,fun _ _ w e => h.leaf a w e (t w),?_,?_,?_⟩
  · intro y w
    have l := a.boundary w
    exact ⟨h.pair l.pair (t w), h.extra l.extra (Nat.zero_lt_of_lt l.pair.second.lt)
      ((b w).2.trans (Nat.le_succ _)) (t w)⟩
  · intro y w
    have l := (a.gap (Nat.lt_succ_self _) w).1
    exact h.star (a.star w) (l.le.trans ((a.below w (.inl rfl)).1.le.trans (t w)))
  intro x y l w
  have g := a.gap l w
  have u := (a.below w (.inl rfl)).1.le.trans (t w)
  exact ⟨g.1,g.2.change (fun i e q => h.eq _ e (q.trans u)) (u.trans h.bound)⟩
end Kept

theorem Star.shorten (h : Star F X M y) : Star (shorten F n) X M y :=
  ⟨h.first,h.second,h.calm,h.extra⟩

theorem PairAt.shorten (h : PairAt F X M y s) : PairAt (shorten F n) X M y s :=
  ⟨h.first,h.second,h.calm⟩

theorem Cells.shorten {r : Line} (h : Cells F M x y s r) : Cells (shorten F n) M x y s r :=
  ⟨h.large,h.head,h.left,h.right⟩

theorem fromShort (h : Adj (shorten F n) y s d) : Adj F y s d :=
  ⟨⟨h.leaf,h.stop⟩,h.next⟩

theorem short_sound (a : TreeBook.Sound F K) (b : n ≤ F.width) :
    TreeBook.Sound (shorten F n) K := by
  have o : (shorten F n).Ordered := by
    refine ⟨fun _ _ w => a.positive (lt_of_lt_of_le w b),
      fun _ _ w => a.bounded (lt_of_lt_of_le w b),?_,?_,?_,?_⟩
    · intro x y s e
      exact ⟨(a.shape e.1).1,e.2,(a.shape e.1).2.2⟩
    · intro x y s t e m l
      exact ⟨a.lower e.1 m l,e.2⟩
    · intro x y z s e f
      exact ⟨a.chain e.1 f.1,f.2⟩
    intro x y z s t e f l q
    have u := a.common e.1 f.1 l q
    exact ⟨⟨u.1,(a.shape f.1).1.trans f.2⟩,u.2,f.2⟩
  refine ⟨o,fun _ w => a.first (lt_of_lt_of_le w b),
    fun _ _ _ w => a.height (lt_of_lt_of_le w b),?_⟩
  intro y s w t
  obtain ⟨d,l,e⟩ := a.follow (lt_of_lt_of_le w b) t
  exact ⟨d,l,⟨e.leaf,e.stop⟩,e.next⟩

theorem Layout.takeColumns (a : Layout K F X M) (pos : 0 < n) (b : n ≤ F.width) :
    Layout K (TreeBook.shorten F n) X M := by
  refine ⟨a.path,short_sound a.frame b,pos,?_,fun _ w =>
    let c := a.boundary (lt_of_lt_of_le w b); ⟨c.pair.shorten,c.extra⟩,
    fun _ w => (a.star (lt_of_lt_of_le w b)).shorten,fun _ _ e w => a.gap e (lt_of_lt_of_le w b)⟩
  intro y s w t
  change y < n at w
  have l := a.leaf (w.trans_le b) t
  have e : ∀ z, (TreeBook.shorten F n).arrow s z y ↔ F.arrow s z y :=
    fun _ => ⟨fun p => p.1,fun p => ⟨p,w⟩⟩
  refine ⟨l.pair.shorten,?_,
    fun p => l.root ((NoIn.congr e).mp p),fun p u d r m j g => l.fan ((NoIn.congr e).mp p) u d r m j (fromShort g)⟩
  intro x p
  obtain ⟨u,v⟩ := l.parent x ((MaxIn.congr e).mp p)
  exact ⟨⟨u.toCells.shorten,u.pivot,u.center⟩,
    ⟨v.toCells.shorten,v.last,v.pivot,fun d q => v.center d (fromShort q)⟩⟩

theorem Layout.shorten (a : Layout K F X M) (_f : Strict F K) (pos : 0 < n) (b : n ≤ F.width) :
    Layout K (TreeBook.shorten F n) X M := a.takeColumns pos b

theorem Work.closeColumns {H : Frame} (w : Work K H X m) (pos : 0 < n) (b : n < H.width) :
    ∃ Y, IBLP.Path X Y ∧ R Y < R X ∧ Full K (shorten H n) Y := by
  obtain ⟨M,a,v,t⟩ := w
  have l : n-1 < H.width-1 := by omega
  have u : H.width-1 < H.width := by omega
  have lt := (a.gap l u).1.trans ((a.below u (.inl rfl)).1.trans t.terminal.1)
  let z := M.starB (n-1)
  let Y := X.take z
  have sub : Y <+: X := List.take_prefix _ _
  have len : Y.length = z := (List.length_take).trans (min_eq_left lt.le)
  have k : Kept X Y z := ⟨len.ge,fun _ p e => (lineInitial sub (e.trans_eq len.symm) p).symm⟩
  have path := IBLP.Path.ofPrefix sub
  have h := a.star (show n-1+1 < H.width by omega)
  refine ⟨Y,path,proper_lt (sound030.ofPath a.path) sub ?_,M,
    k.layout (a.takeColumns pos b.le) (a.path.trans path) ?_,k.star h.shorten le_rfl,len.symm⟩
  · exact fun e => lt.ne (len.symm.trans (congrArg List.length e))
  intro y e
  change y < n at e
  have s := a.star (show y+1 < H.width by omega)
  refine ⟨s.first.lt,s.second.lt.le.trans ?_⟩
  rcases (show y ≤ n-1 by omega).eq_or_lt with rfl|q
  · exact le_rfl
  have g := (a.gap q (show n-1 < H.width by omega)).1
  exact (g.trans ((a.below (by omega) (.inl rfl)).1.trans (h.first.lt.trans h.second.lt))).le

theorem close {H : Frame} (_p : IBLP.Path IBLP.D X) (_f : Strict H K)
    (pos : 0 < n) (b : n < H.width) (w : Work K H X m) :
    ∃ Y, IBLP.Path X Y ∧ R Y < R X ∧ Full K (shorten H n) Y := w.closeColumns pos b

end
end R5TriFrame

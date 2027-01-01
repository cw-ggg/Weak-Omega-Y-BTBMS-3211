import R5ZLetterMove

/-! 无 2 的标准单根词。整根分列就是相对强代表。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Z.Failure (Local)
variable {A B : Table} {s t : Expr} {x i : ℕ}

structure NoTwo (s : Expr) : Prop where
  wide : 1 < len s
  single : 1 ∉ s.val.tail
  high : 2 ∉ s.val

theorem NoTwo.tall (u : NoTwo s) (l : 0 < i) (w : i < len s) : TallAt (code s) 0 G i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    let t := Dynamics.take s (i+1)
    have f : len t = i+1 := List.length_take.trans (min_eq_left w)
    have r : Same (code t) (code s) (i+1) := by
      unfold t;rw [code_take];exact take_same _ _
    have read (m : ℕ) (e : t.val = t.val.take i ++ [m]) : s.val[i] = m := by
      change s.val.take (i+1) = (s.val.take (i+1)).take i ++ [m] at e
      rw [List.take_take,min_eq_left (Nat.le_succ i),List.take_succ_eq_append_getElem w] at e
      exact (List.cons.inj (List.append_cancel_left e)).1
    rcases split_last (code t) i with b|⟨g,j,p⟩
    · apply False.elim;apply u.single
      rw [← read 1 (R5Global.last_blank f b)]
      have v : i-1 < s.val.tail.length := by rw [List.length_tail];unfold len at w;omega
      have y := List.getElem_mem v
      simpa only [List.getElem_tail,Nat.sub_add_cancel l] using y
    have v := (r (Nat.lt_succ_self _)).mp p.bit
    rcases Nat.eq_zero_or_pos j with rfl|m
    · rcases (minG p.bit).eq_or_lt with rfl|b
      · exact (u.high ((read 2 (peak_value f p)) ▸ List.getElem_mem w)).elim
      exact .here v b
    exact (ih j p.left m (p.left.trans w)).trans (.inr (touch v))

theorem tall_down {a : ℕ} {h : Addr} (v : TallAt A 0 G x) (p : A.Peak x h a) :
    p.down G 0 x := by
  rcases Nat.eq_zero_or_pos a with rfl|l
  · apply p.edge_iff.mpr
    refine ⟨Loc.head _ _ _,?_⟩
    obtain ⟨i,k,b,y,rfl|⟨g,t⟩⟩ := v
    · exact y.trans_le (p.high b).1
    exact (minG t).trans_lt (p.above t (lt b))
  have y : A G 0 x := by
    obtain ⟨i,k,b,_,rfl|⟨g,t⟩⟩ := v
    · exact lower b (Loc.head _ _ _) (minG b)
    exact Table.trans (lower b (Loc.head _ _ _) (minG b)) t (minG t)
  exact (p.left_iff l).mpr ((branch p.bit l (minG p.bit)).mp y)

theorem Split.upper (u : Split A B 0 G x) (o : A.Ordered) (w : TallAt A 0 G x) : Upper B := by
  have d := u.division o w
  intro j y z
  rw [u.width] at z
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have b : G < bare 1 0 := Addr.tip_left _ Nat.one_pos _ _
  rcases (show i ≤ x by omega).eq_or_lt with rfl|r
  · obtain ⟨_,_,_,l,p,q,f⟩ := u.lower
    have t : q.down (bare 1 0) 1 (i+1) := f.carry (Nat.lt_succ_self _) (tall_down w p)
    rcases lt_or_ge 1 l with k|k
    · exact ⟨_,_,q.bit,k.le,.inl k⟩
    exact ⟨_,_,((q.right_iff k).mp t).1,le_rfl,.inr b⟩
  have a : 0 < i := by omega
  obtain ⟨_,v⟩ := (w.earlier o a r.le).path
  have g : A G 0 i := Table.lower v (Loc.head _ _ _) (minG v)
  exact ⟨bare 1 0,1,d.slide.carry r g,le_rfl,.inr b⟩

theorem Split.domain (u : Split A B 0 G x) (o : A.Ordered) (w : TallAt A 0 G x)
    (v : A.Regular) : Domain B := by
  have t := u.upper o w
  have f := u.cut
  have y : Local A 0 := fun ⦃_ _ _⦄ _ b => v b
  refine ⟨u.ordered,by rw [u.width];omega,?_,t,u.local_copy o w y⟩
  have z : Linked B 0 B.n := by
    apply R5Global.zero_link
    intro i l b e
    rcases (show 1 ≤ i from l).eq_or_lt with rfl|r
    · exact e u.link
    obtain ⟨_,_,g,_⟩ := t r b
    exact e g
  intro g i j _ a b c
  obtain rfl : i = 0 := by omega
  refine ⟨fun m => ⟨le_antisymm (u.cap ?_) (minG m),rfl⟩,?_⟩
  · rcases b.eq_or_lt with rfl|l
    · exact m
    by_contra e
    obtain ⟨_,_,p,q,_⟩ := u.ordered l Nat.one_pos m e
    omega
  rintro ⟨rfl,_⟩;exact z b c

def OpenRoot (s t : Expr) := ∃ x, Split (code s) (code t) 0 G x

theorem open_exists (u : NoTwo s) : ∃! t, OpenRoot s t := by
  obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (by have := u.wide;omega : len s ≠ 0)
  have f := u.tall (i:=x) (by have := u.wide;omega) (by omega)
  obtain ⟨B,v,_⟩ := split_exists (code_order _) ((code_n _).trans w) f (Loc.head _ _ _)
  obtain ⟨t,rfl⟩ := v.ordered.represent
  refine ⟨t,⟨_,v⟩,?_⟩
  rintro r ⟨i,a⟩
  obtain rfl := Nat.succ.inj (a.left.symm.trans v.left)
  exact code_injective (a.unique v)

theorem open_iff (u : NoTwo s) (v : Generated s) :
    OpenRoot s t ↔ Strong t ∧ Relative t ∧ normal t = s := by
  have sound : ∀ {r}, OpenRoot s r → Strong r ∧ Relative r ∧ normal r = s := by
    rintro r ⟨x,b⟩
    have f := u.tall b.cut (by rw [←code_n,b.left];omega)
    have m := b.domain (code_order _) f ((return_iff _).mpr v)
    exact ⟨m.strong,m.valid,(normal_iff _ _).mpr ⟨v,(b.rank f).symm⟩⟩
  refine ⟨sound,?_⟩
  rintro ⟨g,k,e⟩
  obtain ⟨r,b,_⟩ := open_exists u
  obtain ⟨y,l,z⟩ := sound b
  rwa [unique g.toThin k y.toThin l ((equal_iff _ _).mp (e.trans z.symm))]

theorem NoTwo.epsilon (u : NoTwo s) (v : Generated s) : Epsilon s := by
  obtain ⟨t,b,_⟩ := open_exists u
  obtain ⟨m,_,rfl⟩ := (open_iff u v).mp b
  exact m.image
end R5Z.Letter

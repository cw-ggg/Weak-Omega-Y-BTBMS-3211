import R5ELimitRank
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.ELimit
open Eps
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Zero (Clean)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5PointAnchor (code bare duo)
open BTBMS (Forest)
open Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_le epsilonAbove_fixed)
open scoped Ordinal
open Beyond (Inner strip Check)
open Powers (Basis Door)
variable {K n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {a o v : Ordinal.{0}}

open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Global.Level (Slice)
open R5Global.Exponents (Shift)
open Figure.Gate.Fall (Over)
open Grid (Stamp)
variable {A B : Table} {i j : ℕ}

theorem flatten (c : Over K A B) (u : 2 ≤ i) (e : A G i B.n) :
    ∃ C, Over K C B ∧ C.Peak B.n G i := by
  induction A using Table.wellFounded.transGen.induction with
  | h A ih =>
    obtain ⟨g,j,q⟩ := (split_last A B.n).resolve_left (fun f => f e)
    have m := (c.slice.cross (by decide : 0 < 1)).active q u e
    rcases (minG q.bit).eq_or_lt with rfl|l
    · rcases (show i ≤ j from (q.high e).2 rfl).eq_or_lt with rfl|k
      · exact ⟨_,c,q⟩
      exact ih _ (q.desc c.size) (c.lower q m) ((q.left_iff k).mpr ((Table.branch q.bit k le_rfl).mp e))
    exact ih _ (q.desc c.size) (c.lower q m) ((q.lower_iff l).mpr e)

theorem digit (e : Over K A (board s)) (b : Stamp A (board s).n 2 2) :
    ∃ t, board t = A ∧ t.val.val = s.val.val ++ [4] := by
  obtain ⟨t,rfl⟩ := e.slice.real
  have w : len t.val = (board s).n+1 := (code_n _).symm.trans e.size
  have v := b.peak.left
  have g : Figure.Digit.Base t.val := fun {_ _} h => (e.slice.cross (by decide : 0 < 1) (Table.lt h) le_rfl h).1
  have u := Figure.All.initial w b g
  rw [Figure.Gate.top_two e.slice.attached (v.trans b.peak.bound)] at u
  have k : OmegaY.Expansion.Dynamics.take t.val (board s).n = s.val := by apply code_injective;rw [code_take];exact e.front
  change t.val.val.length = _ at w
  have q := Figure.All.take_digit (by omega : (board s).n < t.val.val.length)
  rw [← w,List.take_length,u,show t.val.val.take (board s).n = _ from congrArg Subtype.val k] at q
  exact ⟨_,rfl,q⟩

theorem adjacent (e : Over K A (board s)) (b : Stamp A (board s).n 2 2)
    (u : Over K B A) (k : B G (board s).n A.n) : OnY K (raw s x) := by
  obtain ⟨y,rfl,f⟩ := digit e b
  have l := b.peak.left
  obtain ⟨C,c,h⟩ := flatten u l.le k
  obtain ⟨t,rfl⟩ := c.slice.real
  have w : len t.val = (board y).n+1 := (code_n _).symm.trans c.size
  have a := Figure.Affine.base w (by omega : 0 < (board s).n) h
  have v : OmegaY.Expansion.Dynamics.take t.val (board y).n = y.val := by apply code_injective;rw [code_take];exact c.front
  have o : t.val.val.take (board y).n = y.val.val := congrArg Subtype.val v
  rw [← Figure.Affine.num_take _ h.left,o,f,show Figure.Affine.num (s.val.val ++ [4]) (board s).n = 4 by rw [board,code_n,len,Figure.Affine.num,List.getElem?_concat_length];rfl] at a
  change t.val.val.length = _ at w
  have q := Figure.All.take_digit (by omega : (board y).n < t.val.val.length)
  rw [← w,List.take_length,a,o,f,List.append_assoc] at q
  exact ⟨_,q,c.slice⟩

theorem fromRoot (e : Over K A (board s)) (v : 2 < i) (w : i+1 < (board s).n)
    (b : Stamp (board s) i 2 2) (a : A G i (board s).n) : OnY K (raw s x) := by
  obtain ⟨C,c,h⟩ := flatten e v.le a
  have y : board s G i (i+1) := by
    apply (c.same w).mpr
    obtain ⟨t,rfl⟩ := c.slice.real
    by_contra d
    obtain ⟨j,_,l,m,_⟩ := code_order t.val w (Nat.lt_succ_self _) h.bit d
    omega
  have p := c.lower h v.le
  have q := Stamp.pop h (b.same (c.same h.left))
  have m := (Grid.roll h v 0).carry (Nat.le_succ _) (by rw [term_zero,c.front];exact w)
    (by change 1 ≤ i;omega : G.size ≤ i) (by rw [term_zero,c.front];exact y : term h 0 G i (i+1))
  rw [push_at,Nat.add_sub_of_le h.left.le,show i+1+((board s).n-i)=h.down.n by rw [h.down_n];omega] at m
  apply adjacent p q (B:=(term h 1).take (h.down.n+1)) _ (take_bit.mpr ⟨Nat.lt_succ_self _,m⟩)
  have t : h.down.n < (term h 1).n := by rw [h.down_n,term_n,border,one_mul];omega
  exact ⟨Shift.cut (Shift.term_slice c.slice c.size h v.le _) (by rw [h.down_n];omega),
    by rw [take_n,min_eq_left t],by rw [take_take _ (Nat.le_succ _),h.down_n,R5Global.Power.lower]⟩

open R5Global.Exponents.Tier (changeY)

theorem promote (c : OnY K (raw s x)) (l : 2 ≤ s.val.val.length) (b : ∀ u : List ℕ, s.val.val ++ u < Layers.limit K) :
    OnY (K+1) (Powers.shift K (raw s x)) := by
  obtain ⟨t,e,d⟩ := c
  have w : index t < Y K := by
    apply (local_le d).trans_lt
    rw [core,Y,R5Global.less,e,R5PointWeak.y_values];exact b [4,5]
  obtain ⟨u,v,h,f⟩ := realize w
  obtain rfl := (identify h.one d f).symm
  have y := Exponents.win h.two (h.rank.symm.trans_lt (w.trans (Layers.bound _)))
  refine ⟨_,(Exponents.Tier.raw y h.words).trans ?_,h.two⟩
  change changeY (K+1) t.val.val = changeY (K+1) s.val.val ++ [4,5]
  change t.val.val = s.val.val ++ [4,5] at e
  rw [e,changeY,changeY,List.drop_append_of_le_length l,List.append_assoc]

theorem high {g : Addr} (a : 1 ≤ n ∧ n ≤ K+1+9) (l : n+1 ≤ K+1+9)
    (q : (board (R5Series.high (K+1) n a)).Peak 5 g 4) (d : Grid.H ≤ g) :
    OnY (K+1) (Powers.shift K (raw (R5Series.high (K+1) n a) x)) := by
  apply promote
  · obtain ⟨h,i,p,b⟩ := high_lower (K:=K+1) (s:=n) (by omega) a
    obtain rfl := (high_four_more _ p (show p.down.Peak 5 g 4 by rw [b];exact q) d).1
    let y := R5Series.high (K+1) n a
    have m : (board y).n = 6 := high_size a
    have c : Slice K (board y) := ⟨⟨_,rfl⟩,high_2 _,high_four_attach _ q⟩
    have v : Stamp (board y) 4 2 2 := by
      refine ⟨le_rfl,le_rfl,(high_four_edges a).mpr (.inl ⟨rfl,.inr rfl⟩),
        (high_four_edges a).mpr (.inr ⟨rfl,rfl⟩),?_⟩
      intro h i t;rcases (high_four_edges a).mp t with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> simp
    have w : Slice K (board (R5Series.high (K+1) (n+1) (by omega))) :=
      ⟨⟨_,rfl⟩,high_2 _,high_four_attach _ p⟩
    have u : term p 1 = board y := by rw [← b,← Power.lower p,take_long (by rw [term_n])]
    have o : Over K (term p 2) (board y) :=
      ⟨Shift.term_slice w (high_size _) p (by decide) _,by rw [m,unit_width],by rw [m,unit_head _ p 1,u]⟩
    have z : term p 2 G 5 6 := (Grid.roll p (by decide) 1).carry (by decide : 4 ≤ 5)
      (by rw [u,m];decide) (by decide) (by rw [u];exact Table.lower q.bit (Loc.of_bit
        ((c.attached le_rfl (by decide) (by decide) (by rw [m];decide : 4 < (board y).n)).mpr ⟨rfl,rfl⟩)) (minG q.bit) : term p 1 G 4 5)
    have z' : board y G 4 5 := by
      exact Table.lower q.bit (Loc.of_bit ((c.attached le_rfl (by decide) (by decide) (by rw [m];decide : 4 < (board y).n)).mpr ⟨rfl,rfl⟩)) (minG q.bit)
    exact fromRoot o (by decide) (by rw [m];decide) v (by rw [m];exact Table.trans ((o.same (by rw [m];decide : 5 < (board y).n)).mp z') z)
  · rw [high_val];exact Nat.le_succ_of_le (by decide : 2 ≤ 5)
  intro u;rw [high_val];exact .cons (.cons (.rel (by decide : 2 < 3)))

end R5Global.Layers.ELimit

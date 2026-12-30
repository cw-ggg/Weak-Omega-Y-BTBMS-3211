import R5PowersColumns
/-! 所有先前位置均带同一二层边时，末位可降成双头。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Global.Layers.Powers
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series.Figure.Gate.Fall (Over)
open R5Series.Grid (Stamp H)
open R5Global.Exponents (Shift Twins)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
noncomputable section
variable {A B : Table} {K i n : ℕ} {s : GeneratedExpr}

def Space (K : ℕ) (B : Table) := ∃ A, Over K A B ∧ Stamp A B.n 2 2

theorem space (c : Over K A B) (z : ∀ i, 2 < i → i < B.n → B H 2 i)
    (e : A H 2 B.n) : Space K B := by
  induction A using Table.wellFounded.transGen.induction with
  | h A ih =>
    obtain ⟨g,i,p⟩ := (split_last A B.n).resolve_left (fun d => d e)
    have u := (c.slice.cross (by decide : 0 < 1)).active p le_rfl e
    rcases (p.high e).1.eq_or_lt with rfl|l
    · rcases u.eq_or_lt with rfl|u
      · have w : p.down G 2 B.n := p.edge_iff.mpr ⟨Loc.of_bit
          ((c.slice.attached le_rfl (by decide) le_rfl (p.left.trans p.bound)).mpr ⟨rfl,rfl⟩),
          Addr.tip_left _ (by decide : 0 < 2) _ _⟩
        obtain ⟨h,a,q⟩ := (split_last p.down B.n).resolve_left (fun d => d w)
        have d := c.lower p le_rfl
        have r := (d.slice.cross (by decide : 0 < 1)).active q le_rfl w
        rcases r.eq_or_lt with rfl|r
        · refine ⟨_,c,.of_basic ⟨p,le_rfl,w,?_⟩ (c.slice.cross (by decide))⟩
          intro g j b m
          have l := ((p.right_iff b).mp m).2
          have g0 := (Grid.dichotomy (d.slice.cross (by decide)) (by have := p.left;omega) m l.le).resolve_right l.ne
          have h0 := (Grid.dichotomy (d.slice.cross (by decide)) (by have := p.left;omega) q.bit
            ((p.right_iff le_rfl).mp q.bit).2.le).resolve_right ((p.right_iff le_rfl).mp q.bit).2.ne
          exact ⟨g0,(q.high m).2 (g0.trans h0.symm)⟩
        exact ih _ ((q.desc d.size).trans (p.desc c.size)) (d.lower q r.le)
          ((q.left_iff r).mpr ((d.same q.left).mp (z _ r q.left)))
      exact ih _ (p.desc c.size) (c.lower p u.le) ((p.left_iff u).mpr ((c.same p.left).mp (z _ u p.left)))
    exact ih _ (p.desc c.size) (c.lower p u) ((p.lower_iff l).mpr e)

theorem copy_space {g : Addr} (a : Level.Slice K A) (w : A.n = 6) (p : A.Peak 5 g 4)
    (b : p.down = B) (z : ∀ i, 2 < i → i < B.n → B H 2 i) : Space K B := by
  have n : B.n = 6 := by rw [← b,p.down_n]
  have m : (term p 2).take B.n = B := by
    rw [n,unit_head A p 1,← b,← Power.lower p,take_long (by rw [term_n])]
  refine space (A:=term p 2) ⟨Shift.term_slice a w p (by decide) _,by rw [unit_width,n],m⟩ z ?_
  rw [n]
  obtain ⟨i,u,v,f⟩ := R5Series.inherited p (by decide : 4 ≤ 4) (by decide : 4 ≤ 6) (by decide : 6 < border 5 4 2)
  apply (f (by decide)).mpr
  have t := z i (by omega) (by omega);rw [← b] at t
  have h : p.down.take 5 H 2 i := take_bit.mpr ⟨v,t⟩
  rw [Power.pre p le_rfl] at h;exact (take_bit.mp h).2

theorem room {g : Addr} (a : 1 ≤ n ∧ n ≤ K+1+9) (l : n+1 ≤ K+1+9)
    (q : (board (high (K+1) n a)).Peak 5 g 4) (d : H ≤ g) : Space K (board (high (K+1) n a)) := by
  obtain ⟨h,i,p,b⟩ := high_lower (K:=K+1) (s:=n) (by omega) a
  obtain rfl := (high_four_more _ p (show p.down.Peak 5 g 4 by rw [b];exact q) d).1
  refine copy_space ⟨⟨_,rfl⟩,high_2 _,high_four_attach _ p⟩ (high_size _) p b ?_
  intro i u v
  rw [high_size] at v
  have t : board (high (K+1) n a) H 2 4 := (high_four_edges a).mpr (.inr ⟨rfl,rfl⟩)
  rcases (show i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl|rfl|rfl
  · rw [high_pre a (by decide : 3 < 5),← take_same _ _ (by decide : 3 < 4),begin4 (by omega : 1 ≤ K+2)]
    exact Table.lower (y_high (by omega : 1 ≤ K+2)).bit (Loc.head _ _ _)
      ((bare_mono 2).monotone (Nat.zero_le _))
  · exact t
  exact Table.trans t q.bit d

theorem eight_space (K : ℕ) : Space K (board (eight (K+1))) := by
  exact room (n:=8) (by omega) (by omega) (eight_peak _) (Addr.tip_left _ (by decide : 2 < 4) _ _).le

theorem nine_space (K : ℕ) : Space K (board (R5Series.nine (K+1))) := by
  exact room (n:=9) (by omega) (by omega) (nine_peak _) (Addr.tip_left _ (by decide : 2 < 4) _ _).le

theorem unit_space (a : s.val.val = (Figure.Gate.unit K).1) : Space K (board s) := by
  let y := Twins.ground K
  have m : (board s).n = 3 := by rw [board,code_n,len,a];rfl
  have e : (board y).take (board s).n = board s := by
    rw [m,board,← code_take];apply congrArg OmegaY.Normalization.Scale.code;apply Subtype.ext
    change y.val.val.take 3 = _
    rw [a,show y = OmegaY.PTO.child (R5PointWeak.y (K+2)) 1 from rfl,
      R5PointWeak.Seam.first (by omega : 1 ≤ K+2)];rfl
  refine space (A:=board y) ⟨Twins.base4 K,by rw [m,Twins.ground_size],e⟩ (by intros;omega) ?_
  rw [m];exact (Twins.three (Twins.base4 K) (Twins.ground_peak K) le_rfl).mpr ⟨rfl,.inr ⟨0,Nat.zero_le _,rfl⟩⟩

theorem transport (a : Space K (board s)) (l : ∀ y : GeneratedExpr,
    Level.Slice K (board y) → y.val.val.take (board s).n = s.val.val → Exponents.index y < Y K) :
    ∃ t : GeneratedExpr, Level.Slice (K+1) (board t) ∧ Exponents.index t = Exponents.index s ∧
    t.val.val = Exponents.Tier.changeY (K+1) s.val.val ∧ Space (K+1) (board t) := by
  obtain ⟨A,d,p⟩ := a
  obtain ⟨y,rfl⟩ := d.slice.real
  have w : OmegaY.Expansion.Dynamics.take y.val (board s).n = s.val := by
    apply code_injective;rw [code_take];exact d.front
  obtain ⟨u,v,b,e⟩ := realize (l y d.slice (congrArg Subtype.val w))
  obtain rfl := identify b.one d.slice e
  let t : GeneratedExpr := ⟨_,v.property.take (board s).n⟩
  have h : board t = (board v).take (board s).n := code_take _ _
  have q := b.take p.peak.left.le
  rw [d.front,← h] at q
  have n := q.size
  have lt : Exponents.index s < Y K := by
    apply l _ q.one;rw [board,code_n,len,List.take_length]
  have win := Exponents.win q.two (q.rank.symm.trans_lt (lt.trans (Layers.bound _)))
  refine ⟨_,q.two,q.rank.symm,Exponents.Tier.raw win q.words,board v,
    ⟨b.two,by rw [← n,← b.size,d.size],by rw [← n];exact h.symm⟩,?_⟩
  rw [← n];refine ⟨le_rfl,le_rfl,(b.same le_rfl).mp p.low,(b.same le_rfl).mp p.high,?_⟩
  intro g i r
  rcases lt_or_ge i 2 with f|f
  · exact .inl ⟨(b.two.cross (by decide : 0 < 1) f p.peak.left.le r).1,f.le⟩
  exact p.limit ((b.same f).mpr r)

end
end R5Global.Layers.Powers

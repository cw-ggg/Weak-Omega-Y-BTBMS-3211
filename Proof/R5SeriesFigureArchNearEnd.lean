import R5SeriesFigureArchExact

/-! 紧邻时整个相邻完整像区间由非增指标闭段和 ε 段穷尽。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}

theorem next_cols (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) :
    cols (pack j r p (bump q)) = cols (pack j r p q) ++ [R5PointAnchor.bare (r+1)] := by
  obtain ⟨y,x,rfl,k⟩ := anchor a0 g
  obtain ⟨u0,b0,rfl,d1⟩ := Zero.real d0
  obtain ⟨_,_,t0,_⟩ := Zero.real d1.bump
  rw [t0,cols,cols,pack,pack,raw,raw,raw,place_code k,place_code k,
    last_blank (Zero.bump_rank t0),Socket.out_snoc,Socket.port_nil,TBMS.Native.Expr.columns]

theorem before_next (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q)
    (v : Rest r i (pack j r p q) t) : t.2 < (pack j r p (bump q)).2 := by
  obtain ⟨_,h,e⟩ := v.col
  apply (All.prior_iff _ _).mp
  rw [next_cols a0 g d0]
  exact All.before (i:=width (pack j r p q)) (by rw [width,List.take_left];exact v.right) h
    (by rw [width,List.getElem?_concat_length]) e

theorem early (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2) (h : Near j r p)
    (e : Real K t) (k : t.2 < (pack j r p (bump q)).2) : t.2 < (peak (pack j r p q)).2 := by
  have u := immediate a0 g d0 l h
  obtain ⟨n,y⟩ := u.cofinal e k;exact y.trans (u.stack.inside n)

theorem earlier (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2) (h : Near j r p)
    (e : Real K t) : t.2 < (pack j r p (bump q)).2 ↔ t.2 < (peak (pack j r p q)).2 :=
  ⟨early a0 g d0 l h e,fun u => u.trans (before_bump a0 g d0 l)⟩

theorem all_near (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2)
    (h : Near j r p) (e : Real K t) (k : (pack j r p q).2 ≤ t.2) (u : t.2 < (pack j r p (bump q)).2) :
    ∃! c : List Data × Data × ℕ, Seat K j r p q c.1 c.2.1 ∧
      (row c.2.1 c.2.2).2 ≤ t.2 ∧ t.2 < (four (row c.2.1 c.2.2)).2 :=
  unique a0 g d0 l e k (early a0 g d0 l h e u)

theorem near_index (a0 : Zero.Located K j r t p) (g : 0 < r) (d0 : Index K t) (h : Near j r p) :
    t.2 < (peak (slice t)).2 := by
  obtain ⟨k,l,u,_⟩ := Fall.index d0 a0 g
  obtain ⟨_,_,_,v⟩ := Fall.dissect d0 a0 g
  rcases v with f|f
  · have m := marked a0.left.roof g k l
    rw [u];apply (congrArg Prod.snd (f.symm.trans u)).trans_lt;exact ((Cycle.inside m 0).2).trans (crest_lt _).2
  rw [u] at f ⊢
  exact early a0.left.roof g k l h (.inr d0) (before_next a0.left.roof g k f)

theorem near_whole (a0 : Window K j r t p) (g : 0 < r) (d0 : EqualRank t.1 t.2) (h : Near j r p) :
    t.2 < (peak (slice t)).2 := by
  obtain ⟨m,l,u⟩ := a0.index d0 g
  have k : Short K (body t) := ⟨m,l.trans (All.double a0.roof.good).below⟩
  obtain ⟨_,_,_,v⟩ := a0.dissect d0 g
  rcases v with f|f
  · have m0 := marked a0.roof g k l
    rw [u];apply (congrArg Prod.snd (f.symm.trans u)).trans_lt;exact ((Cycle.inside m0 0).2).trans (crest_lt _).2
  rw [u] at f ⊢
  exact early a0.roof g k l h (.inl d0) (before_next a0.roof g k f)

end R5Series.Figure.Gate.Arch

import R5SeriesFigureArchWalk

/-! 依次取不增指标，取得任意实际点所在的相邻 ε 段。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}

def Reaches (K : ℕ) (s b t : Data) := ∃ q n, Short K q ∧ q.2 < b.2 ∧ t.2 < (iterate s q n).2

theorem before_bump (a : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2) :
    (peak (pack j r p q)).2 < (pack j r p (bump q)).2 := by
  have e : cols (pack j r p (bump q)) = cols (pack j r p q) ++ [R5PointAnchor.bare (r+1)] := by
    obtain ⟨y,x,rfl,k⟩ := anchor a g
    obtain ⟨u0,b0,rfl,d1⟩ := Zero.real d0
    obtain ⟨_,_,t0,_⟩ := Zero.real d1.bump
    rw [t0,cols,cols,pack,pack,raw,raw,raw,place_code k,place_code k,
      last_blank (Zero.bump_rank t0),Socket.out_snoc,Socket.port_nil,TBMS.Native.Expr.columns]
  rw [← All.prior_iff,peak_cols,Fall.four_cols,List.append_assoc,e]
  apply All.prior.prepend
  rw [List.cons_append,List.nil_append,All.prior,List.map_cons,TBMS.Native.lexRun,All.below_bare g]

theorem first_reaches (u : Roof K j r p) (g : 0 < r) (m0 : Short K q) (l : q.2 < p.2)
    (e : Real K t) (h : t.2 < (peak (pack j r p q)).2) :
    Reaches K (pack j r p q) (boundAt j r p q) t := by
  have f := marked u g m0 l
  unfold boundAt;split
  · have lt0 := h.trans (before_bump u g m0 l)
    obtain ⟨n,k⟩ := (immediate u g m0 l ‹_›).cofinal e lt0
    exact ⟨q,n,m0,(to_bump m0 m0).mpr le_rfl,k⟩
  obtain ⟨_,d0,t0,_,v0⟩ := (high f ‹_›).above f e h
  exact ⟨_,1,d0.cap,t0,v0⟩

theorem reaches_next (v : Zone K s b) (e : Real K t) (a0 : (Wave.peak s).2 ≤ t.2)
    (h : Reaches K s b t) : ∃ q, Short K q ∧ q.2 < b.2 ∧ (roof s q).2 ≤ t.2 ∧
    Reaches K (roof s q) (bump q) t := by
  obtain ⟨q,n,f,u,k⟩ := h
  have v0 := (v.allows f u).head
  rcases le_or_gt (roof s q).2 t.2 with y|y
  · refine ⟨_,f,u,y,q,n,f,(to_bump f f).mpr le_rfl,?_⟩
    rw [shift];exact k.trans ((v.allows f u).order (Nat.lt_succ_self _))
  obtain ⟨c,f0,u0,l0,j0⟩ := minimal v0 e a0 y
  have d0 := succ (v0.down f0.bump (bump_le f0 f u0)) f0
  obtain ⟨i0,i1⟩ := d0.cofinal e j0
  exact ⟨_,f0,u0.trans u,l0,c,i0,f0,(to_bump f0 f0).mpr le_rfl,i1⟩

theorem reached_pre (v : Zone K s b) (l : s.2 ≤ t.2) (h : Reaches K s b t) :
    (cols t).take (width s) = cols s := by
  obtain ⟨q,n,f,u,k⟩ := h
  obtain ⟨cs,c0⟩ := (v.allows f u).pre n
  have z0 : (cut (iterate s q n) (width s)).2 = s.2 := by
    apply All.cols_inj;rw [cols_cut,← c0,Figure.width,List.take_left]
  have p0 := ((All.cut_le k.le _).trans_eq z0).antisymm ((All.full s le_rfl).symm.trans_le (All.cut_le l _))
  rw [← cols_cut];exact congrArg (fun x => (R4Validity.enc x).columns) p0

theorem partition (v : Zone K s b) (e : Real K t) (l : s.2 ≤ t.2) (h : Reaches K s b t) :
    ∃ ls z n, Walk s b ls z ∧ (∀ q ∈ ls, Short K q) ∧ (row z n).2 ≤ t.2 ∧ t.2 < (four (row z n)).2 := by
  induction w : width t - width s using Nat.strong_induction_on generalizing s b with
  | h i ih =>
    rcases lt_or_ge t.2 (Wave.peak s).2 with p0|p0
    · obtain ⟨_,u0⟩ := Cycle.ordinary e
      obtain ⟨n,u1⟩ := v.jump.cofinal u0 p0
      have r0 : (row s 0).2 ≤ t.2 := by rw [row_zero];exact l
      obtain ⟨m,h0,h1⟩ := Cycle.locate_nat (f:=fun n => (row s n).2) r0 ⟨n+1,u1.trans_lt (v.jump.step _)⟩
      exact ⟨[],_,m,.stay _ _,by simp,h0,by rw [← row_succ];exact h1⟩
    obtain ⟨q,d0,h0,p1,r0⟩ := reaches_next v e p0 h
    have v0 := v.enter d0 h0
    have eq := congrArg List.length (reached_pre v0 p1 r0)
    rw [List.length_take] at eq
    change min (width (roof s q)) (width t) = width (roof s q) at eq
    have ti : width t - width (roof s q) < i := by rw [roof_width] at eq ⊢;omega
    obtain ⟨ls,z,n,m0,m1,x⟩ := ih _ ti v0 p1 r0 rfl
    refine ⟨q::ls,z,n,.more h0 m0,?_,x⟩
    intro c c0;rcases List.mem_cons.mp c0 with rfl|g
    · exact d0
    exact m1 _ g

theorem split (u : Roof K j r p) (g : 0 < r) (m0 : Short K q) (l : q.2 < p.2)
    (e : Real K t) (h : (pack j r p q).2 ≤ t.2) (k : t.2 < (peak (pack j r p q)).2) :
    ∃ ls z n, Walk (pack j r p q) (boundAt j r p q) ls z ∧ (∀ c ∈ ls, Short K c) ∧
      (row z n).2 ≤ t.2 ∧ t.2 < (four (row z n)).2 :=
  partition (initial_zone u g m0 l) e h (first_reaches u g m0 l e k)

end R5Series.Figure.Gate.Arch

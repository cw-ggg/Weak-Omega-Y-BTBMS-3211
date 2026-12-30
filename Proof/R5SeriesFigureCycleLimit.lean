import R5SeriesFigureCycleRank

/-! 全部有限组与第二级上确界。入口占去第一组时，真实孩子从第零组算起。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Cycle
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (child code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Nest (Matched)
open Fall (Mark four Floor)
open Wave (peak row row_zero row_succ row_one)
open R5Translator (EqualRank)
variable {K j r n m : ℕ} {y v w : GeneratedExpr} {x z t : Cut} {p q s : Data}

def offset (j r : ℕ) (s : Data) := if Tight j r s then 0 else 1

theorem iterate_zero (s : Data) : iterate s 0 = s := rfl

theorem iterate_one (s : Data) : iterate s 1 = peak s := rfl

theorem shift (s : Data) (n : ℕ) : iterate (peak s) n = iterate s (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ,ih,iterate_succ s (n+1)]

theorem blocks (b : Mark K j r p s) (n : ℕ) : Jump K (iterate s n) := by
  rcases entry b with h|h
  · exact h.jump n
  cases n with
  | zero => exact Wave.bound_pair b
  | succ n => rw [← shift];exact h.jump n

theorem order (b : Mark K j r p s) : StrictMono (fun n => (iterate s n).2) :=
  strictMono_nat_of_lt_succ (fun n => (blocks b n).bottom_peak)

theorem children (b : Mark K j r p s) (n : ℕ) : next (limit j r s) n = iterate s (n+offset j r s) := by
  unfold limit offset;split
  · rename_i h;rw [Nat.add_zero];exact (immediate b h).children _
  rename_i h;rw [← shift];exact (delayed b h).children _

theorem under (b : Mark K j r p s) (n : ℕ) : (iterate s n).2 < (limit j r s).2 := by
  obtain ⟨y,t,e,_⟩ := upper b
  have h : code t ≠ .nil := by
    have u := (Index.matched (upper b)).positive
    rw [e] at u
    intro d;change 0 < (code t).columns.length at u;rw [d,TBMS.Native.Expr.columns] at u;contradiction
  have g := children b n
  rw [e,raw_next] at g
  exact ((order b).monotone (Nat.le_add_right n (offset j r s))).trans_lt (by
    rw [← g,e];exact (Nest.rank_lt _ _).mp (R5PointAnchor.smaller h _))

theorem low (b : Mark K j r p s) : (limit j r s).2 < p.2 := by
  apply (lt (upper b).rank b.roof.good.rank).mp
  unfold limit;split
  · exact ((immediate_eq b ‹_›).1.window b.roof b.pos).high
  obtain ⟨_,d,e,_⟩ := b.expansion
  apply lt_trans _ (d.window b.roof b.pos).high
  rw [e,crest,top,peak,List.append_assoc]
  exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.rel b.height) s.1)

theorem short (b : Mark K j r p s) : Short K (limit j r s) :=
  ⟨.matched (upper b),(low b).trans (All.double b.roof.good).below⟩

theorem below (b : Mark K j r p s) (n : ℕ) : Short K (iterate s n) :=
  ⟨.matched (blocks b n).matched.1,(under b n).trans (short b).2⟩

theorem price (b : Mark K j r p (raw v z)) (n : ℕ) :
    ∃ u d, iterate (raw v z) n = raw u d ∧ R d = jump^[n] (R z) := by
  induction n with
  | zero => exact ⟨v,z,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨w,t,h,d⟩ := ih
    have m := blocks b n
    rw [h] at m
    obtain ⟨_,_,g,e⟩ := m.next_rank
    exact ⟨_,_,by rw [iterate_succ,h,g],by rw [e,d,Function.iterate_succ_apply']⟩

theorem rank (b : Mark K j r p s) : ∃ v z y t, s = raw v z ∧ limit j r s = raw y t ∧
    (∀ n, R (child t n) = jump^[n+offset j r s] (R z)) ∧ R t = ⨆ n : ℕ, jump^[n] (R z) := by
  obtain ⟨v,z,rfl,_⟩ := b.limit
  obtain ⟨y,t,e,l⟩ := upper b
  have h (n : ℕ) : R (child t n) = jump^[n+offset j r (raw v z)] (R z) := by
    obtain ⟨_,_,g,f⟩ := price b (n+offset j r (raw v z))
    have k := children b n;rw [e,raw_next,g] at k
    obtain ⟨rfl,rfl⟩ := Nest.raw_inj k;exact f
  refine ⟨v,z,y,t,rfl,e,h,le_antisymm (le_of_forall_lt fun o u => ?_) (Ordinal.iSup_le fun n => ?_)⟩
  · obtain ⟨q,d⟩ := lowerAt u
    obtain ⟨n,b0⟩ := R5PointAnchor.cofinal (d.trans_lt u)
    let i := n+offset j r (raw v z)
    obtain ⟨_,_,f,k⟩ := price b (i+1)
    have a := order b (Nat.lt_succ_self i)
    have c := children b n;rw [e,raw_next] at c
    change (iterate (raw v z) (n+offset j r (raw v z))).2 < (iterate (raw v z) (i+1)).2 at a
    rw [← c,f] at a
    exact ((d.symm.trans_le b0).trans_lt ((Nest.rank_lt _ _).mpr a)).trans_le
      (k.trans_le (Ordinal.le_iSup (fun k : ℕ => jump^[k] (R z)) (i+1)))
  obtain ⟨_,_,f,k⟩ := price b n
  have d := under b n;rw [f,e] at d
  exact k.symm.trans_le ((Nest.rank_lt _ _).mpr d).le

end R5Series.Figure.Gate.Cycle

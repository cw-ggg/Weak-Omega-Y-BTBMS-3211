import R5SeriesFigureArchMinimal

/-! 无界长的闭段路径。首段受原上界约束，其后指标依次不增。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}

def boundAt (j r : ℕ) (p q : Data) : Data := if Near j r p then bump q else peak (pack j r p q)

inductive Walk : Data → Data → List Data → Data → Prop
  | stay (s b : Data) : Walk s b [] s
  | more {s b q t : Data} {ls : List Data} (l : q.2 < b.2)
      (next : Walk (roof s q) (bump q) ls t) : Walk s b (q::ls) t

structure Zone (K : ℕ) (s b : Data) : Prop where
  one : (unit K).2 < b.2
  allows : ∀ {q}, Short K q → q.2 < b.2 → Stack K s q

theorem to_bump (u : Short K p) (v : Short K q) : p.2 < (bump q).2 ↔ p.2 ≤ q.2 := by
  obtain ⟨_,_,rfl,_⟩ := Zero.real u
  obtain ⟨_,_,rfl,w⟩ := Zero.real v
  obtain ⟨_,_,e,_⟩ := Zero.real w.bump
  rw [e]
  simp only [raw]
  rw [← Nest.rank_lt,Zero.bump_rank e,Order.lt_succ_iff]
  exact not_lt.symm.trans ((Nest.rank_lt _ _).not.trans not_lt)

theorem Stack.zone (h : Stack K s q) : Zone K s (bump q) := by
  have m0 := h.head.cap
  exact ⟨(to_bump (short_unit _) m0).mpr (unit_le m0),fun l u => h.lower l ((to_bump l m0).mp u)⟩

theorem Zone.jump (h : Zone K s b) : Cycle.Jump K s := (h.allows (short_unit _) h.one).head.jump

theorem Zone.enter (h : Zone K s b) (a0 : Short K q) (l : q.2 < b.2) : Zone K (roof s q) (bump q) :=
  (h.allows a0 l).tail.zone

theorem initial_zone (a0 : Roof K j r p) (g : 0 < r) (d0 : Short K q) (l : q.2 < p.2) :
    Zone K (pack j r p q) (boundAt j r p q) := by
  have v0 := marked a0 g d0 l
  unfold boundAt;split
  · exact (immediate a0 g d0 l ‹_›).stack.zone
  have h := high v0 ‹_›
  have u := (unit_le d0).trans (start a0 g d0 l).1.le
  exact ⟨u.trans_lt (((Cycle.inside v0 0).2).trans (crest_lt _).2),fun m0 l0 => far_stack v0 h m0 l0⟩

theorem roof_len (h : Short K q) (s : Data) : (roof s q).1.length+1 = s.1.length + q.1.length := by
  have g := (Zero.lower h).1
  rw [roof,four,List.length_append,List.length_append,List.length_map,List.length_drop,List.length_singleton];omega

theorem roof_width (s q : Data) : width (roof s q) = width s + 1 + width q := by
  rcases q with ⟨_,⟨_⟩⟩
  have g : (four s).2.cols.length = width s+1 := by rw [four,BTBMS.Tree.cols,List.length_append,Nest.Floor.wide];rfl
  rw [Nest.Floor.wide,roof,placeB,BTBMS.Tree.cols,List.length_append,List.take_of_length_le g.le,g,List.length_map,
    Nest.Floor.wide,BTBMS.Scan.shift,BTBMS.Tree.map,BTBMS.Tree.cols,BTBMS.Scan.treeMapCols_eq_map,List.length_map,Nest.Floor.wide];rfl

theorem roof_pre (s q : Data) : s.1 <+: (roof s q).1 := by rw [roof,four,List.append_assoc];exact List.prefix_append _ _

theorem Walk.pre (w : Walk s b ls t) : s.1 <+: t.1 := by
  induction w with
  | stay => exact List.prefix_rfl
  | more _ _ ih => exact (roof_pre _ _).trans ih

theorem Walk.zone (w : Walk s b ls t) (v : Zone K s b) (d0 : ∀ q ∈ ls, Short K q) : ∃ c, Zone K t c := by
  induction w with
  | stay => exact ⟨_,v⟩
  | more l _ ih => exact ih (v.enter (d0 _ List.mem_cons_self) l) fun q h => d0 q (List.mem_cons_of_mem _ h)

end R5Series.Figure.Gate.Arch

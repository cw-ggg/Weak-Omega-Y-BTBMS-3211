import R5SeriesFigureAnchorRun

/-! 新程序覆盖 Lanes 和 Stems。秩一指标恢复任意末单头，原有单出口直接使用混合指标。 -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace R5Series.Figure.Gate
open R5WReselectReview (Cut)
open R5PointAnchor (code child smaller increasing Live)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Translator (EqualRank ports lanes stems)
open Ordinal
variable {K j r i n : ℕ} {p q s t : Data} {v : GeneratedExpr} {x z : Cut}

theorem unit_value (K : ℕ) : ∃ z : Cut, (unit K).2 = z.val.val ∧ R z = 1 := by
  obtain ⟨z,e,q,_⟩ := Nest.Floor.one_exists K
  refine ⟨_,R4Validity.enc_injective ?_,q⟩
  change R4Validity.enc (.node ([] ++ [[]])) = code z
  rw [e,R4Validity.enc_snoc,show R4Validity.enc (.node []) = .nil from R4Validity.enc_empty];rfl

theorem Roof.lower (a : Roof K j r p) (h : 0 < r) : (unit K).2 < p.2 := by
  obtain ⟨y,x,rfl,b⟩ := anchor a h
  obtain ⟨z,e,f⟩ := unit_value K
  rw [e]
  apply (Nest.rank_lt _ _).mp
  have t : 0 < R (child x 1) := zero_le.trans_lt (increasing b.active (by decide : 0 < 1))
  rw [f,← zero_add (1 : Ordinal.{0}),← Order.succ_eq_add_one]
  exact (Order.succ_le_iff.mpr t).trans_lt (smaller b.ne _)

theorem Roof.terminal (a : Roof K j r p) (h : 0 < r) : pack j r p (unit K) = All.erase p j := by
  have l := a.lower h
  have b : Occupied K j r p (pack j r p (unit K)) := ⟨_,(short_unit _).1,l,rfl⟩
  have w := ((b.window a h).positive h).1
  have u := length_pack a h (short_unit _).1 l
  change _ = j+3 at u
  rw [List.take_of_length_le (by omega)] at w
  exact Prod.ext w (((b.matched a h).rank.identify (a.bare h).matched.rank).mp w)

theorem End.piece (t : End K j p) : Piece K false p := by
  obtain ⟨r,q,a,h,rfl⟩ := t;rw [← a.terminal h];exact .port a h .unit (a.lower h)

theorem lanes_subset (s : Full p) : Success p := by
  rcases s with ⟨_,a⟩|⟨_,_,a⟩
  · exact (Piece.good (δ:=false) a).pair
  exact a.piece.pair

theorem old_roof (a : Last j p) (k : tierY p.1 = K) : Roof K j (j-1) p ∧ 0 < j-1 := by
  obtain ⟨m,s⟩ := a.path
  obtain rfl : m = K := s.good.tier.1.symm.trans k
  exact ⟨⟨s.good,a.wide,a.len,a.mark⟩,by have := a.wide;omega⟩

theorem prior_pack (a : Last j p) (k : tierY p.1 = K) (d : Nest.Block K true q) (l : q.2 < p.2) :
    Nest.plug j p q = pack j (j-1) p q := by
  obtain ⟨f,h⟩ := old_roof a k
  have u := (Nest.inner_insert a k d.inner l).1.rank
  have v := (occupy f h (short_block d).1 l).1.rank
  exact Prod.ext rfl ((u.identify v).mp rfl)

theorem stems_subset (s : Nest.Floor.Full p) : Success p := by
  rcases s with ⟨k,t⟩|b
  · cases t with
    | figure g => exact (Piece.good (δ:=false) g.good).pair
    | row n => exact (Piece.good (δ:=false) (row_good _ _)).pair
    | cap =>
      rw [← Nest.Floor.start_single,← Nest.Power.zero_row]
      exact lanes_subset (.inr (Old.dom ⟨_,_,.start _,rfl⟩))
    | attach a k d l =>
      obtain ⟨f,h⟩ := old_roof a k
      rw [prior_pack a k d l]
      exact (Piece.port (δ:=false) f h (.block d) l).pair
  cases b with
  | tip a => exact lanes_subset (.inr (Old.dom ⟨_,_,a,rfl⟩))
  | repeatAt a n => exact (Piece.good (δ:=false) (Nest.Floor.repeats a n).2).pair

theorem inherits (s : List ℕ) (x : BTBMS.Forest) (a : lanes.toOrdinary s = some x ∨ stems.toOrdinary s = some x) :
    Success (s,x) := by
  rcases a with a|a
  · exact lanes_subset ((full_graph _ _).mp a)
  exact stems_subset ((Nest.Floor.full_graph _ _).mp a)

end R5Series.Figure.Gate

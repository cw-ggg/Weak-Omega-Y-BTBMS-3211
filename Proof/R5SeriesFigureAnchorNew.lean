import R5SeriesFigureAnchorIntersect

/-! 在每个正父号上界下都严格扩域。先给任意指标接一空列，再代换，所得两侧都被两个旧程序拒绝。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank lanes stems ports Translation)
open R5PointAnchor (child smaller code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Nest (Block)
open BTBMS (Forest)
variable {K k j r i n : ℕ} {p q s t : Data}

theorem width_bump (p : Data) : width (bump p) = width p + 1 := by
  rw [Nest.Floor.wide,Nest.Floor.wide,bump,BTBMS.Tree.cols,List.length_append];rfl

theorem bump_cols (p : Data) : cols (bump p) = cols p ++ [.nil] := by
  rw [cols,cols,bump,R4Validity.columns,R4Validity.columns,BTBMS.Tree.cols,List.map_append];rfl

theorem Index.positive (a : Index K p) : 0 < width p := by
  obtain ⟨v,z,rfl,l,_⟩ := a
  by_contra! t
  have v : (code z).columns = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero t)
  exact l.ne' (R5PointAnchor.rank_nil (TBMSY.BTBMS.NER.Raw.Scope.cols_inj v))

theorem no_block (a : Index K q) : ¬ Block k true (bump q) := by
  intro h
  obtain ⟨v,z,e,t⟩ := h.inner
  have d : R5PointAnchor.Ready (cols (bump q)) := by rw [e];exact t.ready
  obtain ⟨_,cs,b,f⟩ := d
  rw [bump_cols] at b
  have l := a.positive
  have m : (cols q) ≠ [] := List.ne_nil_of_length_pos l
  cases j : cols q with
  | nil => contradiction
  | cons c ds =>
    rw [j,List.cons_append] at b
    rw [← (List.cons.inj b).2] at f
    have t' := f .nil (by simp) 0 2 (by decide);contradiction

theorem bump_not_unit (a : Index K q) : bump q ≠ unit k := by
  intro h
  have d := congrArg width h
  rw [width_bump,Nest.Floor.wide (unit k)] at d
  change width q + 1 = 1 at d;have := a.positive;omega

theorem under_bump (a : Roof K j r p) (h : 0 < r) (d : Index K q) (l : q.2 < p.2) :
    (bump q).2 < p.2 := by
  obtain ⟨v,x,rfl,u⟩ := anchor a h
  obtain ⟨t,z,rfl,_⟩ := d
  obtain ⟨s,b⟩ := lowerAt (increase u.active ((Nest.rank_lt _ _).mpr l))
  have e : (bump (raw t z)).2 = s.val.val := by
    apply R4Validity.enc_injective
    change R4Validity.enc (.node (z.val.val.cols ++ [[]])) = _
    rw [R4Validity.enc_snoc,show BTBMS.Tree.node z.val.val.cols = z.val.val by cases z.val.val;rfl]
    exact (last_blank b).symm
  rw [e]
  exact (Nest.rank_lt _ _).mp (b.trans_lt (increase u.active ((Nest.rank_lt _ _).mpr l)))

def Refused (v : Translation) (p : Data) := v.toOrdinary p.1 = none ∧ v.toWeak p.2 = none

theorem refused (v : Translation) (e : EqualRank p.1 p.2) (h : v.toOrdinary p.1 ≠ some p.2) : Refused v p := by
  constructor
  · by_contra b;obtain ⟨x,t⟩ := Option.ne_none_iff_exists'.mp b
    exact h (t.trans (congrArg some ((e.identify (v.sound t)).mp rfl).symm))
  by_contra b;obtain ⟨s,t⟩ := Option.ne_none_iff_exists'.mp b
  have f := (v.inverse _ _).mpr t
  have z : p.1 = s := (e.identify (v.sound f)).mpr rfl
  exact h (by rw [z];exact f)

def Added (p : Data) := Success p ∧ Refused lanes p ∧ Refused stems p

theorem fresh (a : Roof K j r p) (h : 0 < r) (d : Piece K true q) (l : q.2 < p.2) :
    Added (pack j r p (bump q)) := by
  have g := under_bump a h d.short.1 l
  have k := (Piece.succ d).short.1
  have u := Piece.port (δ:=false) a h (.succ d) g
  have t := u.matched.rank
  have z := (show Occupied K j r p (pack j r p (bump q)) from ⟨_,k,g,rfl⟩).window a h
  have o := (unpack a h k g).2.2.2.2.1
  refine ⟨u.pair,refused _ t (fun v => ?_),refused _ t (fun v => ?_)⟩
  · have b := ((z.endpoint t h).mp ((full_graph _ _).mp v)).2
    exact bump_not_unit d.short.1 (o.symm.trans b)
  have b := ((z.from_stems t h).mp ((Nest.Floor.full_graph _ _).mp v)).2.2
  rw [o] at b;exact b.elim (bump_not_unit d.short.1) (no_block d.short.1)

end R5Series.Figure.Gate

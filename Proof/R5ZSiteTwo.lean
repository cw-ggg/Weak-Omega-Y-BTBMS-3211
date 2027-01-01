import R5ZSiteTwoCut

/-! 实际原生正规式上的双向检查与精确接受初段。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZSiteTwo
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZRenameBT (least)
open Site (transportY transportB)
open Weak (Word)
open BTBMS (Forest)
open R5Translator (Translation EqualRank)
open R5Z.Roots (raw)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)

def out := transportY firstY
def back := transportB firstB

theorem within {x : Word} {y : Forest} (h : Fixed Y x)
    (e : weak.convert out R5ZSupportBT.joinLetters x = some y) : Y.score x < bound := by
  rw [weak_step.equation _ _ h] at e
  obtain ⟨_,t,_⟩ := Option.map_eq_some_iff.mp e
  apply (cut_leaf h).mp
  intro d m
  obtain ⟨b,_,u⟩ := Table.memberLeft (Table.map_iff.mp t) m
  exact R5ZSiteTwo.onlyY ((words.valid h).2.1 _ m) u

theorem necessary {x : Word} {y : Forest} (e : checkY out x = some y) :
    ∃ s : GeneratedExpr, raw s = x ∧ Restricted weak Codec.words SY x := by
  unfold checkY at e
  split at e
  · next h =>
    obtain ⟨s,rfl⟩ := (Weak.valid_iff _).mp h
    obtain ⟨_,k,_⟩ := Option.map_eq_some_iff.mp e
    refine ⟨s,rfl,?_⟩
    intro z i
    obtain ⟨t,r⟩ := accepts.mp ⟨_,k⟩ z i
    have n : Fixed Y z := (supported (Direct.read s).1 _ i).1
    exact (cut_leaf n).mpr (within n r)
  contradiction

theorem graph (x : Word) (y : Forest) :
    checkY out x = some y ↔ EqualRank x y ∧ Y.score x < bound := by
  constructor
  · intro e
    obtain ⟨s,rfl,h⟩ := necessary e
    exact ⟨(letters.cut_graphY ycut bcut s h y).mp e,by rw [y_score];exact (cut_raw s).mp h⟩
  rintro ⟨⟨s,t,rfl,rfl,k⟩,v⟩
  rw [y_score] at v
  exact (letters.cut_graphY ycut bcut s ((cut_raw s).mpr v) _).mpr ⟨s,t,rfl,rfl,k⟩

theorem inverse (x : Word) (y : Forest) :
    checkY out x = some y ↔ checkBT out back y = some x := by
  refine ⟨fun e => ?_,fun e => (checked.mp e).2⟩
  obtain ⟨s,rfl,h⟩ := necessary e
  obtain ⟨t,k,_,_,i⟩ := letters.cut_checkY ycut bcut s h
  obtain rfl := Option.some.inj (e.symm.trans k)
  exact i

def program : Translation where
  toOrdinary := checkY out
  toWeak := checkBT out back
  sound e := ((graph _ _).mp e).1
  inverse := inverse

theorem reverse_graph (y : Forest) (x : Word) :
    program.toWeak y = some x ↔ EqualRank x y ∧ B.score y < bound := by
  rw [← program.inverse]
  have e (w : EqualRank x y) : Y.score x = B.score y := by
    obtain ⟨s,t,rfl,rfl,i⟩ := w
    rw [y_score,b_score,i]
  exact (graph _ _).trans (and_congr_right (fun w => by rw [e w]))

theorem blocked : program.toOrdinary endY = none ∧ program.toWeak endB = none := by
  constructor
  · cases e : program.toOrdinary endY with
    | none => rfl
    | some y => exact (lt_irrefl _ ((graph _ _).mp e).2).elim
  cases e : program.toWeak endB with
  | none => rfl
  | some x => exact (right_edge.not_lt ((reverse_graph _ _).mp e).2).elim

theorem left (s : GeneratedExpr) : Y.score (raw s) < bound ↔ raw s < endY := by
  obtain ⟨t,_,e,_⟩ := edge
  rw [bound,← e,y_score,y_score,R5Global.less]

theorem right (t : Cut) : B.score t.val.val < bound ↔ t.val.val < endB := by
  obtain ⟨_,s,_,e,_⟩ := edge
  rw [← right_edge,← e,b_score,b_score,R5TriProbe.compare]

theorem forward (x : Word) (y : Forest) :
    program.toOrdinary x = some y ↔ EqualRank x y ∧ x < endY := by
  apply (graph x y).trans
  apply and_congr_right
  rintro ⟨s,_,rfl,_⟩
  exact left s

theorem backward (y : Forest) (x : Word) :
    program.toWeak y = some x ↔ EqualRank x y ∧ y < endB := by
  apply (reverse_graph y x).trans
  apply and_congr_right
  rintro ⟨_,t,_,rfl,_⟩
  exact right t

theorem acceptsY (x : Word) : (∃ y, program.toOrdinary x = some y) ↔
    (∃ s : GeneratedExpr, raw s = x) ∧ x < endY := by
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨⟨s,_,i,_⟩,l⟩ := (forward _ _).mp e
    exact ⟨⟨s,i⟩,l⟩
  rintro ⟨⟨s,rfl⟩,l⟩
  have t := (left s).mpr l
  rw [y_score] at t
  obtain ⟨y,h,_⟩ := letters.cut_checkY ycut bcut s ((cut_raw s).mpr t)
  exact ⟨_,h⟩

theorem acceptsB (y : Forest) : (∃ x, program.toWeak y = some x) ↔
    (∃ t : Cut, t.val.val = y) ∧ y < endB := by
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨⟨_,t,_,i,_⟩,l⟩ := (backward _ _).mp e
    exact ⟨⟨t,i⟩,l⟩
  rintro ⟨⟨t,rfl⟩,l⟩
  have h := (right t).mpr l
  rw [b_score] at h
  obtain ⟨_,e,_⟩ := letters.cut_checkBT ycut bcut t ((cut_rawB t).mpr h)
  exact ⟨_,e⟩

theorem accepts_leavesY (s : Y.point) : (∃ y, program.toOrdinary (Y.raw s) = some y) ↔
    ∀ z ∈ leaves (Codec.words.read (Y.raw s)).term, z < endY := by
  rw [acceptsY,leaves_lt Codec.words_ok Named.words_order edge_fixed]
  exact and_iff_right ⟨s,rfl⟩

theorem accepts_leavesB (t : B.point) : (∃ x, program.toWeak (B.raw t) = some x) ↔
    ∀ z ∈ leaves (Codec.forests.read (B.raw t)).term, z < endB := by
  rw [acceptsB,leaves_lt Codec.forests_ok Named.forests_order (right_fixed edge edge_fixed)]
  exact and_iff_right ⟨t,rfl⟩

/-- 在原生普通输入上，反向转换成功本身就足以通过回读检查。 -/
theorem native_back (t : Cut) (x : Word) :
    towardY back t.val.val = some x ↔ program.toWeak t.val.val = some x := by
  refine ⟨fun e => ?_,fun e => (checked.mp e).1⟩
  obtain ⟨_,k,_⟩ := Option.map_eq_some_iff.mp e
  have h : Restricted ordinary Codec.forests SB t.val.val := by
    intro z i d m
    obtain ⟨y,r⟩ := accepts.mp ⟨_,k⟩ z i
    have n : Fixed B z := (supported (Codec.forests_ok.read t).1 _ i).1
    rw [ordinary_step.equation _ _ n] at r
    obtain ⟨_,w,_⟩ := Option.map_eq_some_iff.mp r
    obtain ⟨b,_,u⟩ := Table.memberLeft (Table.map_iff.mp w) m
    exact R5ZSiteTwo.onlyB ((forests.valid n).2.1 _ m) u
  obtain ⟨s,v,_⟩ := letters.cut_checkBT ycut bcut t h
  obtain rfl := Option.some.inj (e.symm.trans (checked.mp v).1)
  exact v

theorem ordered {x u : Word} {y v : Forest}
    (p : program.toOrdinary x = some y) (q : program.toOrdinary u = some v) : x < u ↔ y < v := by
  obtain ⟨s,t,rfl,rfl,e⟩ := program.sound p
  obtain ⟨a,b,rfl,rfl,f⟩ := program.sound q
  rw [← R5Global.less s a,← R5TriProbe.compare t b,e,f]

open Heads (Forward Backward fromY fromBT)
variable {g : Forward} {j : Backward}

theorem always (l : g [4] = some least) (l' : g secondY = some secondB)
    (r : j least = some [4]) (r' : j secondB = some secondY) {x : Word} {y : Forest}
    (h : program.toOrdinary x = some y) : fromY g x = some y ∧ fromBT g j y = some x := by
  obtain ⟨s,rfl,v⟩ := necessary h
  obtain ⟨t,e,_,i,o⟩ := (subpair l l' r r').cut_checkY ycut bcut s v
  have k := (forward _ _).mpr ⟨⟨s,t,rfl,rfl,i⟩,((forward _ _).mp h).2⟩
  obtain rfl := Option.some.inj (h.symm.trans k)
  exact ⟨e,o⟩

theorem widened : program.toOrdinary Seven.endY = some Seven.endB ∧
    program.toWeak Seven.endB = some Seven.endY ∧
    Seven.program.toOrdinary Seven.endY = none ∧ Seven.program.toWeak Seven.endB = none := by
  have e := (forward _ _).mpr ⟨Seven.edge,by decide⟩
  exact ⟨e,(program.inverse _ _).mp e,Seven.blocked⟩

end R5ZSiteTwo

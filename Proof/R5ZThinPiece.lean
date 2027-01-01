import R5ZThinFour

/-! 单块的数值许可恰为下一枚 ε 数的严格界。切开后的两份整数词由块本身唯一确定。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table R5Series Ordinal
open OmegaY.Expansion Dynamics
open Letter (Relative)
open OneY.PairPTO (epsilonAbove epsilonAbove_le)
open scoped Ordinal
variable {s u t : Expr}

theorem block_bound_iff (v : Head s) (z : Shape u) (k : Relative s) (g : Relative u)
    (w : t.val = join s u 1) : Relative t ↔ atom s + expo u < epsilonAbove (atom s) := by
  refine ⟨block_below v z w,fun h => reverse_relative v z k g (guard v k z g ?_) w⟩
  intro a y l
  exact lt_of_le_of_lt le_add_self (h.trans_le (epsilonAbove_le l y))

structure Piece where
  head : Expr
  rest : Expr
  strong : Head head
  thin : Shape rest
  left : Relative head
  right : Relative rest
  bound : atom head + expo rest < epsilonAbove (atom head)

namespace Piece
variable (x : Piece)

def raw : List ℕ := x.head.val.tail ++ x.rest.val.tail.map (· + 1)

noncomputable def index := atom x.head + expo x.rest

def word : Expr := ⟨join x.head x.rest 1,by
  obtain ⟨s,e⟩ := make_join x.strong.block.toThin x.thin 1
  rw [← e];exact s.property⟩

theorem legal : Relative x.word :=
  (block_bound_iff x.strong x.thin x.left x.right (t:=x.word) rfl).mpr x.bound

theorem block : Block x.word := join_block x.strong.block x.thin rfl

theorem width : len x.head ≤ len x.word ∧ len x.rest < len x.word := by
  have r := join_width x.thin (s:=x.head) (t:=x.word) (b:=1) rfl
  have a := thin_length x.strong.block.toThin
  have b := x.thin.wide
  omega

theorem value : expo x.word = ω ^ x.index := block_expo x.strong x.thin rfl

theorem spelling : x.word.val = 1 :: x.raw := by
  obtain ⟨l,f⟩ := x.strong.block.start
  change join _ _ _ = _
  rw [join,raw,f];rfl

theorem recover : x.head.val = 1 :: x.raw.takeWhile (· != 3) ∧
    x.rest.val = 1 :: (x.raw.dropWhile (· != 3)).map (· - 1) := by
  have z : ∀ i ∈ x.head.val.tail, (i != 3) = true := by
    intro i k;have : i ≠ 3 := by intro e;subst i;exact x.strong.no_three k
    simp [this]
  rw [raw,List.takeWhile_append_of_pos z,List.dropWhile_append_of_pos z]
  obtain ⟨l,a⟩ := x.strong.block.start
  rw [a]
  rcases x.thin with h|h
  · rw [h];simp
  obtain ⟨m,h'⟩ := h.start
  rw [h'];simp [List.map_map,Function.comp_def]

theorem unique {y : Piece} (h : x.raw = y.raw) : x = y := by
  have a : x.head = y.head := Subtype.ext (by rw [x.recover.1,y.recover.1,h])
  have b : x.rest = y.rest := Subtype.ext (by rw [x.recover.2,y.recover.2,h])
  cases x;cases y;congr

theorem of_block (v : Block t) (k : Relative t) : ∃ x : Piece, x.word = t := by
  obtain ⟨s,u,_,_,a,c,w,_,_⟩ := split_three v
  obtain ⟨m,n,_⟩ := (block_relative a c w).mp k
  exact ⟨⟨s,u,a,c,m,n,block_below a c w k⟩,Subtype.ext w.symm⟩
end Piece
end R5Z.Thin

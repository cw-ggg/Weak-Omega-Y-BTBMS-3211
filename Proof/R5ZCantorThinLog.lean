import R5ZCantorWeak
import R5ZThinUnique
/-! Reading the two successive cuts directly from the input word.
The only external operation is the conversion of a single non-base strong prefix. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Z.Cantor.Weak
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open OmegaY.Expansion
open OmegaY.Normalization (rank generated_rank spec position)
open R5Z.Thin (Piece expo Shape)
open R5Z.Letter (Relative Strong)
open Ordinal hiding zero
open scoped Ordinal
variable {s t : Expr} {p : Word → Word}

def Primitive (p : Word → Word) : Prop := ∀ ⦃s : Expr⦄, Strong s → Relative s →
  p s.val = (OmegaY.Normalization.normal s).val

def Reads (a : Pack) (v : Ordinal.{0}) := Normal Y.score a.term ∧ val Y.score a.term = v

theorem Reads.plus {a b : Pack} {v w : Ordinal.{0}} (f : Reads a v) (g : Reads b w) :
    Reads (plus Ylt a b) (v+w) := by
  obtain ⟨h,q⟩ := plus_spec ylt f.1 g.1
  exact ⟨h,q.trans (congrArg₂ (· + ·) f.2 g.2)⟩

theorem reads_leaf {a : Word} {v : Ordinal.{0}} (e : Y.score a = v) (f : ω ^ v = v) :
    Reads (Sized.single a) v := ⟨.leaf (by rw [e,f]),e⟩

theorem reads_head (hp : Primitive p) (x : Piece) : Reads (head p x.raw) (Thin.atom x.head) := by
  have w : x.head.val = 1 :: beforeDigit 3 x.raw := x.recover.1
  have l := congrArg List.length w
  rw [List.length_cons] at l
  unfold head
  dsimp only
  rcases x.strong with e|a
  · rw [e] at l
    norm_num at l
    rw [if_pos (by omega),Thin.atom,if_pos e]
    exact ⟨.empty,rfl⟩
  · have g := a.wide
    change 2 < x.head.val.length at g
    have q : x.head.val ≠ [1,2] := fun f => by rw [f] at g; contradiction
    rw [if_neg (by omega),← w,hp a x.left,Thin.atom,if_neg q]
    exact reads_leaf ((y_score ⟨_,(spec x.head).1⟩).trans (position _)) a.fixed

theorem reads_sum {α : Type} (f : α → Pack) (g : α → Ordinal.{0}) (xs : List α)
    (h : ∀ x ∈ xs, Reads (f x) (g x)) :
    Reads (normalize Ylt (xs.map f)) (xs.map (fun x => ω ^ g x)).sum := by
  obtain ⟨p,v⟩ := normalize_spec ylt (xs.map f) (List.forall_mem_map.mpr fun x m => (h x m).1)
  rw [sum,List.map_map] at v
  refine ⟨p,v.trans (congrArg List.sum (List.map_congr_left ?_))⟩
  intro x m
  exact congrArg (fun a : Ordinal.{0} => ω ^ a) (h x m).2

theorem read_at (hp : Primitive p) (n : ℕ) (v : Shape t) (k : Relative t) (b : t.val.length ≤ n) :
    Reads (thinAt p n t.val) (expo t) := by
  induction n generalizing t with
  | zero => obtain ⟨u,d⟩ := v.start; rw [d,List.length_cons] at b; omega
  | succ n ih =>
    obtain ⟨xs,⟨w,_⟩,_⟩ := Thin.read v k
    change Reads (thinStep p (thinAt p n) t.val) _
    rw [thinStep,Thin.unpack w,List.map_map,(Thin.formula w).1,Thin.total]
    apply reads_sum
    intro x m
    have a := (Thin.piece_length w m).2
    have e : down x.raw = x.rest.val := x.recover.2.symm
    rw [Function.comp_apply,e]
    exact (reads_head hp x).plus (ih x.thin x.right (Nat.le_of_lt_succ (a.trans_le b)))

theorem read_log (hp : Primitive p) (v : Shape t) (k : Relative t) :
    Reads (thinLog p t.val) (expo t) := read_at hp _ v k le_rfl

theorem log_power (hp : Primitive p) (v : Shape t) (k : Relative t) :
    ω ^ val Y.score (thinLog p t.val).term = rank t := by
  rw [(read_log hp v k).2,v.power]

end R5Z.Cantor.Weak

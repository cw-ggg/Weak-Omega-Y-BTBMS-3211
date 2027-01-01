import R5ZThinInverse
import R5ZLetterOnto

/-! 在强前段后附 4，任一尚未分出的返回预报末数都至少是 4。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table R5Series Ordinal
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open Letter (Relative)
open scoped Ordinal
variable {s t u : Expr} {A X : Table} {r d j : ℕ}

theorem Head.high (v : Head s) : ∀ i ∈ s.val.drop 2, 4 ≤ i := by
  intro i y
  rcases v with v|v
  · simp [v] at y
  obtain ⟨j,k,f⟩ := List.getElem_of_mem y
  rw [List.getElem_drop] at f;rw [List.length_drop] at k
  exact (v.high (by omega : 2 ≤ 2+j) (by unfold len;omega)).trans_eq f

theorem Head.four (v : Head s) : ∃ t : Expr, t.val = s.val ++ [4] ∧ Letter.Strong t := by
  obtain ⟨l,e⟩ := v.block.start
  have h := v.high
  rw [e] at h
  obtain ⟨t,w,g⟩ := head_of_high (l:=l ++ [4]) (by
    intro i k;rcases List.mem_append.mp k with a|a
    · exact h i a
    rw [List.mem_singleton.mp a])
  refine ⟨t,by rw [w,e];rfl,g.resolve_left ?_⟩
  intro m
  have := congrArg List.length (w.symm.trans m)
  simp at this

theorem advance_high (f : A.Slide X r d (j+1)) (t : r < j) (y : Letter.High A j) :
    Letter.High X (j+d) := by
  obtain ⟨g,i,o,k,u⟩ := y
  have p := f.carry (Nat.lt_succ_self _) o
  rw [push_right t.le] at p
  have m := (pushMono r d).le_apply (x:=i)
  exact ⟨_,_,p,k.trans m,u.imp (fun a => a.trans_le m) (fun a => a.trans_le (Failure.raised _ _ _))⟩

theorem four_relative (v : Head s) (k : Relative s) (w : t.val = s.val ++ [4]) : Relative t := by
  intro r d j l y
  have b := y.bound_end
  have a := y.start
  have p := y.width
  have f : Same (code t) (code s) (len s) := code_front (front:=s.val) (tail:=[4]) (tail':=[]) w (by simp)
  have tw : len t = len s + 1 := by rw [len,len,w,List.length_append];rfl
  rw [code_n] at b
  rcases (show j+d ≤ len s by omega).eq_or_lt with m|m
  case inr => exact k l (y.change (f.symm.restrict m))
  obtain ⟨B,n⟩ := move_last y.prior a
  obtain ⟨x,rfl⟩ := (n.ordered (code_order _) (code_order _)).represent
  have c : Same (code x) (code s) (j+d) := n.pre.trans (by rwa [m])
  have z := n.width;rw [code_n] at z
  have xy : Letter.Upper (code x) := by
    intro i u q;rw [code_n,z] at q
    rcases (Nat.le_of_lt_succ q).eq_or_lt with rfl|q
    · apply advance_high n.slide a
      obtain ⟨g,i,h,d',r'⟩ := v.upper (by omega : 1 < j) (by rw [code_n];omega)
      exact ⟨_,_,(f (by omega : j < len s)).mpr h,d',r'⟩
    obtain ⟨g,r,o,t',s'⟩ := v.upper u (by rw [code_n];omega)
    exact ⟨_,_,(c q).mpr o,t',s'⟩
  have cx : Cross (code x) 1 1 := by
    intro h i q u r o
    have e := bound o;rw [code_n,z] at e
    rcases (Nat.le_of_lt_succ e).eq_or_lt with rfl|q
    · have r' := (n.slide.late (Nat.lt_succ_self _) a.le (u.trans_le l)).mp o
      exact v.block.cross u (by omega : 1 ≤ j) ((f (by omega : j < len s)).mp r')
    exact v.block.cross u r ((c q).mp o)
  have x0 : (code x) G 0 1 := (c (by omega : 1 < j+d)).mpr
    (v.block.toThin.link Nat.one_pos (by rw [code_n];omega))
  obtain ⟨i,h⟩ := Letter.high_last z (by omega) x0 cx xy
  have xs : Dynamics.take x (j+d) = s := code_injective (by
    rw [code_take];exact Table.take_eq c (by rw [code_n];omega) ((code_n s).trans m.symm))
  have xw : x.val.take (j+d) = s.val := congrArg Subtype.val xs
  obtain ⟨Y,g,q,a'⟩ := y.failed
  have same := slide_same n.slide g a.le ((n.pre.trans q.symm).restrict (by omega))
  have lt : x.val < t.val := short_lex (by omega : j+d < len x) b n.pre (same.symm.short a')
  rw [h,xw,w,lex_left,List.cons_lt_cons_iff] at lt
  rcases lt with m|⟨_,m⟩
  · omega
  exact lt_irrefl _ m

theorem four_greater (v : Head s) (k : Relative s) (w : t.val = s.val ++ [4]) : atom s < rank t := by
  have q : s.val < t.val := by
    rw [w];simpa using (lex_left s.val [] [4]).mpr (by decide)
  obtain ⟨l,e⟩ := v.block.start
  have h := Letter.rank_lt v.block.toThin k (t:=t) ⟨l ++ [4],by rw [w,e];rfl⟩ q
  rw [atom];split
  · exact zero_le.trans_lt h
  exact h

theorem guard (v : Head s) (k : Relative s) (z : Shape u) (g : Relative u)
    (h : ∀ a : Ordinal.{0}, ω ^ a = a → atom s < a → expo u < a) : u.val < s.val ++ [4] := by
  obtain ⟨x,w,f⟩ := v.four
  rw [← w]
  rcases z with q|q
  · obtain ⟨_,e⟩ := f.start;rw [e,q];simp
  have m := h _ f.fixed (four_greater v k w)
  have l := ((isNormal_opow one_lt_omega0).strictMono m).trans_eq f.fixed
  rw [← Shape.power (.inr q)] at l
  exact (Letter.rank_iff q g f.toThin (four_relative v k w)).mp l

theorem next_min {l m : List ℕ} (v : ∀ i ∈ m, 4 ≤ i) (k : l < m) : l ++ [4] ≤ m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => exact (lt_irrefl _ k).elim
    | cons a m =>
      have y := v a List.mem_cons_self
      rw [← not_lt,List.nil_append,List.cons_lt_cons_iff]
      exact fun h => (h.resolve_left y.not_gt).2 |> List.not_lt_nil _
  | cons a l ih =>
    cases m with
    | nil => exact (List.not_lt_nil _ k).elim
    | cons b m =>
      rw [List.cons_lt_cons_iff] at k
      rw [← not_lt,List.cons_append,List.cons_lt_cons_iff]
      rcases k with k|⟨rfl,k⟩
      · exact fun h => k.ne (h.resolve_left k.asymm).1.symm
      exact fun h => (ih (fun i p => v i (List.mem_cons_of_mem _ p)) k).not_gt
        (h.resolve_left (lt_irrefl _)).2

open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_fixed epsilonAbove_le)

theorem four_rank (v : Head s) (k : Relative s) (w : t.val = s.val ++ [4]) :
    rank t = epsilonAbove (atom s) := by
  obtain ⟨x,eq,h⟩ := v.four
  have hx : x = t := Subtype.ext (eq.trans w.symm)
  subst x
  have r := four_relative v k w
  refine le_antisymm ?_ (epsilonAbove_le (four_greater v k w) h.fixed)
  by_contra! l
  have u := Letter.domain_iff.mpr ⟨h,r⟩
  have f := epsilonAbove_fixed (atom s)
  obtain ⟨B,g,m⟩ := Letter.descend f u (l.le.trans_eq ((code_rank t).symm.trans u.weight))
  obtain ⟨y,rfl⟩ := g.ordered.represent
  have q := (code_rank y).symm.trans (g.weight.trans m)
  have a : atom s < rank y := by rw [q];exact epsilonAbove_lt _
  obtain ⟨p,d⟩ := v.block.start
  obtain ⟨b,c⟩ := g.strong.start
  have j : s.val < y.val := by
    unfold atom at a
    split at a
    next z =>
      have e := g.strong.wide
      rw [len,c] at e
      cases b with
      | nil => simp at e
      | cons => rw [z,c];simp
    exact (Letter.rank_iff v.block.toThin k g.strong.toThin g.valid).mp a
  have above : y.val < t.val := (Letter.rank_iff g.strong.toThin g.valid h.toThin r).mp (q.trans_lt l)
  have b' : Head y := .inr g.strong
  have y' := b'.high
  rw [c] at y'
  simp [d,c] at j
  have lower := next_min (show ∀ i ∈ b, 4 ≤ i from y') j
  rw [c,w,d,List.cons_append,List.cons_append] at above
  simp at above
  exact lower.not_gt above

theorem block_below (v : Head s) (z : Shape u) (w : t.val = join s u 1) (a : Relative t) :
    atom s + expo u < epsilonAbove (atom s) := by
  obtain ⟨x,d,h⟩ := v.four
  have p := ((block_relative v z w).mp a).1
  have q : t.val < x.val := by rw [d];exact upper_four z w
  have m := Letter.rank_lt (join_block v.block z w).toThin a h.start q
  rw [block_rank v z w,four_rank v p d] at m
  exact lt_of_le_of_lt ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)) m
end R5Z.Thin

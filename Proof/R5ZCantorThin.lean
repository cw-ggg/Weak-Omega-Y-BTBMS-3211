import R5ZCantorThinLog
/-! Inverse construction of relative thin words from arbitrary normal forms. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Z.Cantor.Weak
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open OmegaY.Normalization (rank generated_rank spec)
open R5Z.Thin (Piece expo Shape Head)
open R5Z.Letter (Relative Strong Epsilon)
open OneY.PairPTO (epsilonAbove_lt epsilonAbove_fixed)
open Ordinal hiding zero
open scoped Ordinal
variable {a b : Pack} {s : Expr} {f : Word → Word}

def StrongMap (f : Word → Word) : Prop := ∀ ⦃s : Expr⦄, Epsilon s →
  ∃ t : Expr, f s.val = t.val ∧ Strong t ∧ Relative t ∧ OmegaY.Normalization.normal t = s

def Start (f : Word → Word) (a : Pack) := match top a with
  | none => [2]
  | some x => (f x).tail

theorem base_head : ∃ s : Expr, s.val = [1,2] ∧ Relative s :=
  ⟨_,rfl,Letter.generated_relative (OmegaY.PTO.root 0).property⟩

theorem start (hf : StrongMap f) (h : Normal Y.score a.term) :
    ∃ s : Expr, Head s ∧ Relative s ∧ Start f a = s.val.tail ∧ Thin.atom s = price Y.score a.term := by
  rw [Start,top,top_eq a.bound,price]
  cases e : first a.term with
  | none =>
    obtain ⟨s,v,k⟩ := base_head
    exact ⟨_,Or.inl v,k,by rw [v];rfl,by rw [Thin.atom,if_pos v];rfl⟩
  | some x =>
    have fx := (supported h _ (first_mem e)).1
    obtain ⟨p,rfl,c⟩ := Y.fixed fx
    let y : GeneratedExpr := p
    have q : Epsilon y.val := ⟨y.property,by rw [generated_rank y];exact c⟩
    obtain ⟨s,w,v,k,z⟩ := hf q
    have u : s.val ≠ [1,2] := by
      have l : 2 < s.val.length := v.wide
      intro eq;rw [eq] at l;contradiction
    refine ⟨_,Or.inr v,k,congrArg List.tail w,?_⟩
    rw [Thin.atom,if_neg u]
    change rank s = Y.score y.val.val
    rw [y_score,← generated_rank y,← z,(spec _).2.1]

def Writes (w : Word) (k : Ordinal.{0}) := ∃ t : Expr, Shape t ∧ Relative t ∧ w = t.val ∧ expo t = k

theorem write_zero : Writes [1] 0 := by
  obtain ⟨v,u,w⟩ := Thin.pack_total []
  exact ⟨_,u,(Thin.pack_iff w).mpr List.Pairwise.nil,w.symm,Thin.Shape.one w⟩

theorem make_piece (hf : StrongMap f) (h : Normal Y.score a.term) {g : Pack → Word}
    (ih : Writes (g (offset a)) (val Y.score (offset a).term)) :
    ∃ x : Piece, x.raw = putBlock f g a ∧ x.index = val Y.score a.term := by
  obtain ⟨s,v,k,e,p⟩ := start hf h
  obtain ⟨t,u,m,w,z⟩ := ih
  have bound : Thin.atom s + expo t = val Y.score a.term := by rw [p,z];exact (divide h).2
  have lt := below_next h (epsilonAbove_fixed _) (epsilonAbove_lt _)
  let x : Piece := ⟨s,t,v,u,k,m,by rw [bound,p];exact lt⟩
  refine ⟨x,?_,bound⟩
  change s.val.tail ++ t.val.tail.map (· + 1) = Start f a ++ (g (offset a)).tail.map (· + 1)
  rw [w,e]

theorem collect_pieces {g : Pack → Word} {xs : List Pack}
    (h : ∀ a ∈ xs, ∃ x : Piece, x.raw = g a ∧ x.index = val Y.score a.term) :
    ∃ ys : List Piece, ys.flatMap Piece.raw = xs.flatMap g ∧
      ys.map Piece.index = xs.map (fun a => val Y.score a.term) := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨x,u,v⟩ := h a List.mem_cons_self
    obtain ⟨ys,e,w⟩ := ih (fun b m => h b (List.mem_cons_of_mem _ m))
    exact ⟨x::ys,by rw [List.flatMap_cons,List.flatMap_cons,u,e],by rw [List.map_cons,List.map_cons,v,w]⟩

theorem sorted_parts {t : Form Word} (h : Normal Y.score t) :
    (parts t).Pairwise (fun a b => val Y.score b ≤ val Y.score a) := by
  induction h with
  | empty => exact List.Pairwise.nil
  | leaf => exact List.pairwise_singleton _ _
  | add _ _ v _ _ ih => exact List.pairwise_cons.mpr ⟨v,ih⟩

theorem collect_write {g : Pack → Word} (h : Normal Y.score a.term)
    (ok : ∀ b ∈ pieces a, ∃ x : Piece, x.raw = g b ∧ x.index = val Y.score b.term) :
    Writes (1 :: (pieces a).flatMap g) (val Y.score a.term) := by
  obtain ⟨xs,w,e⟩ := collect_pieces ok
  have o : Thin.Sorted xs := by
    have y := sorted_parts h
    rw [← term_parts a,List.pairwise_map] at y
    have z : (xs.map Piece.index).Pairwise (fun s t => t ≤ s) := by rw [e,List.pairwise_map];exact y
    exact List.pairwise_map.mp z
  obtain ⟨t,m,k⟩ := Thin.pack_total xs
  refine ⟨_,m,(Thin.pack_iff k).mpr o,by rw [k,Thin.pack,w],?_⟩
  have v := congrArg (fun ys => (List.map (fun i : Ordinal.{0} => ω ^ i) ys).sum) e
  simp only [List.map_map,Function.comp_def] at v
  exact (Thin.formula k).1.trans (v.trans (all_pieces h).2)

/-- The atomic case uses the base result at zero fuel for the empty residual form. -/
theorem sub_budget {n : ℕ} (k : depth a.term ≤ n + 1) (m : b ∈ pieces a) :
    depth (offset b).term ≤ n ∨ (offset b).term = .zero := by
  have q : b.term ∈ parts a.term := term_parts a ▸ List.mem_map_of_mem (f:=Sized.term) m
  change depth (strip b.term) ≤ n ∨ strip b.term = _
  cases z : a.term with
  | zero => rw [z] at q;exact (List.not_mem_nil q).elim
  | atom x => rw [z] at q;right;rw [List.mem_singleton.mp q];rfl
  | more e t =>
    rw [z] at q k
    change max (depth e) (depth t) + 1 ≤ n+1 at k
    left;apply (strip_depth _).trans
    rcases List.mem_cons.mp q with w|w
    · rw [w];omega
    exact (subdepth w).trans (by omega)

theorem write_at (hf : StrongMap f) (n : ℕ) (h : Normal Y.score a.term)
    (w : depth a.term ≤ n ∨ a.term = .zero) : Writes (buildAt f n a) (val Y.score a.term) := by
  induction n generalizing a with
  | zero =>
    have e := w.resolve_left (depth_pos _).not_ge
    rw [e];exact write_zero
  | succ n ih =>
    have l : depth a.term ≤ n+1 := w.elim id (fun e => by rw [e];exact Nat.succ_le_succ (Nat.zero_le n))
    apply collect_write h
    intro b m
    have q := (all_pieces h).1 b m
    exact make_piece hf q (ih (divide q).1 (sub_budget l m))

theorem write (hf : StrongMap f) (h : Normal Y.score a.term) :
    Writes (thin f a) (val Y.score a.term) := write_at hf _ h (.inl a.bound)

end R5Z.Cantor.Weak

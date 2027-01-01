import R5ZCantorMaximum
/-! Why the reduction in thinLog does not lose any leaf of a permitted block. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Cantor.Weak
open Form
open Ordinal hiding zero
open scoped Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_le)
variable {a b : Pack} {x y : Word} {t : Form Word}

theorem leaves_put (e t : Form Word) : leaves (put e t) = leaves e ++ leaves t := by
  cases e <;> cases t <;> rfl

theorem mem_number (xs : List (Form Word)) :
    x ∈ leaves (number xs) ↔ ∃ t ∈ xs, x ∈ leaves t := by
  induction xs with
  | nil => simp [number,leaves]
  | cons e xs ih =>
    change x ∈ leaves (put e (number xs)) ↔ _
    rw [leaves_put,List.mem_append,ih]
    simp

theorem mem_present (f : ω ^ Y.score x = Y.score x) (h : Normal Y.score t)
    (l : Y.score x ≤ val Y.score t) (u : val Y.score t < epsilonAbove (Y.score x)) :
    x ∈ leaves t := by
  obtain ⟨y,m,k⟩ := h.find f l
  have w := first_mem m
  obtain ⟨q,z⟩ := supported h _ w
  have eq : x = y := Y.identify x y f (k.eq_of_not_lt (fun g => (z.trans_lt u).not_ge (epsilonAbove_le g q)))
  exact eq.symm ▸ w

theorem absorb_leaves (f : ω ^ Y.score x = Y.score x) (h : Normal Y.score t)
    (k : Normal Y.score a.term) (z : val Y.score a.term = Y.score x + val Y.score t)
    (u : val Y.score a.term < epsilonAbove (Y.score x)) :
    y ∈ leaves a.term ↔ y = x ∨ y ∈ leaves t := by
  by_cases p : ∀ e ∈ parts t, val Y.score e ≤ Y.score x
  · have m : Normal Y.score (atom x) := .leaf f
    have w : val Y.score (put (atom x) t) = Y.score x + val Y.score t := by
      rw [m.put_val,val_atom,f]
    rw [Normal.unique Y.identify k (m.fold h p) (z.trans w.symm),leaves_put,List.mem_append]
    exact or_congr_left List.mem_singleton
  push Not at p
  obtain ⟨e,m,l⟩ := p
  have r := (h.member m).2
  have le : Y.score x < ω ^ val Y.score e := f.symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr l)
  have add : Y.score x + val Y.score t = val Y.score t := by
    have v := Ordinal.add_sub_cancel_of_le r
    rw [← v,← add_assoc,add_omega0_opow le]
  rw [add] at z
  rw [Normal.unique Y.identify k h z]
  exact ⟨.inr,fun e => e.elim (fun s => s.symm ▸ mem_present f h (le.trans_le r).le (z.symm.trans_lt u)) id⟩

open R5Z.Thin (Piece expo Shape)
open R5Z.Letter (Relative Strong)
open OmegaY.Expansion.Dynamics (Expr)
open OmegaY.Normalization (spec position)
variable {p : Word → Word} {s : Expr}

def entry (p : Word → Word) (z : Piece) := plus Ylt (head p z.raw) (thinLog p z.rest.val)

theorem entry_value (hp : Primitive p) (z : Piece) : Reads (entry p z) z.index :=
  (reads_head hp z).plus (read_log hp z.thin z.right)

theorem entry_mem (hp : Primitive p) (z : Piece) :
    x ∈ leaves (entry p z).term ↔
      (Strong z.head ∧ p z.head.val = x) ∨ x ∈ leaves (thinLog p z.rest.val).term := by
  have u := entry_value hp z
  have r := read_log hp z.thin z.right
  rcases z.strong with k|k
  · have v : z.index = expo z.rest := by rw [Thin.Piece.index,Thin.atom,if_pos k,zero_add]
    have l : ¬Strong z.head := fun h => by
      have b : 2 < z.head.val.length := h.wide
      rw [k] at b;contradiction
    rw [Normal.unique Y.identify u.1 r.1 (u.2.trans (v.trans r.2.symm)),or_iff_right (fun a => l a.1)]
  have e : Y.score (p z.head.val) = Thin.atom z.head := by
    have w : z.head.val ≠ [1,2] := by
      intro y;have l : 2 < z.head.val.length := k.wide;rw [y] at l;contradiction
    rw [Thin.atom,if_neg w,hp k z.left]
    exact (y_score ⟨_,(spec z.head).1⟩).trans (position _)
  have f : ω ^ Y.score (p z.head.val) = Y.score (p z.head.val) := by
    rw [hp k z.left,(y_score ⟨_,(spec z.head).1⟩),position,k.fixed]
  have w := absorb_leaves (y:=x) f r.1 u.1 (by rw [e,r.2];exact u.2) (by rw [u.2,e];exact z.bound)
  exact w.trans (or_congr (by rw [and_iff_right k,eq_comm]) Iff.rfl)

theorem at_eq (p : Word → Word) (v : Shape s) {xs : List Piece} (w : s.val = Thin.pack xs) :
    thinLog p s.val = normalize Ylt (xs.map (entry p)) := by
  obtain ⟨a,k⟩ := v.start
  have len : s.val.length = a.length + 1 := by rw [k];rfl
  rw [thinLog,len]
  change thinStep p (thinAt p a.length) s.val = _
  rw [thinStep,Thin.unpack w,List.map_map]
  apply congrArg _ (List.map_congr_left ?_)
  intro z m
  have b : z.rest.val.length < s.val.length := (Thin.piece_length w m).2
  have d : down z.raw = z.rest.val := z.recover.2.symm
  obtain ⟨t,h⟩ := z.thin.start
  rw [Function.comp_apply,d,entry,thinLog,h]
  rw [h,List.length_cons] at b
  exact congrArg _ (thin_stable p t _ _ (by omega) (by simp))

theorem number_eq (hp : Primitive p) (v : Shape s) (q : Relative s)
    {xs : List Piece} (w : s.val = Thin.pack xs) :
    (thinLog p s.val).term = number (xs.map (fun z => (entry p z).term)) := by
  have k := (Thin.pack_iff w).mp q
  have legal : ∀ a ∈ xs.map (fun z => (entry p z).term), Normal Y.score a :=
    List.forall_mem_map.mpr fun z _ => (entry_value hp z).1
  obtain ⟨g,j⟩ := normal_number _ legal (List.pairwise_map.mpr (k.imp (by
    intro a b l
    rw [(entry_value hp a).2,(entry_value hp b).2];exact l)))
  have r := read_log hp v q
  refine Normal.unique Y.identify r.1 g ((r.2.trans (Thin.formula w).1).trans ?_)
  rw [j,List.map_map,Thin.total]
  exact congrArg List.sum (List.map_congr_left fun x _ =>
    congrArg (fun o : Ordinal.{0} => ω ^ o) (entry_value hp x).2.symm)

/-- The support at one level, including all the epsilon leaves of every residual exponent. -/
theorem support (hp : Primitive p) (v : Shape s) (q : Relative s)
    {xs : List Piece} (w : s.val = Thin.pack xs) :
    x ∈ leaves (thinLog p s.val).term ↔ ∃ z ∈ xs,
      (Strong z.head ∧ p z.head.val = x) ∨ x ∈ leaves (thinLog p z.rest.val).term := by
  rw [number_eq hp v q w,mem_number]
  constructor
  · rintro ⟨t,m,h⟩
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp m
    exact ⟨_,k,(entry_mem hp z).mp h⟩
  rintro ⟨z,m,h⟩
  exact ⟨_,List.mem_map_of_mem (f:=fun z => (entry p z).term) m,(entry_mem hp z).mpr h⟩

/-- Every leaf is represented by a real strong head in some iterated split. -/
inductive Occurs (t : Expr) : Expr → Prop where
  | first {s : Expr} {xs : List Piece} {z : Piece} (word : s.val = Thin.pack xs) (m : z ∈ xs)
      (h : Strong z.head) (e : t = z.head) : Occurs t s
  | deeper {s : Expr} {xs : List Piece} {z : Piece} (word : s.val = Thin.pack xs) (m : z ∈ xs)
      (r : Occurs t z.rest) : Occurs t s

theorem Occurs.bound {t : Expr} (g : Occurs t s) : Strong t ∧ Relative t ∧ t.val.length ≤ s.val.length := by
  induction g with
  | @first s xs z w m h e => rw [e];exact ⟨h,z.left,(Thin.piece_length w m).1⟩
  | deeper w m _ ih => exact ⟨ih.1,ih.2.1,ih.2.2.trans (Thin.piece_length w m).2.le⟩

theorem occurrence (hp : Primitive p) (v : Shape s) (q : Relative s) :
    x ∈ leaves (thinLog p s.val).term ↔ ∃ t, Occurs t s ∧ p t.val = x := by
  induction s using (measure (fun y : Expr => y.val.length)).wf.induction with
  | h s ih =>
    constructor
    · intro g
      obtain ⟨xs,⟨w,_⟩,_⟩ := Thin.read v q
      obtain ⟨z,m,c⟩ := (support hp v q w).mp g
      rcases c with ⟨b,e⟩|c
      · exact ⟨_,.first w m b rfl,e⟩
      obtain ⟨t,h,e⟩ := (ih _ (Thin.piece_length w m).2 z.thin z.right).mp c
      exact ⟨_,.deeper w m h,e⟩
    rintro ⟨t,b,rfl⟩
    cases b with
    | first w m h e => exact (support hp v q w).mpr ⟨_,m,.inl ⟨h,congrArg (fun i : Expr => p i.val) e.symm⟩⟩
    | @deeper _ xs z w m r =>
      exact (support hp v q w).mpr ⟨_,m,.inr ((ih _ (Thin.piece_length w m).2 z.thin z.right).mpr ⟨_,r,rfl⟩)⟩

end R5Z.Cantor.Weak

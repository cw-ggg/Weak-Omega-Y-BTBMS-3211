import R5ZRaiseJointYGrid
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaiseJointY
open R5Z R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5Z.Letter.SupportY
open R5Z.Letter (Word Blocks Double)
open R5ZRenameY (Walk start)
open R5Z.Outer.Y (State delta advance initial hidden hat_one hat_cons)
variable {R : Word → Word → Prop} {pre post w z u v x y : Word} {ds es : Blocks} {j m : ℕ}

theorem change_pre (p : Walk R pre w z) (e : Agree pre post w) : Walk R post w z := by
  induction p generalizing post with
  | done => exact .done _
  | keep o l _ ih => exact .keep ((e _ rfl _ le_rfl).symm.trans o) l (ih (e.keep _))
  | @hole pre m x y w z a o s t _ ih =>
    obtain ⟨_,k⟩ := start a.left a.live m
    rw [k,List.cons_append] at e
    refine .hole a ((e _ rfl _ le_rfl).symm.trans o) s t (ih ?_)
    intro i h j l;have b := l.trans (s i h)
    rw [bypass (low_out a.left m).1 b,bypass (low_out a.left m).1 b];exact e _ rfl _ (by omega)

theorem follow (p : Walk R pre w z) (h : Above 6 w) (k : 6 ∉ pre)
    (q : Walk R (pre ++ w) u v) (s : Stop 7 u) (t : Stop 7 v) : Walk R pre (w ++ u) (z ++ v) := by
  induction p with
  | done => simpa using q
  | @keep pre i m w z o l _ ih =>
    have := h _ List.mem_cons_self
    exact .keep o l (ih (fun _ y => h _ (.tail _ y)) (by simp [k];omega) (by simpa using q))
  | @hole pre m x y w z a o sw sz _ ih =>
    rw [above_append] at h
    obtain ⟨_,f⟩ := start a.left a.live m
    have l : 7 ≤ m := by
      have := h.1 (m+1) (by rw [f];simp)
      have ne : m ≠ 6 := fun e => k (e ▸ List.mem_reverse.mp (List.mem_of_find?_eq_some o))
      omega
    rw [List.append_assoc,List.append_assoc]
    refine .hole a o (stop_append sw (fun _ b => (s _ b).trans l))
      (stop_append sz (fun _ b => (t _ b).trans l)) (ih h.2 ?_ (by simpa using q))
    exact fun b => (List.mem_append.mp b).elim k (fun g => (h.1 _ g).false)

theorem attach (p : Walk R anchor w z) (h : Above 6 w) (q : Walk R anchor u v)
    (s : Stop 7 u) (t : Stop 7 v) : Walk R anchor (w ++ u) (z ++ v) := by
  apply follow p h (by decide) _ s t
  apply change_pre q
  intro i b j l;unfold owner;rw [List.reverse_append,List.find?_append]
  have k : w.reverse.find? (· < j) = none := List.find?_eq_none.mpr (by
    intro x a;have := h x (List.mem_reverse.mp a);have := s i b;simp;omega)
  rw [k];rfl

theorem blocks (p : List.Forall₂ (Walk R [1,2]) ds es) (a : LettersOK ds) (b : LettersOK es) :
    Walk R anchor (ds.map raiseY).flatten (es.map raiseY).flatten := by
  induction p with
  | nil => exact .done _
  | cons k _ ih =>
    have l : LettersOK _ := fun _ m => a _ (.tail _ m)
    have r : LettersOK _ := fun _ m => b _ (.tail _ m)
    obtain ⟨_,e,f⟩ := (R5ZRaiseImageY.raw (a _ List.mem_cons_self).1).1
    apply attach (rise_walk (a _ List.mem_cons_self).1 (b _ List.mem_cons_self).1 k) _ (ih l r)
      (stop (R5ZRaiseImageY.all_pairs l).1) (stop (R5ZRaiseImageY.all_pairs r).1)
    rw [e];exact List.forall_mem_cons.mpr ⟨by decide,fun _ m => (by decide : 6 < 7).trans (f _ m)⟩

theorem hat_stop {c : State} (s : Stop m w) : Stop m (Outer.Y.hat c w) := by
  cases w with
  | nil => simp [Stop]
  | cons x w =>
    have := s _ rfl
    cases w with
    | nil => rw [hat_one];split <;> simp [Stop] <;> omega
    | cons => rw [hat_cons];exact s

theorem obs {i : ℕ} (o : owner pre i = some m) (h : j = 0 ∨ i ≤ j) :
    delta ⟨pre.reverse,j⟩ i = i-m ∧
    advance ⟨pre.reverse,j⟩ i = ⟨(pre ++ [i]).reverse,if i-m = 1 then i-1 else 0⟩ := by
  have y : ¬ hidden ⟨pre.reverse,j⟩ i := by simp [Outer.Y.hidden];omega
  have k : delta ⟨pre.reverse,j⟩ i = i-m := by rw [delta,if_neg y];exact congrArg (i-·) (owner_eq o)
  exact ⟨k,by rw [advance,if_neg y,k];simp⟩

theorem hat_low (a : Point x) (n : x ≠ []) (l : 0 < m) (o : owner pre (m+1) = some m)
    (k : j = 0 ∨ m+1 ≤ j) : Outer.Y.hat ⟨pre.reverse,j⟩ (lowOut m x ++ u) =
    lowOut m x ++ Outer.Y.hat ⟨(pre ++ lowOut m x).reverse,m⟩ u := by
  obtain ⟨w,e⟩ := start a n m
  obtain ⟨y,f⟩ := obs o k
  simp only [Nat.add_sub_cancel_left,Nat.add_sub_cancel,if_true] at y f
  have b := (low_out a m).1;rw [e] at b ⊢
  rw [List.cons_append,List.cons_append]
  have r := hat_tail (v:=u) (t:=w) (fun _ z => b _ (.tail _ z)) l (pre ++ [m+1])
  cases h : w ++ u with
  | nil => obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h;rw [hat_one,if_neg (by omega)];rfl
  | cons => rw [hat_cons,f,←h,r];simp

theorem hat_walk (p : Walk R pre w z) (a : Agree pre post w) (l : Above 7 w)
    (k : ∀ i ∈ w.head?, j = 0 ∨ i ≤ j) :
    Walk R pre (Outer.Y.hat ⟨pre.reverse,j⟩ w) (Outer.Y.hat ⟨post.reverse,j⟩ z) := by
  induction p generalizing post j with
  | done => exact .done _
  | @keep pre i m w z o h next ih =>
    obtain ⟨e,f⟩ := obs o (k i rfl)
    obtain ⟨e',f'⟩ := obs ((a i rfl i le_rfl).symm.trans o) (k i rfl)
    rw [if_neg (by omega)] at f f'
    have r := next.first
    have q := ih (a.keep _) (fun _ b => l _ (.tail _ b)) (j:=0) (by simp)
    cases w <;> cases z <;> try contradiction
    · rw [hat_one,hat_one,e,e'];split
      · exact .keep (owner_lower o (by omega) (by omega)) (by omega) (.done _)
      exact .keep o h (.done _)
    rw [hat_cons,hat_cons,f,f'];exact .keep o h q
  | @hole pre m x y w z p o s t _ ih =>
    obtain ⟨_,e⟩ := start p.left p.live m
    rw [e,List.cons_append] at a k
    rw [above_append] at l
    have pos : 0 < m := by have := l.1 (m+1) (by rw [e];simp);omega
    rw [hat_low p.left p.live pos o (k _ rfl),hat_low p.right p.live' pos
      ((a _ rfl _ le_rfl).symm.trans o) (k _ rfl)]
    refine .hole p o (hat_stop s) (hat_stop t) (ih ?_ l.2 (fun _ b => .inr (s _ b)))
    intro i b j h;have c := h.trans (s i b)
    rw [bypass (low_out p.left _).1 c,bypass (low_out p.right _).1 c];exact a _ rfl _ (by omega)

open R5Z.Cantor (Increasing Y)
open R5Z.Letter (addCap)

theorem topped_walk (h : Increasing Y.score Y.score R) (a : Walk R anchor w z) (k : Above 7 w)
    (q : List.Forall₂ (Walk R [1,2]) ds es) : List.Forall₂ (Walk R [1,2]) (topped w ds) (topped z es) := by
  have c : Walk R [1,2] (cap w) (cap z) := .keep (m:=2) rfl (by decide)
    (hat_walk a (post:=anchor) (fun _ _ _ _ => rfl) k (j:=0) (by simp))
  have e : w = [] ↔ z = [] := by rw [←List.head?_eq_none_iff,←List.head?_eq_none_iff,a.first]
  simp only [topped,e];split
  · exact q
  cases q with
  | nil => exact .cons c .nil
  | cons p q =>
    have y := c.order h p
    rw [addCap,addCap];split_ifs <;> first | exact .cons p q | exact .cons c (.cons p q) | tauto

theorem unique (h : Increasing Y.score Y.score R) (a : Walk R pre w z) (b : Walk R pre w v) : z = v := by
  exact le_antisymm (le_of_not_gt (fun k => lt_irrefl _ ((b.order h a).mpr k)))
    (le_of_not_gt (fun k => lt_irrefl _ ((a.order h b).mpr k)))

end R5ZRaiseJointY

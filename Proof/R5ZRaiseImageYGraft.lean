import R5ZRaiseImageYLocal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseImageY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZTreeY R5ZRaisedY R5ZRaiseGridY
open R5ZZoneYRun R5ZYZone
open R5Z.Outer.Y (State initial hidden advance delta)
variable {s t : Expr} {i j k n m : ℕ} {g h : Addr} {u v x y d pre : Word} {ds : Blocks}

def Upper (u : Word) := Internal (4 :: u) ∧ Above 6 u ∧ Scan initial u

theorem upper (v : Upper u) : RealHead (4 :: u) := ⟨v.1,_,rfl,v.2.1⟩

theorem append_good (v : Upper u) (e : s.val = R5ZRaisedY.base u ++ x) (p : Twin t)
    (q : (code t).Ins (code s) 3 u.length) : Good s := by
  obtain ⟨d,a,b,_⟩ := v.1
  have g := good_of_scan (input_raw b d) b v.2.1 v.2.2
  have z := code_front (front:=R5ZRaisedY.base u)
    (tail:=[]) (by rw [List.append_nil];exact b) e
  rw [R5ZRaisedY.base,List.length_append,show anchor.length = 3 from rfl] at z
  intro j l w h
  rcases lt_or_ge j (3+u.length) with k|k
  · exact (z k).mp (g l (by rw [len,b];simp;omega) ((z k).mpr h))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : u.length ≤ j)
  have y := q.width
  have f : j < (code t).n := by rw [code_n s] at y;omega
  exact (q.slide.late f (by omega) (by decide : 2 < 3)).mpr ((p.same (by omega : 3 ≤ j)).mp
    ((q.slide.late f (by omega) (by decide : 1 < 3)).mp h))

theorem graft (v : Upper u) (a : Internal d) (m : TailBound (raiseY d) u)
    (r : d ≤ 4 :: (u ++ raiseY d)) : Upper (u ++ raiseY d) := by
  obtain ⟨k,_,b,t,f,y,p,z⟩ := raw a.1
  have h := v.2.1
  have hi : Above 6 (u ++ raiseY d) := above_append.mpr ⟨h,by
    obtain ⟨_,l,g⟩ := k;rw [l]
    exact List.forall_mem_cons.mpr ⟨by decide,fun _ x => (by decide : 6 < 7).trans (g _ x)⟩⟩
  have sh : Double (4 :: (u ++ raiseY d)) := ⟨_,rfl,fun _ l => (by decide : 4 < 6).trans (hi _ l)⟩
  obtain ⟨s,e,_⟩ := R5ZRenameY.expr sh
  have i := input_raw e sh
  have q : (code t).Ins (code s) 3 u.length := by
    obtain ⟨_,l,_⟩ := k
    rw [l] at e y
    obtain ⟨t',q,g⟩ := cut_gap e h
    obtain rfl := Subtype.ext (g.trans y.symm);exact q
  let w := R5ZRaisedY.base u
  have eq : s.val = w ++ raiseY d := e
  have g := append_good v eq p q
  suffices ok : Internal (4 :: (u ++ raiseY d)) from ⟨ok,hi,(no_children ok e hi g).1⟩
  have l : w.length = 3+u.length := by simp [w,R5ZRaisedY.base,anchor];omega
  have y₀ := bound p.peak
  have y₁ := q.width
  have w₀ : w.length < len s := by rw [←code_n];omega
  have post₀ : Failure.Local (code s) w.length := by
    obtain ⟨_,b',f',a'⟩ := a
    have eq₀ := Subtype.ext (f'.trans f.symm);subst b'
    rw [l]
    exact (post p z a').copy (z:=(code t).n-1) (by rw [Nat.sub_add_cancel (by omega : 1 ≤ (code t).n)];exact q.slide) (by omega)
  refine ⟨sh,s,e,attach7 i (by omega) w₀ ?_ ?_ ?_ g ?_ ?_ post₀ ?_ ?_⟩
  · rw [l];exact q.free
  · rw [l];exact (q.slide.late y₀ le_rfl (by decide : 2 < 3)).mpr p.peak
  · rw [l];exact fun ⦃_⦄ a => p.cap ((q.slide.late y₀ le_rfl (by decide : 2 < 3)).mp a)
  · intro i r k
    rw [eq,num,List.getElem?_append_left k]
    unfold w R5ZRaisedY.base at k ⊢
    rw [List.getElem?_append_right r,List.getElem?_eq_getElem (by rw [List.length_append,show anchor.length = 3 from rfl] at k;change i-3 < u.length;omega)]
    exact (by decide : 5 < 6).trans (h _ (List.getElem_mem _))
  · obtain ⟨_,a,b,c⟩ := v.1
    have y : Dynamics.take s w.length = a := Subtype.ext (by
      change s.val.take _ = _;rw [eq,List.take_left];exact b.symm)
    rw [←code_take,y];exact c
  · intro j r k;rw [eq,List.drop_left,List.drop_append_of_le_length k.le]
    have y : w.drop j = u.drop (j-3) := by rw [show j = 3+(j-3) by omega,←List.drop_drop];simp [w,R5ZRaisedY.base,anchor]
    rw [y];exact m _
  intro j bad
  rw [l,show 3+u.length-2=u.length+1 by omega] at bad
  have less := (first_test i p q z g).mp ⟨j,bad⟩
  rw [e,f] at less;exact r.not_gt (List.lex_cons_iff.mp (List.lex_cons_iff.mp less))

theorem high_tail (a : Seven x) (b : Above 7 u) (f : TailBound x v) : TailBound x (u ++ v) := by
  induction u with
  | nil => exact f
  | cons i u ih =>
    intro j
    cases j with
    | zero => obtain ⟨_,rfl,_⟩ := a;exact le_of_lt (List.Lex.rel (b _ List.mem_cons_self))
    | succ j => exact ih (fun _ m => b _ (.tail _ m)) j

theorem blocks_tail (a : Double d) (b : Pieces ds) (h : ∀ x ∈ ds, d ≤ x) :
    TailBound (raiseY d) (ds.map raiseY).flatten := by
  induction ds with
  | nil => exact fun _ => by simp
  | cons x ds ih =>
    have y := ih b.tail (fun _ m => h _ (.tail _ m))
    have k : raiseY d ≤ raiseY x := by
      rcases (h _ List.mem_cons_self).eq_or_lt with rfl|l
      · exact le_rfl
      exact ((raw a).2.1.lt (raw b.head).2.1 l).le
    intro n
    cases n with
    | zero =>
      rw [List.drop_zero,List.map_cons,List.flatten_cons,List.append_assoc]
      exact k.trans (pre_le (List.prefix_append _ _))
    | succ n =>
      obtain ⟨_,e,hi⟩ := (raw b.head).1
      rw [List.map_cons,List.flatten_cons,e];exact high_tail (raw a).1 hi y n

def FirstBound (v : Word) (ds : Blocks) := ∀ d ∈ ds.head?, d ≤ 4 :: (v ++ raiseY d)

theorem assemble (v : Upper u) (hi : Above 7 u) (a : LettersOK ds) (k : Sorted ds) (f : FirstBound u ds) :
    Upper (u ++ (ds.map raiseY).flatten) := by
  induction ds using List.reverseRecOn with
  | nil => simpa using v
  | append_singleton ds d ih =>
    obtain ⟨b,c⟩ := List.forall_mem_append.mp a
    rw [List.forall_mem_singleton] at c
    obtain ⟨q,_,l⟩ := List.pairwise_append.mp k
    have j : FirstBound u ds := by
      cases ds with
      | nil => simp [FirstBound]
      | cons => exact f
    have g := ih b q j
    rw [List.map_append,List.map_singleton,List.flatten_append,List.flatten_singleton,←List.append_assoc]
    apply graft g c (high_tail (raw c.1).1 hi (blocks_tail c.1 (fun _ m => (b _ m).1)
      (fun _ m => le_of_not_gt (l _ m _ List.mem_cons_self))))
    cases ds with
    | nil => simp only [List.map_nil,List.flatten_nil,List.append_nil];exact f _ rfl
    | cons x ds =>
      have h : d ≤ x := le_of_not_gt (l _ List.mem_cons_self d List.mem_cons_self)
      rw [List.map_cons,List.flatten_cons,←List.append_assoc,←List.cons_append,←List.cons_append]
      exact h.trans ((j x rfl).trans (pre_le (List.prefix_append _ _) |>.trans (pre_le (List.prefix_append _ _))))

theorem initial_bound (a : Internal (4 :: u)) :
    4 :: u < 4 :: (seek initial u ++ raiseY (4 :: u)) := by
  have f := (seek_spec gap_start (.inl rfl) u).1.1
  obtain ⟨r,y,_⟩ := (raw a.1).1
  rcases seek_parts initial u with ⟨w,e,h⟩|⟨v,m,w,e,k,_⟩
  · generalize seek initial u = v at e f ⊢
    subst u
    cases w with
    | nil => rw [y];exact List.Lex.cons ((R5Z.Thin.lex_left _ _ _).mpr List.Lex.nil)
    | cons x w =>
      rcases (h _ rfl).eq_or_lt with rfl|k
      · exact first_seven a (fun _ m => (by decide : 6 < 7).trans (f _ m))
      rw [y];exact List.Lex.cons ((R5Z.Thin.lex_left _ _ _).mpr (List.Lex.rel k))
  rw [k,e,List.append_assoc];exact List.Lex.cons ((R5Z.Thin.lex_left _ _ _).mpr (List.Lex.rel (Nat.lt_succ_self _)))
end R5ZRaiseImageY

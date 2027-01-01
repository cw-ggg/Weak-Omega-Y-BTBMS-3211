import R5ZRenameYFullTrack
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZRenameYFull
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a : ℕ} {f g : ℕ → ℕ}
variable {R : Word → Word → Prop} {w z l c pre post : Word}

theorem owner_test (p : Letter.Thin s) (h : Linked (code s) 1 (code s).n) (a : 2 ≤ i) (l : i < len s) :
    ∃ m, owner (s.val.take i) (num s.val i) = some m ∧ m < num s.val i ∧
      (Low (code s) i ↔ num s.val i = m+1) := by
  have d := R5Z.Thin.active_num p (h a (l.trans_eq (code_n _).symm))
  obtain ⟨w,e⟩ := p.start
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' a
  let c := 2 :: w.take j
  have z : s.val.take (j+2) = 1::c := by rw [e];rfl
  have eq : s.val = ([1] ++ c) ++ num s.val (j+2)::s.val.drop (j+2+1) := by
    rw [val_num l,←List.drop_eq_getElem_cons l,show [1] ++ c = s.val.take (j+2) from z.symm,List.take_append_drop]
  have len₀ : ([1] ++ c).length = j+2 := by
    change (1::c).length = _;rw [←z,List.length_take,min_eq_left l.le]
  cases o : owner c (num s.val (j+2)) with
  | none => exact (List.find?_eq_none.mp o 2 (List.mem_reverse.mpr List.mem_cons_self) (decide_eq_true d)).elim
  | some m =>
    obtain ⟨b,t,k,f,y,r⟩ := owner_at o eq (by decide)
    rw [len₀] at k r
    refine ⟨m,?_,y,?_,?_⟩
    · rw [z];change owner ([1] ++ c) _ = _
      unfold owner at o ⊢;rw [List.reverse_append,List.find?_append,o];rfl
    · intro v;by_contra h₀;apply skipped o eq (by decide) h₀;rw [len₀];exact v
    intro b₀
    have peak := weak_peak k l (fun i u v => by rw [f];exact y.trans_le (r i u v)) (by rw [f];exact b₀) p t
    exact fun ⦃_ _⦄ h => (peak.high h).1.antisymm (minG h)

theorem split_part (h : i ≤ x) : s.val.drop i = part s i x ++ s.val.drop x := by
  rw [part,List.drop_take,←show (s.val.drop i).drop (x-i) = s.val.drop x by
    rw [List.drop_drop,Nat.add_sub_of_le h],List.take_append_drop]

theorem split_pre (h : i ≤ x) : s.val.take i ++ part s i x = s.val.take x := by
  rw [part,List.drop_take,←List.take_add,Nat.add_sub_of_le h]

theorem Step.walk (p : Letter.Thin s) (h : Linked (code s) 1 (code s).n) (a : 2 ≤ i)
    (l : i < len s) (l' : j < len t) (step : Step R s t i j x y) (eq : num s.val i = num t.val j)
    (next : Walk R (s.val.take x) (s.val.drop x) (t.val.drop y)) :
    Walk R (s.val.take i) (s.val.drop i) (t.val.drop j) := by
  obtain ⟨m,o,b,z⟩ := owner_test p h a l
  cases step with
  | keep u =>
    have f : m+1 < num s.val i := lt_of_le_of_ne b (Ne.symm (mt z.mpr (u a)))
    rw [List.drop_eq_getElem_cons l,List.drop_eq_getElem_cons l',←val_num l,←val_num l',←eq]
    rw [List.take_succ_eq_append_getElem l,←val_num l] at next
    exact .keep o f next
  | @hole x y b a w z' pair gr gr' left right =>
    have h₀ := z.mp fun ⦃_ _⦄ h => (gr.peak.high h).1.antisymm (minG h)
    have h₁ : num s.val b = m := Nat.succ.inj (gr.first.symm.trans h₀)
    have h₂ : num t.val a = m := Nat.succ.inj (gr'.first.symm.trans (eq.symm.trans h₀))
    rw [h₀] at o
    have k := gr.stop;have k' := gr'.stop
    rw [h₁] at left k;rw [h₂] at right k'
    rw [split_part gr.end_lt.le,split_part gr'.end_lt.le,left,right]
    apply Walk.hole pair o k k'
    rw [←left,split_pre gr.end_lt.le];exact next

theorem suffix_walk (p : Letter.Thin s) (h : Linked (code s) 1 (code s).n)
    (a : Grid s n f) (b : Grid t n g) (l : i ≤ n) (m : 2 ≤ f i)
    (digit : ∀ j, i ≤ j → j < n → num s.val (f j) = num t.val (g j))
    (step : ∀ j, i ≤ j → j < n → Step R s t (f j) (g j) (f (j+1)) (g (j+1))) :
    Walk R (s.val.take (f i)) (s.val.drop (f i)) (t.val.drop (g i)) := by
  induction l using Nat.decreasingInduction with
  | self => rw [a.size,b.size,len,len,List.drop_length,List.drop_length];exact .done _
  | of_succ i l ih =>
    exact (step _ le_rfl l).walk p h m ((a.mono l).trans_eq a.size) ((b.mono l).trans_eq b.size)
      (digit _ le_rfl l) (ih (m.trans (a.mono.monotone (Nat.le_succ _)))
        (fun j u => digit _ (by omega)) (fun j u => step _ (by omega)))

theorem Step.copy (p : Step R s t i j x y) (ps : Letter.Thin s) (pt : Letter.Thin t)
    (u₀ : Prediction (code s) (code u) r d) (v₀ : Prediction (code t) (code v) a k)
    (r₀ : 2 ≤ r) (a₀ : 2 ≤ a) (i₀ : r < i) (j₀ : a < j) :
    Step R u v (i+d) (j+k) (x+d) (y+k) := by
  cases p with
  | keep l =>
    rw [show i+1+d=i+d+1 by omega,show j+1+k=j+k+1 by omega]
    apply Step.keep;intro _ h;apply l (by omega)
    intro g x b
    have t := u₀.slide.carry (bound b) b;rw [push_right i₀.le] at t
    exact ((Failure.raised _ _ _).trans_eq (h t)).antisymm (minG b)
  | hole pair h g c e =>
    exact .hole pair (h.copy u₀ (by omega) i₀) (g.copy v₀ (by omega) j₀)
      (h.piece ps u₀ (by omega) i₀ c) (g.piece pt v₀ (by omega) j₀ e)

theorem Grip.invisible (h : Grip s e x b) (p : Letter.Thin s) (a : e ≤ j) (k : j < x) :
    ¬ (code s) second 1 j := by
  obtain ⟨_,_,u,_⟩ := h.read p
  have v := h.peak.left;have w := h.pos
  intro bit
  rw [code_take] at u
  have f := take_bit.mpr ⟨k,bit⟩
  exact (by decide : second ≠ G) ((u.fill (by omega) a (bound f)).mp f).1

theorem Track.locate (p : Track R s t n f g) (h : Grid t n g) (one : g 1 = 1)
    (q : Letter.Thin t) (l : 2 ≤ j) (b : (code t) second 1 j) :
    ∃ i, 2 ≤ i ∧ i < n ∧ g i = j ∧ g (i+1) = j+1 ∧ f (i+1) = f i+1 := by
  let i := Nat.findGreatest (fun a => g a ≤ j) n
  have u : g i ≤ j := Nat.findGreatest_spec (P:=fun a => g a ≤ j) (Nat.zero_le _) (by rw [h.zero];omega : g 0 ≤ j)
  have k := (bound b).trans_eq ((code_n _).trans h.size.symm)
  have w := h.mono.lt_iff_lt.mp (u.trans_lt k)
  have v : j < g (i+1) := by
    by_contra! z
    have : i+1 ≤ i := Nat.le_findGreatest w z
    omega
  have step := p.steps _ w
  refine ⟨i,?_,w,?_⟩
  · have z := h.mono.lt_iff_lt.mp (show g 1 < g (i+1) by rw [one];omega)
    by_contra! c
    have y : i = 1 := by omega
    have d : g i = 1 := y ▸ one
    generalize g (i+1) = a, f (i+1) = m at step v
    cases step with
    | keep => omega
    | hole _ _ r => exact r.invisible q u v b
  generalize g (i+1) = a, f (i+1) = m at step v ⊢
  cases step with
  | keep => omega
  | hole _ _ r => exact (r.invisible q u v b).elim
end R5ZRenameYFull

import R5ZRaiseGridYTrace
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaiseGridY
open OmegaY.Normalization Scale Table
open OmegaY.Expansion Dynamics
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
open R5Z.Letter hiding Stop
open R5Z.Letter.SupportY (owner)
variable {pre u v w x y t z : Word} {ds es ys xs : Blocks} {b : Books} {s : Expr}

/-- 计价后的任意 7 切口都来自同一个未吞并的原 7，且切口后的计价仍在原共同表下。 -/
theorem Trace.cut (p : Trace b pre u v) (e : v = z ++ 7 :: w) :
    ∃ a r, u = a ++ 7 :: r ∧ Trace b (pre ++ a) (7 :: r) (7 :: w) ∧ (z ≠ [] → a ≠ []) := by
  induction p generalizing z with
  | done => simp at e
  | @keep pre i m u v o l next ih =>
    cases z with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨[],_,rfl,by rw [List.append_nil];exact .keep o l next,fun h => h⟩
    | cons j z =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      obtain ⟨a,r,k,h,_⟩ := ih eq
      exact ⟨i::a,r,congrArg _ k,by simpa using h,by simp⟩
  | @hole pre m ds x y u v p l k _ _ _ _ ih =>
    rcases List.append_eq_append_iff.mp e with ⟨a,_,h⟩|⟨a,h,g⟩
    · obtain ⟨d,r,f,q,_⟩ := ih h
      refine ⟨emit (.hole m ds x) ++ d,r,by rw [f,List.append_assoc],by simpa using q,?_⟩
      obtain ⟨_,j⟩ := k.data.2.1; simp [j]
    cases a with
    | nil =>
      obtain ⟨d,r,f,q,_⟩ := ih (z:=[]) g.symm
      refine ⟨emit (.hole m ds x) ++ d,r,by rw [f,List.append_assoc],by simpa using q,?_⟩
      obtain ⟨_,j⟩ := k.data.2.1; simp [j]
    | cons i a =>
      have j : 7 ∈ lowOut m y := by rw [h];exact List.mem_append_right _ (by rw [←(List.cons.inj g).1];simp)
      exact ((low_out p.point m).1 7 j).not_ge l |>.elim

theorem agree_seven (h : Above 6 u) : Agree (pre ++ u) pre (7 :: v) := by
  intro i j y l;obtain rfl := Option.some.inj (show some 7 = some i from j)
  unfold owner;rw [List.reverse_append,List.find?_append]
  have z : u.reverse.find? (· < y) = none := List.find?_eq_none.mpr (by
    intro x k;have := h x (List.mem_reverse.mp k);simp;omega)
  rw [z];rfl

theorem suffix (o : Named.BookOrder Codec.words Y b) (p : Trace b pre u v)
    (h : Above 6 u) (f : s.val = pre ++ u) (k : Failure.Local (code s) 2) (l : 2 ≤ pre.length)
    (e : v = z ++ 7 :: (x ++ 7 :: y)) : 7 :: y < 7 :: (x ++ 7 :: y) := by
  obtain ⟨a,r,rfl,q,_⟩ := p.cut e
  obtain ⟨c,t,g,j,n⟩ := q.cut (z:=7::x) (w:=y) rfl
  rw [above_append] at h
  have h' := h.2;rw [g,above_append] at h'
  have a' : c.head? = some 7 := by
    cases c with
    | nil => exact (n (by simp) rfl).elim
    | cons => rw [List.cons_append] at g;rw [←(List.cons.inj g).1];rfl
  have z' := suffix_lt k (z:=pre ++ a) (w:=c) (l:=7 :: t) (by rw [f,g,List.append_assoc,List.append_assoc])
    (by simp;omega) a' rfl (fun _ m => h'.1 _ m)
  rw [←g] at z'
  exact ((j.change (agree_seven h'.1)).order o q).mp z'

theorem sorted_suffixes (a : Sevens xs)
    (p : ∀ z x y, xs.flatten = z ++ 7 :: (x ++ 7 :: y) → 7 :: y < 7 :: (x ++ 7 :: y)) :
    Sorted xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have c : Sevens xs := fun _ m => a _ (.tail _ m)
    have y := ih c (fun z u v e => p (x ++ z) u v (by rw [List.flatten_cons,e,List.append_assoc]))
    cases xs with
    | nil => exact List.pairwise_singleton _ _
    | cons d xs =>
      obtain ⟨t,rfl,_⟩ := a _ List.mem_cons_self
      obtain ⟨r,rfl,b⟩ := c _ List.mem_cons_self
      have k := p [] t (r ++ xs.flatten) rfl
      have f : 7 :: r ≤ 7 :: t := by
        apply le_of_not_gt;intro g
        exact k.not_ge (le_of_lt (List.Lex.cons (extend_lt (stop c) b (List.lex_cons_iff.mp g))))
      refine List.pairwise_cons.mpr ⟨?_,y⟩
      intro i m
      rcases List.mem_cons.mp m with rfl|m
      · exact f.not_gt
      exact (le_trans (le_of_not_gt ((List.pairwise_cons.mp y).1 i m)) f).not_gt

/-- 只用原实头的内部许可和真实逐片计价，不要求装后词已内部许可。 -/
theorem siblings (a : Stage w t v ys xs) : Sorted xs := by
  obtain ⟨u,e,h⟩ := a.head.2
  obtain ⟨o,p⟩ := trace_stage a e
  obtain ⟨_,s,f,k⟩ := a.head.1
  rw [e] at f
  exact sorted_suffixes a.seven fun z x y g =>
    suffix o p h f k (by decide) (z:=v ++ z) (by rw [a.eq,g,List.append_assoc])

theorem same_book {ys' xs' : Blocks} (a : Stage w t v ys xs) (c : Stage x u y ys' xs')
    (e : book w = book x) : w < x ↔ base t < base u := by
  obtain ⟨_,r,_⟩ := a.head.2
  obtain ⟨_,f,_⟩ := c.head.2
  obtain ⟨o,p⟩ := trace_stage a r
  obtain ⟨_,q⟩ := trace_stage c f
  rw [←e] at q
  rw [r,f,base,base,Thin.lex_left];simpa using p.order o q
end R5ZRaiseGridY

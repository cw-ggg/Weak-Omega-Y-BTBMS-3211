import R5ZRaiseJointBTTable
set_option maxHeartbeats 2300000
namespace R5ZRaiseJointBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRenameBT
open R5ZRenameBTFull (Move relocate colsUp)
open R5ZBTMaterial (paintAll paint_high)
open R5WReselectReview (Cut)
variable {R : Forest → Forest → Prop} {s t : Forward} {f : ℕ → ℕ} {n p : ℕ}
  {cs ds as bs : List Column} {xs ys S : List Forest} {x y : Cut} {g : Map}

theorem tall_paint (l : 0 < p) (m : p < n) (bs : List Column) :
    ∀ c ∈ bare p :: paintAll n p bs, tall c = true := by
  intro c a
  have v : stays p c = true := by
    rcases List.mem_cons.mp a with rfl|a
    · exact decide_eq_true le_rfl
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp a;exact paint_high m u
  rw [tall,decide_eq_true_eq];by_contra! h
  rcases shortest h with rfl|rfl|rfl <;> simp [stays,lowRoot,doubleRoot,l.ne'] at v

theorem exit_take (e : Exit p cs) : Exit p (cs.takeWhile tall) := by
  cases cs with
  | nil => exact e
  | cons a cs =>
    rw [List.takeWhile_cons];split
    · exact e
    intro _ h;contradiction

theorem chop (o : Preserves R) (a : Align R s t f n cs ds) (w : Link s t f)
    (l : Live s 0) (z : f 0 = 0) (no : lowRoot ∉ cs) :
    Align R s t f n (cs.takeWhile tall) (ds.takeWhile tall) := by
  induction a with
  | nil => exact .nil
  | @keep s t f n cs ds es i j k h _ _ ih =>
    let es₀ : Slots := [(0,.empty,.empty),(0,.empty,.empty)]
    have t₀ : dst f es₀ = doubleRoot := by simp [es₀,dst,z,doubleRoot,lowRoot]
    have u : ∀ e ∈ es₀, Live s e.1 := by simp [es₀,l]
    have m := rows w u k (by
      intro e r b v
      have q : Align R (s ++ [some n]) (t ++ [some n]) (extend s t f) (n+1) e.2.1.cols e.2.2.cols := by
        simp [es₀] at r;subst e;exact .nil
      simpa only [R5ZPaste.node_cols] using board_cmp.mpr (compare_all o q (w.push _) (h _ v)))
    rw [t₀] at m
    have eq : tall (src es) = tall (dst f es) := by unfold tall;exact decide_eq_decide.mpr m.lt
    rw [List.takeWhile_cons,List.takeWhile_cons,eq];split
    · exact .keep es i j k h (ih (w.push _) (l.append _) (by rw [extend,if_pos l.lt,z]) (fun m => no (.tail _ m)))
    exact .nil
  | @gap s t f n cs ds p us vs k r i j _ ih =>
    have b : 0 < p := Nat.pos_of_ne_zero (by rintro rfl;exact no (.head _))
    have c : 0 < f p := z.symm.trans_lt (w.lt _ _ l k b)
    rw [← List.cons_append,← List.cons_append,List.takeWhile_append_of_pos (tall_paint b k.lt us),
      List.takeWhile_append_of_pos (tall_paint c (w.live k).lt vs),List.cons_append,List.cons_append]
    exact .gap k r (exit_take i) (exit_take j) (ih (w.skip _ _) (l.append _) z
      (fun m => no (.tail _ (List.mem_append_right _ m))))

theorem exit_more (h : Exit p cs) (k : Exit p as) : Exit p (cs ++ as) := by
  cases cs with
  | nil => exact k
  | cons => exact h

theorem append (a : Align R s t f n cs ds) (w : Link s t f) (l : Live s 0) (z : f 0 = 0)
    (no : lowRoot ∉ cs) (i : Exit 1 as) (j : Exit 1 bs)
    (k : ∀ {u v f' n'}, Link u v f' → Live u 0 → f' 0 = 0 →
      u.length = s.length + cs.length → v.length = t.length + ds.length → Align R u v f' n' as bs) :
    Align R s t f n (cs ++ as) (ds ++ bs) := by
  induction a with
  | nil => exact k w l z rfl rfl
  | keep es a b c d _ _ ih =>
    exact .keep es a b c d (ih (w.push _) (l.append _) (by rw [extend,if_pos l.lt,z]) (fun m => no (.tail _ m))
      (fun h o e m v => k h o e (by simp at m ⊢;omega) (by simp at v ⊢;omega)))
  | @gap s t f n cs ds p us vs g r x y _ ih =>
    have b : 0 < p := Nat.pos_of_ne_zero (by rintro rfl;exact no (.head _))
    have c : 0 < f p := z.symm.trans_lt (w.lt _ _ l g b)
    rw [List.cons_append,List.cons_append,List.append_assoc,List.append_assoc]
    apply Align.gap g r (exit_more x (i.mono b)) (exit_more y (j.mono c))
    apply ih (w.skip _ _) (l.append _) z (fun m => no (.tail _ (List.mem_append_right _ m)))
    intro u v g m h o e a d
    exact k h o e (by simp [skip,paintAll] at a ⊢;omega) (by simp [skip,paintAll] at d ⊢;omega)

theorem emit_align (a : List.Forall₂ (Result S g) xs ys) (u : Word xs) (v : Word ys)
    (w : Link s t f) (l : Live s 0) (z : f 0 = 0) :
    Align (Related S g) s t f n (emit s.length xs) (emit t.length ys) := by
  induction a generalizing s t f n with
  | nil => exact .nil
  | @cons d e xs ys p _ ih =>
    have r := l.lt
    have j : 0 < t.length := z ▸ (w.live l).lt
    have mv : Move [some 0] [some 0] id s t f 1 1 (s.length-1) (t.length-1) := by
      have one (i) (m : Live [some 0] i) : i = 0 := by have : i < 1 := m.lt;omega
      refine ⟨by decide,by decide,by simp;omega,by simp;omega,?_,?_⟩
      · intro i m;rw [one i m];exact l
      intro i m;rw [one i m];exact z
    have b := relocate p.aligned mv n
    have clear : lowRoot ∉ (shift 1 (s.length-1) d).cols := by
      have db := u.cons.1.shifted (s.length-1)
      obtain ⟨_,k⟩ := db.start
      have c := db.2;rw [k,List.tail_cons] at c
      rw [k];intro h
      have := c _ ((List.mem_cons.mp h).resolve_left (by decide));contradiction
    rw [emit_cons,emit_cons]
    simp only [shift,ker_map_cols] at clear ⊢
    apply append b w l z clear (R5ZRaiseDescBT.emitExit u.cons.2 _) (R5ZRaiseDescBT.emitExit v.cons.2 _)
    intro s' t' f' n' k m h r₁ r₂
    simp only [colsUp,List.length_map] at r₁ r₂ ⊢
    rw [← r₁,← r₂];exact ih u.cons.2 v.cons.2 k m h

abbrev Match (R : Forest → Forest → Prop) (a b : Forest) :=
  Align R [some 0] [some 0] id 1 a.cols.tail b.cols.tail

theorem high_match (h : Strong x.val.val) (k : Strong y.val.val) (o : Preserves R)
    (m : Match R x.val.val y.val.val) : Match R (high x.val.val) (high y.val.val) := by
  rw [high_tall h,high_tall k]
  exact chop o m root_link ⟨0,rfl⟩ rfl (fun j => h.2 (List.mem_of_mem_tail j))

theorem high_len (h : Strong x.val.val) :
    1 + (high x.val.val).cols.tail.length = (high x.val.val).cols.length := by
  have : 0 < (high x.val.val).cols.length := by rw [cut_len];exact cut_pos ((strong_raw _).mp h).1
  rw [List.length_tail];omega

theorem rebuilt (h : Strong x.val.val) : (high x.val.val).cols.tail ++
    emit (high x.val.val).cols.length (doubles x.val.val) = x.val.val.cols.tail := by
  have l := high_len h
  have e := congrArg Tree.cols (rebuild h)
  rw [Tree.cols] at e
  rw [← List.tail_append_of_ne_nil (List.length_pos_iff.mp (by omega)),e]

theorem emitted (h : Strong x.val.val) (k : Strong y.val.val) (o : Preserves (Related S g))
    (m : Match (Related S g) x.val.val y.val.val)
    (a : List.Forall₂ (Result S g) (doubles x.val.val) ys) (v : Word ys) : ys = doubles y.val.val := by
  have u : Word (doubles x.val.val) := fun _ j => doubles_block ((strong_raw _).mp h).1 j
  have w : Word (doubles y.val.val) := fun _ j => doubles_block ((strong_raw _).mp k).1 j
  have r := high_match h k o m
  obtain ⟨z,e,l,_⟩ := high_spec h
  have no : lowRoot ∉ (high x.val.val).cols.tail := by rw [e];exact fun j => l.2 (List.mem_of_mem_tail j)
  have q := append r root_link ⟨0,rfl⟩ rfl no (R5ZRaiseDescBT.emitExit u (high x.val.val).cols.length)
    (R5ZRaiseDescBT.emitExit v (high y.val.val).cols.length) (by
      intro s t f n b i j l₁ l₂
      rw [List.length_singleton,high_len h] at l₁;rw [List.length_singleton,high_len k] at l₂
      rw [← l₁,← l₂];exact emit_align a u v b i j)
  rw [rebuilt h] at q
  have t := List.map_injective_iff.mpr tokens_inj ((compare_all o q root_link m).eq.mp rfl)
  rw [← rebuilt k] at t
  have f := congrArg board (List.append_cancel_left t)
  rcases lt_trichotomy ys (doubles y.val.val) with lt|eq|lt
  · exact (f.not_lt (emit_lt v w lt _)).elim
  · exact eq
  exact (f.not_gt (emit_lt w v lt _)).elim
end R5ZRaiseJointBT

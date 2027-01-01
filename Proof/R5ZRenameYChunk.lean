import R5ZZoneYRun
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZRenameY
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec R5ZZoneYRun
variable {x m n : ℕ} {a b c d u v w z t pre : Word} {G : Word → Word → Prop}

/-- 同一张叶表在一对非空普通区上的作用。 -/
structure Pair (G : Word → Word → Prop) (a b : Word) : Prop where
  left : Point a
  right : Point b
  live : a ≠ []
  live' : b ≠ []
  across : Across G (words.read a).term (words.read b).term

theorem normal (p : Point a) : Normal Y.score (words.read a).term := by
  obtain ⟨u,rfl⟩ := p;exact (words_ok.read u).1

theorem low_order (p : Point a) (q : Point b) (m : ℕ) :
    lowOut m a < lowOut m b ↔ val Y.score (words.read a).term < val Y.score (words.read b).term := by
  have h (x) (r : Point x) : ∃ t, unpack x = 1 :: t ∧ Above 1 t := by
    rcases (unpack_spec r).2 with e|⟨l,e,k⟩
    · exact ⟨[],e,by simp [Above]⟩
    exact ⟨_,e,List.forall_mem_cons.mpr ⟨by decide,k⟩⟩
  obtain ⟨s,e,i⟩ := h a p
  obtain ⟨r,f,j⟩ := h b q
  have g (w : Word) (l : Above 1 w) :
      (w.map (fun x => x+m-1)).map (· + 1) = w.map (· + m) := by
    rw [List.map_map];apply List.map_congr_left;intro k b;have := l _ b;dsimp;omega
  have o : unpack a < unpack b ↔ val Y.score (words.read a).term < val Y.score (words.read b).term := by
    rw [←not_le,←not_le];exact not_congr (Weak.thin_order Weak.strong_ok (normal q) (normal p))
  rw [←o,lowOut,lowOut,e,f,List.tail_cons,List.tail_cons,← Thin.lex_shift 1,g _ i,g _ j,Thin.lex_shift]
  simp

theorem Pair.order (k : Increasing Y.score Y.score G) (p : Pair G a b) (q : Pair G c d) (m : ℕ) :
    lowOut m a < lowOut m c ↔ lowOut m b < lowOut m d := by
  rw [low_order p.left q.left,low_order p.right q.right]
  exact Across.strict k p.across q.across (normal p.left) (normal q.left)

theorem chunk_append (h : a < b) (p : Above m b) (q : Stop m c) (d : Word) :
    a ++ c < b ++ d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact (lt_irrefl _ h).elim
    | cons x b =>
      cases c with
      | nil => exact List.Lex.nil
      | cons y c => exact List.cons_lt_cons_iff.mpr (.inl ((q y rfl).trans_lt (p _ List.mem_cons_self)))
  | cons x a ih =>
    cases b with
    | nil => exact (List.not_lt_nil _ h).elim
    | cons y b =>
      rw [List.cons_append,List.cons_append,List.cons_lt_cons_iff]
      exact (List.cons_lt_cons_iff.mp h).imp_right (fun ⟨e,f⟩ => ⟨e,ih f (fun _ l => p _ (.tail _ l))⟩)

theorem Pair.append (k : Increasing Y.score Y.score G) (p : Pair G a b) (q : Pair G c d)
    (su : Stop m u) (sv : Stop m v) (sw : Stop m w) (sz : Stop m z)
    (next : lowOut m a = lowOut m c → (u < w ↔ v < z)) :
    lowOut m a ++ u < lowOut m c ++ w ↔ lowOut m b ++ v < lowOut m d ++ z := by
  have i := Pair.order k p q m
  have j := Pair.order k q p m
  rcases lt_trichotomy (lowOut m a) (lowOut m c) with l|e|l
  · exact iff_of_true (chunk_append l (low_out q.left _).1 su _) (chunk_append (i.mp l) (low_out q.right _).1 sv _)
  · have r : lowOut m b = lowOut m d := le_antisymm
      (le_of_not_gt (fun f => (j.mpr f).ne e.symm)) (le_of_not_gt (fun f => (i.mpr f).ne e))
    rw [e,r,Thin.lex_left,Thin.lex_left];exact next e
  exact iff_of_false (chunk_append l (low_out p.left _).1 sw _).not_gt
    (chunk_append (j.mp l) (low_out p.right _).1 sz _).not_gt

theorem start (p : Point a) (e : a ≠ []) (m : ℕ) : ∃ l, lowOut m a = (m+1)::l :=
  (low_out p m).2.2.resolve_left (mt (empty_iff p m).mp e)

end R5ZRenameY

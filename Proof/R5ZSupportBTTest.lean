import R5ZSupportBTPrefix

/-! 从单块的局部拼接充分性和原生支撑，推出完整的严格支撑像判据。 -/
set_option maxHeartbeats 1600000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
variable {x y a b : Cut} {F G d t : Forest} {ds ws : List Forest} {i : ℕ}

def Pasting (d : Forest) := ∀ x : Cut, Strong x.val.val →
    (∀ b ∈ doubles x.val.val, d ≤ b) → best d < adjoin x.val.val d → Native (adjoin x.val.val d)

theorem doubles_sub (h : d ∈ doubles x.val.val) : d ∈ letters x.val.val := by
  rw [letters];split
  · generalize doubles x.val.val = xs at *
    cases xs with
    | nil => contradiction
    | cons => rw [prepend];split;exact .tail _ h;exact h
  exact h

theorem supplied_below (p : Supplied d) (e : support d = a.val.val) (s : Strong x.val.val)
    (k : ∀ t ∈ doubles x.val.val, d ≤ t) (l : a.val.val ≤ x.val.val) :
    best d < adjoin x.val.val d := by
  rcases p.2 with ⟨b,c,h⟩|⟨b,u,n,j⟩
  · apply (threshold p.1 h _).mpr (e.le.trans l)
    refine ⟨width_pos (R5Global.Ordinary.positive ((strong_raw _).mp s).1),?_⟩
    intro i a' z
    by_contra bad
    rw [Enough,not_le,tailAt,List.drop_eq_getElem_cons z] at bad
    have g : Gap x.val.val := by
      intro j u
      rw [← u.restore,mapped_shift u.pos]
    have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
    rw [← id (shift _ _ _),board_lt] at bad
    have w : x.val.val.cols = x.val.val.cols.take i ++ x.val.val.cols[i] :: x.val.val.cols.drop (i+1) := by
      rw [← List.drop_eq_getElem_cons z,List.take_append_drop]
    have m : (x.val.val.cols.take i).length = i := by simp [z.le]
    obtain ⟨v,r⟩ := next_smaller (by omega) p.1 g w (by rw [m];exact bad)
    rw [m] at r
    have non : x.val.val.cols[i] ≠ [] := by
      obtain ⟨_,o,q⟩ := clean_cols ((strong_raw _).mp s).1
      have mm : x.val.val.cols[i] ∈ x.val.val.cols.tail := List.mem_iff_getElem?.mpr
        ⟨i-1,by rw [List.getElem?_tail,Nat.sub_add_cancel a',List.getElem?_eq_getElem z]⟩
      intro b;rw [b,o,List.tail_cons] at mm;exact q mm
    have site : ChildAt x.val.val i := ⟨_,List.getElem?_eq_getElem z,(child_iff non).mpr v⟩
    rw [scan_site site] at r
    have b' := (shift_lt_shift 1 (i-1)).mpr r
    obtain ⟨ds,t⟩ := (p.1.shifted (i-1)).start
    rw [raw_block (x:=x) (i:=i) (cs:=x.val.val.cols.drop (i+1)) (by rw [List.drop_eq_getElem_cons z])
      ((child_iff non).mpr v),← id (shift 1 _ d),t,board_lt] at b'
    have f : tokens x.val.val.cols[i] ≤ tokens doubleRoot :=
      (List.cons_lt_cons_iff.mp b').elim le_of_lt (fun q => q.1.le)
    rcases shortest f with y|y|y
    · exact non y
    · exact s.2 (y ▸ List.getElem_mem _)
    apply r.not_ge;apply k;apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨_,?_,rfl⟩,(front site).mpr (by rw [List.getElem?_eq_getElem z,y])⟩
    obtain ⟨_,o,q⟩ := clean_cols ((strong_raw _).mp s).1
    exact (sites_mem (i:=1) (E:=x.val.val) (by rw [List.drop_one]) (by rw [o];exact q)).mpr ⟨a',site⟩
  rw [j,cap_support u n] at e
  rw [j,cap_best ((strong_raw _).mp u).1,e]
  apply l.trans_lt
  have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  conv_lhs => rw [← id x.val.val]
  rw [adjoin,board_lt]
  obtain ⟨cs,g⟩ := ((lift_block ((strong_raw _).mp u).1).shifted (x.val.val.cols.length-1)).start
  rw [e] at g;rw [g]
  simpa using prepend_columns (ds:=doubleRoot::cs) (cs:=[]) x.val.val.cols List.Lex.nil

theorem start_image (p : Supplied d) (v : Native (support d)) (j : Pasting d)
    (k : strictSupport d = []) : Image [d] := by
  obtain ⟨a,e⟩ := v
  have f := (strict_nil p e).mp k
  refine image_native.mpr ⟨by simpa [Word] using p.1,by simp [Desc],p,k,?_⟩
  rw [joinLetters,e,joinAt];split
  · exact ⟨a,by change Tree.node (a.val.val.cols ++ []) = _;rw [List.append_nil];cases a.val.val;rfl⟩
  have m : ∀ t ∈ doubles a.val.val, d ≤ t := fun _ u => (strict_piece p e u).le
  have g := j a f.1 m (supplied_below p e f.1 m le_rfl)
  rw [emit_cons,show ∀ i, emit i [] = [] from fun _ => rfl,List.append_nil];exact g

theorem nonempty_extend (h : Image ws) (n : ws ≠ []) (p : Supplied d) (v : Native (support d))
    (j : Pasting d) (k : strictSupport d ≤ ws) (r : Desc (ws ++ [d])) : Image (ws ++ [d]) := by
  obtain ⟨a,e⟩ := v
  have f : Strong a.val.val := e ▸ p.strong
  obtain ⟨x,s,t⟩ := h
  have y := join_scan s.1;rw [t] at y
  rw [scan_letters ((strong_raw _).mp s.1).1] at t
  have l (b : Forest) (m : b ∈ letters x.val.val) : d ≤ b :=
    (List.pairwise_append.mp r).2.2 _ (t ▸ m) d (.head _)
  have m : ∀ b ∈ doubles x.val.val, d ≤ b := fun _ u => l _ (doubles_sub (x:=x) u)
  have z : a.val.val ≤ x.val.val := by
    by_contra! bad
    have q := letters_strict s.1 f bad
    rcases strict_full p e with g|g
    · have fit := (strict_nil p e).mp g
      rw [high_letters f fit.2.1] at q
      split at q
      · obtain ⟨b,cs,u⟩ := List.exists_cons_of_ne_nil (letters_nonempty s)
        have b' := l b (by rw [u];exact .head _)
        rw [u] at q
        exact (fit.2.2.trans b').not_gt ((List.cons_lt_cons_iff.mp q).resolve_right
          (fun t => List.not_lt_nil _ t.2))
      exact List.not_lt_nil _ q
    rw [g,← t] at k;exact k.not_gt q
  have w := j x s.1 m (supplied_below p e s.1 m z)
  have a' : Native (joinLetters (ws ++ [d])) := by rw [join_snoc n,y];exact w
  have i : Image ws := ⟨x,s,by rw [scan_letters ((strong_raw _).mp s.1).1,t]⟩
  cases ws with
  | nil => contradiction
  | cons b bs =>
    obtain ⟨b',_,v,u,_⟩ := image_native.mp i
    refine image_native.mpr ⟨?_,r,v,u,a'⟩
    intro a m'
    change a ∈ (b::bs) ++ [d] at m'
    rcases List.mem_append.mp m' with c|c
    · exact b' _ c
    obtain rfl := List.mem_singleton.mp c;exact p.1

theorem strict_image (n : ws ≠ []) (v : ValidSupports ws) (j : ∀ d ∈ ws, Pasting d) :
    Image ws ↔ Desc ws ∧ (∀ d ∈ ws, Supplied d) ∧ Test ws := by
  constructor
  · intro h
    refine ⟨?_,?_,required h v⟩
    · obtain ⟨a,s,rfl⟩ := h
      have c := ((strong_raw _).mp s.1).1
      rw [scan_letters c];exact letters_order c
    obtain ⟨a,s,rfl⟩ := h
    rw [scan_letters ((strong_raw _).mp s.1).1];exact fun _ m => supplied s.1 m
  induction ws using List.reverseRecOn with
  | nil => contradiction
  | append_singleton ws d ih =>
    rintro ⟨r,p,k⟩
    have b := p d (by simp)
    have w := v d (by simp)
    have u := j d (by simp)
    have l := k ws d [] rfl
    by_cases e : ws = []
    · subst ws;exact start_image b w u (le_antisymm l (le_of_not_gt (List.not_lt_nil _)))
    refine nonempty_extend (ih e (fun _ m => v _ (List.mem_append_left _ m))
      (fun _ m => j _ (List.mem_append_left _ m)) ⟨(List.pairwise_append.mp r).1,
      fun _ m => p _ (List.mem_append_left _ m),?_⟩) e b w u l r
    intro a t c z
    exact k a t (c ++ [d]) (by rw [z,List.append_assoc,List.cons_append])
end R5ZSupportBT

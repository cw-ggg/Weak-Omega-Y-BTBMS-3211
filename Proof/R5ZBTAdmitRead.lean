import R5ZBTAdmitPaste
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

variable {ws : List Forest}

/-- 已有双裸块的全体次序条件给出每个实际切口的余量。 -/
theorem room_at (s : Strong x.val.val) (p : DoubleBlock d)
    (k : ∀ t ∈ doubles x.val.val, d ≤ t) : Room d x.val.val := by
  refine ⟨positive s,?_⟩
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
  obtain ⟨v,r⟩ := next_smaller (by omega) p g w (by rw [m];exact bad)
  rw [m] at r
  have non : x.val.val.cols[i] ≠ [] := by
    obtain ⟨_,o,q⟩ := clean_cols ((strong_raw _).mp s).1
    have mm : x.val.val.cols[i] ∈ x.val.val.cols.tail := List.mem_iff_getElem?.mpr
      ⟨i-1,by rw [List.getElem?_tail,Nat.sub_add_cancel a',List.getElem?_eq_getElem z]⟩
    intro b;rw [b,o,List.tail_cons] at mm;exact q mm
  have site : ChildAt x.val.val i := ⟨_,List.getElem?_eq_getElem z,(child_iff non).mpr v⟩
  rw [scan_site site] at r
  have b' := (shift_lt_shift 1 (i-1)).mpr r
  obtain ⟨ds,t⟩ := (p.shifted (i-1)).start
  rw [raw_block (x:=x) (i:=i) (cs:=x.val.val.cols.drop (i+1)) (by rw [List.drop_eq_getElem_cons z])
    ((child_iff non).mpr v),← id (shift 1 _ d),t,board_lt] at b'
  have f : tokens x.val.val.cols[i] ≤ tokens doubleRoot :=
    (List.cons_lt_cons_iff.mp b').elim le_of_lt (fun q => q.1.le)
  rcases shortest f with y|y|y
  · exact non y
  · exact s.2 (y ▸ List.getElem_mem _)
  apply r.not_ge;apply k;apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨_,?_,rfl⟩,(R5ZFan.front site).mpr (by rw [List.getElem?_eq_getElem z,y])⟩
  obtain ⟨_,o,q⟩ := clean_cols ((strong_raw _).mp s).1
  exact (sites_mem (i:=1) (E:=x.val.val) (by rw [List.drop_one]) (by rw [o];exact q)).mpr ⟨a',site⟩

theorem permit_iff (s : Strong x.val.val) (t : Supplied d) :
    (∃ y, Admission x y d) ↔ (∀ b ∈ doubles x.val.val, d ≤ b) ∧ support d ≤ x.val.val := by
  obtain ⟨p,_,_,e⟩ := supplied_iff.mp t
  constructor
  · rintro ⟨y,h⟩
    exact ⟨((install_iff s p).mp ⟨y,h.2.2.symm⟩).2.1,support_necessary p h⟩
  rintro ⟨v,w⟩
  obtain ⟨y,r⟩ := pasting t x s v ((threshold p e (room_at s p v)).mpr w)
  exact ⟨y,(install s p r).1⟩

theorem least (t : Supplied d) (v : Native (support d)) :
    ∃! a : Cut, support d = a.val.val ∧ Least d a := least_install t v (pasting t)

theorem strict_iff (n : ws ≠ []) (v : ValidSupports ws) :
    Image ws ↔ Desc ws ∧ (∀ d ∈ ws, Supplied d) ∧ Test ws := by
  by_cases h : ∀ d ∈ ws, Supplied d
  · exact strict_image n v (fun _ m => pasting (h _ m))
  refine iff_of_false ?_ (fun t => h t.2.1)
  rintro ⟨a,s,rfl⟩;apply h;rw [scan_letters ((strong_raw _).mp s.1).1]
  exact fun _ m => supplied s.1 m

/-- 非首位置只比较原表，避免把未验原生的支撑编码。 -/
def Thresholds (ws : List Forest) := ∀ u d v, ws = u ++ d :: v → u ≠ [] → support d ≤ joinLetters u

theorem extend (h : Image ws) (n : ws ≠ []) (t : Supplied d) (l : Desc (ws ++ [d]))
    (r : support d ≤ joinLetters ws) : Image (ws ++ [d]) := by
  obtain ⟨x,s,k⟩ := h
  have e := join_scan s.1
  rw [k] at e
  rw [scan_letters ((strong_raw _).mp s.1).1] at k
  have b : ∀ z ∈ doubles x.val.val, d ≤ z := fun _ m =>
    (List.pairwise_append.mp l).2.2 _ (k ▸ doubles_sub (x:=x) m) _ (.head _)
  obtain ⟨y,g⟩ := (permit_iff s.1 t).mpr ⟨b,r.trans_eq e⟩
  have w : Native (joinLetters (ws ++ [d])) := ⟨y,by rw [join_snoc n,e,g.2.2]⟩
  have q : Image ws := ⟨x,s,by rw [scan_letters ((strong_raw _).mp s.1).1,k]⟩
  cases ws with
  | nil => contradiction
  | cons a p =>
    obtain ⟨u,_,v,f,_⟩ := image_native.mp q
    refine image_native.mpr ⟨?_,l,v,f,w⟩
    intro z m
    change z ∈ (a::p) ++ [d] at m
    rcases List.mem_append.mp m with j|j
    · exact u _ j
    obtain rfl := List.mem_singleton.mp j;exact t.1

theorem thresholds (h : Image ws) : Thresholds ws := by
  intro u d v e n
  obtain ⟨a,b,l,t⟩ := image_step (t:=d) (ws:=u)
    (image_of_prefix (ds:=v) (by rw [List.append_assoc];exact e ▸ h) (by simp)) n
  have p : DoubleBlock d := by
    obtain ⟨x,s,r⟩ := h
    rw [scan_letters ((strong_raw _).mp s.1).1] at r
    exact letters_block s.1 (d:=d) (by rw [r,e];simp)
  rw [← l,join_letters t.1];exact support_necessary p t

theorem read_iff : Image (d :: ws) ↔ Desc (d :: ws) ∧ (∀ t ∈ d :: ws, Supplied t) ∧
    Native (support d) ∧ strictSupport d = [] ∧ Thresholds (d :: ws) := by
  constructor
  · intro h
    obtain ⟨_,l,_,k,_,e⟩ := image_native.mp h
    refine ⟨l,?_,join_prefix e,k,thresholds h⟩
    obtain ⟨x,s,r⟩ := h
    rw [scan_letters ((strong_raw _).mp s.1).1] at r
    rw [← r];exact fun _ m => supplied s.1 m
  induction ws using List.reverseRecOn with
  | nil =>
    rintro ⟨_,t,v,k,_⟩
    have p := t d (.head _)
    exact start_image p v (pasting p) k
  | append_singleton ws b ih =>
    rintro ⟨l,t,v,k,r⟩
    rw [← List.cons_append] at l t r ⊢
    have u := ih ⟨(List.pairwise_append.mp l).1,fun _ m => t _ (List.mem_append_left _ m),v,k,
      fun a q c e => r a q (c ++ [b]) (by rw [e,List.append_assoc,List.cons_append])⟩
    exact extend u (by simp) (t _ (by simp)) l (r _ _ [] rfl (by simp))
end R5ZBTAdmit

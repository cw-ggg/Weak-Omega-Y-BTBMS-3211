import R5ZRaiseJointBTCap
set_option maxHeartbeats 2300000
namespace R5ZRaiseJointBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRenameBT
open R5WReselectReview (Cut)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forest_ready)
open R5ZRaiseImageBT (Input)
open R5ZRaisedBT (Book Charged Paired vals Valid)
variable {a b : Forest} {x y : Cut} {xs ys S : List Forest} {g : Map}

theorem letter_support (u : Strong x.val.val) (m : a ∈ letters x.val.val) :
    atoms a ⊆ atoms (dropBase x.val.val) := by
  have r : x.val.val = fullHead (dropBase x.val.val) := by
    conv_lhs => rw [← R5ZPaste.node_cols x.val.val,(R5ZRaiseImageBT.regular_tail u).1]
    rfl
  have v : vals x.val.val = values (dropBase x.val.val) := by unfold vals;rw [r];rfl
  rw [← support_exact,← R5ZTreeSB.dir_names,← support_eq,← v,R5ZRaiseTagsBT.vals_eq _ r]
  intro z h
  obtain ⟨w,k,t⟩ := R5ZTreeSB.mem_directory.mp h
  exact R5ZTreeSB.mem_directory.mpr ⟨_,R5ZRaiseTagsBT.letter_names u
    (by rw [scan_letters ((strong_raw _).mp u).1];exact m) (supplied u m) k,t⟩

theorem prepended (o : Preserves (Related S g))
    (p : Align (Related S g) [some 0] [some 0] id 1 a.cols b.cols)
    (t : List.Forall₂ (Result S g) xs ys) (k : a ∈ prepend a xs → Result S g a b) :
    List.Forall₂ (Result S g) (prepend a xs) (prepend b ys) := by
  cases t with
  | nil => exact .cons (k (.head _)) .nil
  | @cons d e xs ys h q =>
    have l : a < d ↔ b < e := by
      simpa only [R5ZPaste.node_cols] using (board_cmp.mpr (compare_all o p root_link h.aligned)).lt
    rw [prepend] at k;rw [prepend,prepend]
    by_cases i : d ≤ a
    · rw [if_pos i] at k
      rw [if_pos i,if_pos (not_lt.mp (mt l.mpr i.not_gt))];exact .cons (k (.head _)) (.cons h q)
    rw [if_neg i,if_neg (l.mp (lt_of_not_ge i)).not_ge];exact .cons h q

theorem read (u : Strong x.val.val) (v : Strong y.val.val)
    (h : Table.Valid B.score S) (f : On S g) (sub : atoms (dropBase x.val.val) ⊆ S)
    (m : Match (Related S g) x.val.val y.val.val) :
    List.Forall₂ (Result S g) (scanLetters x.val.val) (scanLetters y.val.val) := by
  have o : Preserves (Related S g) := fun _ _ _ _ a b => Related.lt f h a b
  have p := high_match u v o m
  have q := lift_align p
  have plus : 1 < cut x.val.val ↔ 1 < cut y.val.val := by
    rw [← cut_len,← cut_len,← high_len u,← high_len v,Nat.lt_add_right_iff_pos,
      Nat.lt_add_right_iff_pos,List.length_pos_iff,List.length_pos_iff];exact p.same.empty.symm.not
  obtain ⟨ys,_,r⟩ := parallel (fun _ j => supplied u (doubles_sub j))
    (fun _ j => List.Subset.trans (letter_support u (doubles_sub j)) sub) h f
  have w : Word ys := by
    intro e j;obtain ⟨_,b,k⟩ := Table.memberRight r j;exact (shape k (supplied u (doubles_sub b)).1).1
  obtain rfl := emitted u v o m r w
  rw [scan_letters ((strong_raw _).mp u).1,scan_letters ((strong_raw _).mp v).1,letters,letters]
  by_cases d : 1 < cut x.val.val
  · rw [if_pos d,if_pos (plus.mp d)]
    apply prepended o q r
    intro j
    have a : lift (high x.val.val) ∈ letters x.val.val := by rw [letters,if_pos d];exact j
    obtain ⟨z,t⟩ := actual f h (supplied u a) (List.Subset.trans (letter_support u a) sub)
    have eq := (board_cmp.mpr (compare_all o q root_link t.aligned)).eq.mp rfl
    simp only [R5ZPaste.node_cols] at eq;rw [eq];exact t
  rw [if_neg d,if_neg (mt plus.mpr d)];exact r

/-- 对原册中的字母逐个重写普通叶，允许在新册中留下缺口。 -/
def remap (b c : Book) (xs : List Forest) := xs.mapM (R5ZZoneBTRun.rename (relabel b c))

structure Readback (b c : Book) (xs : List Forest) (z : Forest) : Prop where
  mapped : remap b c xs = some (scanLetters z)
  valid : Valid (scanLetters z)
  joined : joinLetters (scanLetters z) = z
  letters : List.Forall₂ (Result (tags b) (relabel b c)) xs (scanLetters z)

variable {b₀ c : Book} {ls : List Layer} {z : Forest}

theorem reread (u : Input b₀ xs) (h : Extension b₀ c)
    (p : Paired (Charged b₀) ls (vals (joinLetters xs))) (q : Paired (Charged c) ls ys)
    (j : install false ((extractZones false (joinLetters xs)).1,ys.map plain) = some z) :
    Readback b₀ c xs z := by
  obtain ⟨check,s,eq⟩ := u.valid.decode
  obtain ⟨x,e⟩ := R5ZPaste.check_iff.mp check
  have full := u.full
  rw [e] at s eq p j full
  obtain ⟨t,k,w,a⟩ := table s h p q
  obtain rfl := Option.some.inj (j.symm.trans k)
  have old : Table.Valid B.score (tags b₀) := by
    rw [tags,← full,← support_eq]
    apply forest_ready.valid
    have st : x.val.val = fullHead (dropBase x.val.val) := by
      conv_lhs => rw [← R5ZPaste.node_cols x.val.val,(R5ZRaiseImageBT.regular_tail s).1]
      rfl
    have n := (R5ZRaiseImageBT.upper_values u.valid).1
    rw [e,vals,st] at n;exact n
  have r := read s w old h.onLabels (by rw [full];exact List.Subset.refl _) a
  rw [eq] at r
  have v := (R5ZRaisedBT.readable w).mp
    (R5ZRaisedBT.local_iff.mpr (R5ZPaste.check_iff.mpr ⟨t,rfl⟩))
  exact ⟨Table.map_iff.mpr (r.imp (fun _ _ i => i.run)),v.1,v.2,r⟩

theorem Readback.support (r : Readback b₀ c xs z) (a : Forest) :
    (∃ y ∈ scanLetters z, a ∈ atoms y) ↔
      ∃ x ∈ xs, ∃ d ∈ atoms x, relabel b₀ c d = some a := by
  constructor
  · rintro ⟨y,k,m⟩;obtain ⟨x,j,t⟩ := Table.memberRight r.letters k
    obtain ⟨d,l,_,g⟩ := t.support.mp m;exact ⟨x,j,d,l,g⟩
  rintro ⟨x,j,d,l,g⟩;obtain ⟨y,k,t⟩ := Table.memberLeft r.letters j
  obtain ⟨i,s,p⟩ := mem_atoms.mp l
  obtain ⟨_,_,e⟩ := Table.memberLeft t.pairs (by rw [values_eq];exact s)
  obtain ⟨_,_,w⟩ := e.2.2.each p
  exact ⟨y,k,t.support.mpr ⟨_,l,w.1,g⟩⟩
end R5ZRaiseJointBT

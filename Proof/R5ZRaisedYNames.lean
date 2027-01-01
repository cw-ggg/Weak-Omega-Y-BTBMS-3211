import R5ZRaisedYOrder
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaisedY
open R5Z R5ZZoneYRun
open R5Z.Letter (Word Blocks)
open R5Z.Letter.SupportY (owner)
open R5Z.Outer.Y (State initial delta advance hat_cons hat_one hat_nil lower_three)
variable {v w pre t r : Word} {m n j x : ℕ} {c : State}

theorem hat_tail (a : Above m t) (l : 0 < m) (pre v : Word) :
    Outer.Y.hat ⟨pre.reverse,m⟩ (t ++ v) = t ++ Outer.Y.hat ⟨(pre ++ t).reverse,m⟩ v := by
  induction t generalizing pre with
  | nil => simp
  | cons x t ih =>
    have k : Outer.Y.hidden ⟨pre.reverse,m⟩ x := ⟨l,a _ List.mem_cons_self⟩
    rw [List.cons_append,List.cons_append]
    have e : advance ⟨pre.reverse,m⟩ x = ⟨(pre ++ [x]).reverse,m⟩ := by simp [advance,k]
    have b := ih (fun _ z => a _ (.tail _ z)) (pre ++ [x])
    simp only [List.append_assoc,List.singleton_append] at b
    cases p : t ++ v with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp p
      simp [delta,k]
    | cons => rw [hat_cons,e,←p,b]

theorem skip_low (k : delta ⟨pre.reverse,j⟩ x = 3) (n : ℕ) :
    values (sweep false n pre (Outer.Y.hat ⟨pre.reverse,j⟩ [x])) = [] := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [hat_one,if_pos k,sweep_cons]
    cases o : owner pre (x-1) with
    | none => rfl
    | some m =>
      have h := (lower_three k).2
      unfold delta at h
      have d : x-1-m = 2 := by
        split at h
        · contradiction
        change x-1 - Outer.Y.owner (x-1) pre.reverse = 2 at h
        rwa [owner_eq o] at h
      have q : ¬ x-1 ≤ limit false m := by change ¬ x-1 ≤ m+1;omega
      simp only [if_neg q,values_keep];cases n <;> rfl

theorem prefix_values (a : Above 7 v) (s : Stop 7 r) (y : n ≤ m)
    (h : ∀ i ∈ v.head?, ¬ Outer.Y.hidden ⟨pre.reverse,j⟩ i) :
    values (sweep false n pre (Outer.Y.hat ⟨pre.reverse,j⟩ v)) <+:
      values (sweep false m pre (v ++ r)) := by
  induction n generalizing m pre j v with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    cases v with
    | nil => exact ⟨_,rfl⟩
    | cons x v =>
      have l := a x List.mem_cons_self
      have u : Above 7 v := fun _ p => a _ (.tail _ p)
      by_cases z : v = [] ∧ delta ⟨pre.reverse,j⟩ x = 3
      · obtain ⟨rfl,k⟩ := z;rw [skip_low k];exact List.nil_prefix
      have e : Outer.Y.hat ⟨pre.reverse,j⟩ (x::v) = x :: Outer.Y.hat (advance ⟨pre.reverse,j⟩ x) v := by
        cases v with
        | nil => rw [hat_one,if_neg (fun i => z ⟨rfl,i⟩)];rfl
        | cons => rfl
      rw [e,List.cons_append,sweep_cons,sweep_cons]
      cases o : owner pre x with
      | none => exact List.nil_prefix
      | some b =>
        have d : delta ⟨pre.reverse,j⟩ x = x-b := by
          rw [delta,if_neg (h _ rfl)];exact congrArg (x - ·) (owner_eq o)
        have g : b < x := of_decide_eq_true (List.find?_eq_some_iff_append.mp o).1
        by_cases q : x ≤ limit false b
        · have bx : x = b+1 := by change x ≤ b+1 at q;omega
          have k : advance ⟨pre.reverse,j⟩ x = ⟨(pre ++ [x]).reverse,b⟩ := by
            rw [advance,if_neg (h _ rfl),d,bx];simp
          let t := v.takeWhile (· > b)
          let w := v.dropWhile (· > b)
          have eq : t ++ w = v := List.takeWhile_append_dropWhile
          have i : Above b t := above_take _ _
          have p : Stop b w := stop_drop _ _
          have f : Stop b r := fun j a => (s _ a).trans (by omega)
          have z' : Stop b (Outer.Y.hat ⟨(pre ++ x::t).reverse,b⟩ w) := by
            cases e' : w with
            | nil => simp [Stop]
            | cons y w' =>
              have hy := p y (by rw [e'];rfl)
              cases w' with
              | nil => rw [hat_one];split <;> simp [Stop] <;> omega
              | cons => rw [hat_cons];simpa [Stop] using hy
          have uv : Above 7 w := by rw [←eq] at u;exact (above_append.mp u).2
          have rec' := ih (pre:=pre ++ x :: t) (j:=b) uv (by omega : n ≤ m)
            (fun _ hl e' => (p _ hl).not_gt e'.2)
          simp only [if_pos q,k,←eq,hat_tail i (by omega : 0 < b),List.append_assoc,List.singleton_append,
            (cut i z').1,(cut i z').2,(cut i (stop_append p f)).1,(cut i (stop_append p f)).2]
          obtain ⟨l',k'⟩ := rec'
          exact ⟨l',congrArg (List.cons _) k'⟩
        have k : advance ⟨pre.reverse,j⟩ x = ⟨(pre ++ [x]).reverse,0⟩ := by
          change ¬ x ≤ b+1 at q
          rw [advance,if_neg (h _ rfl),d,if_neg (by omega)];simp
        simp only [if_neg q,k,values_keep]
        exact ih u (by omega) (by simp [Outer.Y.hidden])

theorem hat_length (c : State) (v : Word) : (Outer.Y.hat c v).length = v.length := by
  rcases changed c v with e|⟨u,x,b,d⟩
  · rw [e]
  rw [d,b,List.length_append,List.length_append];rfl

theorem cap_names (a : Above 7 v) (s : Stop 7 r) : names (cap v) <+: names (4 :: (v ++ r)) := by
  rw [names,names,cap,at_four,at_four,hat_length]
  exact prefix_values (pre:=[1,2,4]) (j:=0) a s (by simp : v.length ≤ (v ++ r).length)
    (by simp [Outer.Y.hidden])

open R5Z.Cantor (Codec)
open R5Z.Cantor.Codec (words)
open R5Z.Letter hiding Stop Word Blocks
open R5ZYZone
variable {xs ds ys : Blocks}

/-- 和 rename-y 的 tag_entry 一样，只用数字扫描。 -/
theorem tag (n : ℕ) : LetterRun.entry (words.tag n) = List.replicate (n+1) [4] := by
  have seg (j : ℕ) : cut4 (List.replicate j 4) = ([],List.replicate j [4]) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ,cut4_cons,ih,List.replicate_succ];rfl
  have h : StrongRun.strong (words.tag n) = 1 :: 2 :: List.replicate (n+1) 4 := by
    change StrongRun.strong (1 :: 2 :: List.replicate (n+1) 4) = _
    rw [StrongRun.strong,if_pos (.inl (by simp))];rfl
  rw [LetterRun.entry,h,LetterRun.letters_cut4,cut4_cons,cut4_cons,seg];rfl

theorem finite_strict (a : ∀ w ∈ ds, R5ZYFirst.Native w) (b : Sorted ds)
    (z : ∀ w ∈ ds, ∀ u ∈ supportLeaves w, ∃ i, u = words.tag i) : Strict ds := by
  intro w m u h
  obtain ⟨i,rfl⟩ := z w m u ((support_exact (R5ZYFirst.native_iff.mp (a w m))).mpr h)
  have l : [4] < w := by
    obtain ⟨y,rfl,_⟩ := (a w m).1
    cases y with
    | nil =>
      obtain ⟨_,_,p,_⟩ := h
      have k := (Letter.SupportY.scan_zone p).size
      simp at k
    | cons => exact List.Lex.cons List.Lex.nil
  rw [tag,List.replicate_succ]
  cases ds with
  | nil => contradiction
  | cons x ds =>
    rcases List.mem_cons.mp m with rfl|m
    · exact List.Lex.rel l
    exact List.Lex.rel (l.trans_le (le_of_not_gt ((List.pairwise_cons.mp b).1 _ m)))

theorem rejoin (k : ds = [] ∨ Admissible ds) : LetterRun.letters (YRestore.joinLetters ds) = ds := by
  rcases k with rfl|k
  · rfl
  obtain ⟨_,⟨e,f⟩,_⟩ := entry_image.mp k
  rw [YRestore.join_entry e f];exact (LetterRun.graph e).mpr f

theorem Frame.admitted (a : Frame t v xs ds) (b : Sorted xs) (h : NeedCap v ds → Internal (4 :: v))
    (fin : ∀ z ∈ words.directory (names (4 :: t)), ∃ i, z = words.tag i)
    (blocks : ∀ d ∈ ds, ∀ z ∈ supportLeaves d, ∃ i, z = words.tag i) :
    topped v ds = [] ∨ Admissible (topped v ds) := by
  have n := a.native h
  have p := a.sorted b
  have j : Strict (topped v ds) := by
    refine finite_strict n p ?_
    intro d m z l
    rcases member m with r|⟨_,rfl⟩
    · exact blocks _ r _ l
    obtain ⟨y,g,k⟩ := member_directory.mp l
    apply fin
    rw [a.eq];exact member_directory.mpr ⟨y,(cap_names a.high.1 (stop a.seven)).subset g,k⟩
  generalize topped v ds = bs at *
  cases bs with
  | nil => exact .inl rfl
  | cons => exact .inr (R5ZYFirst.admissible_iff.mpr ⟨fun _ m => R5ZYFirst.native_iff.mp (n _ m),p,j⟩)
end R5ZRaisedY

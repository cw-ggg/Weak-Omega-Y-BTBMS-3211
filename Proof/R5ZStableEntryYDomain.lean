import R5ZStableY
import R5ZRaiseTagsY
import R5ZRaisedInsideY
import R5ZCantorSevenLimit

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZStableEntryY
open R5Z R5Z.Cantor R5ZHeadWF R5ZZoneYRun R5ZTreeY R5ZYZone R5ZRaisedY R5ZStableY
open R5Z.Letter hiding Stop High Scan
open R5Z.Outer.Y (State initial good Candidate)
open OmegaY.Expansion.Dynamics (Expr)
variable {w v : Word} {c : State}

theorem good_iff : good c v ↔ High c v ∧ Outer.Y.star c v = false := by
  induction v generalizing c with
  | nil => simp [good,High,Above,show ∀ c, Scan c [] by intro;trivial]
  | cons i v ih =>
    rw [good,high_cons,ih]
    cases v with
    | nil => simp [and_assoc,and_left_comm,and_comm]
    | cons => simp [and_assoc]

theorem candidate (a : RealHead w) : stable w = true ↔ Candidate w.tail := by
  obtain ⟨_,rfl,_⟩ := a.2
  rw [stable_iff,Candidate,good_iff];rfl

/-- 在原始名字上直接读帽、反拼。没有经过压名。 -/
theorem raw (a : RealHead w) (h : stable w = true) :
    demand w = fullHead w ∧ hat (fullHead w) = w ∧
    raisedLetters (fullHead w) = some [w] ∧ raisedRestore [w] = fullHead w := by
  obtain ⟨v,rfl,_⟩ := a.2
  obtain ⟨n,b,k⟩ := stable_iff.mp h
  have p := (changed_star b).1.mpr k
  have z : hat (base v) = 4 :: v := by rw [hat_base,if_neg n,p]
  have r : demand (4 :: v) = base v := by rw [←z,demand_hat b]
  refine ⟨r,z,?_,?_⟩
  · have q : cut7 v = (v,[]) := by
      clear * - b
      have t := b.1
      clear b
      induction v with
      | nil => rfl
      | cons x v ih =>
        rw [cut_cons,ih (fun _ m => t _ (.tail _ m)),split7,if_neg (t _ List.mem_cons_self).ne']
    change raisedLetters (base v) = _
    rw [letters q (List.Forall₂.nil : Pairs [] []),topped,if_neg n,cap,p];rfl
  rw [raisedRestore,r,if_pos z];simp; rfl

theorem plain (a : RealHead w) (h : stable w = true) :
    atHead true w = atHead false w ∧ trees w = (names w).map Named.tail ∧
    (book w).high = [] ∧ (book w).old = supportLeaves w := by
  have ex := stable_empty a h
  have q := empty_only (sound a.1) ex
  have t : trees w = (values (atHead true w)).map Named.tail := (only_empty q).2
  have b : atHead true w = atHead false w := by
    obtain ⟨g,e,l,rfl⟩ := actual a.1 true
    have j := legal_low l (fun _ _ _ m => q _ _ _ (by rw [e];exact .tail _ (.tail _ (.tail _ m))))
    rw [e,at_four,j.scan le_rfl]
  rw [b] at t
  exact ⟨b,t,plain_book a.1 ex⟩

theorem small (f : yFace.Fin w) : ∀ x ∈ names w, Y.score x < Small.limit := by
  apply (Codec.word_ready.safe_directory (native_names f.1.1)).mpr
  intro z m
  obtain ⟨i,rfl⟩ := f.2 _ m
  exact ⟨i,rfl,Codec.words_ok.index i⟩

theorem width (f : yFace.Fin w) :
    ∃ m, Codec.words.width (supportLeaves w) = some m ∧
    ∀ k, m ≤ k ↔ ∀ i, Codec.words.tag i ∈ supportLeaves w → i < k := by
  obtain ⟨m,g,p⟩ := Codec.word_ready.safe_width (native_names f.1.1) (small f)
  refine ⟨m,g,fun k => (p k).trans ⟨fun e i b => e _ b i rfl,?_⟩⟩
  rintro e _ b i rfl;exact e i b

theorem index (f : yFace.Fin w) {z : Word} (t : z ∈ supportLeaves w) :
    ∃ i, z = Codec.words.tag i ∧ Small.indexY z = some i ∧
      Codec.words.moveSmall Codec.forests z = some (Codec.forests.tag i) ∧
      Codec.forests.moveSmall Codec.words (Codec.forests.tag i) = some z := by
  obtain ⟨i,rfl⟩ := f.2 _ t
  exact ⟨i,rfl,Small.readY _,Codec.words_ok.move_tag _ _,Codec.forests_ok.move_tag _ _⟩

theorem single (f : yFace.Fin w) : Admissible [w] :=
  R5ZYFirst.admissible_iff.mpr ⟨List.forall_mem_singleton.mpr f.1.1,List.pairwise_singleton _ _,strictY f⟩

theorem support (f : yFace.Fin w) : R5ZYFirst.K w = [] ∧
    IsLeast {v : Word | ∃ s : Expr, v = s.val ∧ R5ZYFirst.Fits w s} (YRestore.support w) ∧
    ∀ z, z ∈ supportLeaves w ↔ CnfLeaf w z := by
  obtain ⟨s,⟨r,_⟩,_⟩ := SupportY.member_run (single f) List.mem_cons_self
  obtain ⟨cs,a,b⟩ := SupportY.first_code (single f) r
  exact ⟨by rw [R5ZYFirst.K,YRestore.support_eq r,R5ZYFirst.code_eq a,b],
    R5ZYFirst.support_least (R5ZYFirst.native_iff.mpr f.1.1),fun _ =>
      (support_exact f.1.1).trans (cnf_iff f.1.1).symm⟩

theorem entry (f : yFace.Fin w) (h : stable w = true) :
    ∃ s : Expr, Epsilon s ∧ Entry s [w] ∧ LetterRun.entry s.val = [w] ∧
      YRestore.restoreY [w] = s.val ∧ YRestore.joinLetters [w] = StrongRun.strong s.val ∧
      treeHead w = w ∧ Named.heads (tree w) = [w] ∧ R5ZTreeY.pack (w.length+1) (tree w) = w ∧
      raisedLetters (fullHead w) = some [w] ∧ raisedRestore [w] = fullHead w := by
  obtain ⟨s,⟨e,k⟩,_⟩ := entry_image.mp (single f)
  have j := joined f.1.2 (ds:=[]) (by simp [Pieces]) zero
  rw [show R5ZTreeY.raw [] [] = [] from rfl,List.append_nil] at j
  exact ⟨s,e,k,(LetterRun.graph e).mpr k,YRestore.restore_entry e k,YRestore.join_entry e k,
    j.2.1,head_only f.1,(native_tree (R5ZYFirst.native_iff.mpr f.1.1)).2.1,(raw f.1 h).2.2⟩

theorem above_seven (f : yFace.Fin w) (h : stable w = true) :
    Queries.Seven.bound < Y.score (YRestore.restoreY [w]) := by
  rw [Queries.Seven.bound, Queries.words.lt _ _ Queries.Seven.edge_fixed (recoverY f).1,
    Queries.Seven.edge_blocks,(recoverY f).2]
  obtain ⟨v,rfl,_⟩ := f.1.2
  obtain ⟨n,b,_⟩ := stable_iff.mp h
  cases v with
  | nil => contradiction
  | cons => exact List.Lex.rel (List.Lex.cons (List.Lex.rel (b.1 _ List.mem_cons_self)))

end R5ZStableEntryY

import R5ZRenameYScan
import R5ZYFirst
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRenameY
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec R5ZZoneYRun
variable {x m n : ℕ} {a b c d u v w z t pre : Word} {xs ys ds : Blocks}
variable {f : Word → Option Word}

theorem tag_entry (n : ℕ) : LetterRun.entry (words.tag n) = List.replicate (n+1) [4] := by
  have seg (j : ℕ) : cut4 (List.replicate j 4) = ([],List.replicate j [4]) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ,cut4_cons,ih,List.replicate_succ];rfl
  have h : StrongRun.strong (words.tag n) = 1 :: 2 :: List.replicate (n+1) 4 := by
    change StrongRun.strong (1 :: 2 :: List.replicate (n+1) 4) = _
    rw [StrongRun.strong,if_pos (.inl (by simp))];rfl
  rw [LetterRun.entry,h,LetterRun.letters_cut4,cut4_cons,cut4_cons,seg];rfl

theorem minimal_lt (h : R5ZYZone.Actual w z) (s : Double w) : [4] < w := by
  obtain ⟨m,l,k,_⟩ := h
  have b := (scan_zone k).size
  obtain ⟨t,rfl,_⟩ := s
  cases t with
  | nil => simp at b
  | cons => exact List.Lex.cons List.Lex.nil

theorem tag_strict (p : ∀ w ∈ xs, Prepared w) (s : Sorted xs)
    (h : ∀ w ∈ xs, ∀ z ∈ supportLeaves w, ∃ i, z = words.tag i) : R5ZYZone.Strict xs := by
  intro w a z b
  obtain ⟨j,rfl⟩ := h w a z ((p w a).support.mpr b)
  have g := minimal_lt b (p w a).shape
  rw [tag_entry,List.replicate_succ]
  cases xs with
  | nil => contradiction
  | cons x xs =>
    apply List.Lex.rel
    rcases List.mem_cons.mp a with rfl|a
    · exact g
    exact g.trans_le (le_of_not_gt ((List.pairwise_cons.mp s).1 w a))

def directory (xs : Blocks) := words.directory (xs.flatMap names)

def compressAll (xs : Blocks) := xs.mapM (rename (words.low (directory xs)))

theorem directory_mem : z ∈ directory xs ↔ ∃ w ∈ xs, z ∈ supportLeaves w := by
  simp only [directory,supportLeaves,member_directory,List.mem_flatMap]
  constructor
  · rintro ⟨v,⟨w,a,b⟩,h⟩;exact ⟨w,a,v,b,h⟩
  rintro ⟨w,a,v,b,h⟩;exact ⟨v,⟨w,a,b⟩,h⟩

theorem directory_valid (p : ∀ w ∈ xs, R5ZYZone.Internal w) : Table.Valid Y.score (directory xs) := by
  apply word_ready.valid
  intro v m
  obtain ⟨w,a,b⟩ := List.mem_flatMap.mp m
  exact native_names (p _ a) v b

theorem sorted {G : Word → Word → Prop} (q : List.Forall₂ (Walk G [1,2]) xs ys) (k : Increasing Y.score Y.score G)
    (s : Sorted xs) : Sorted ys := by
  induction q with
  | nil => exact .nil
  | cons h t ih =>
    obtain ⟨l,r⟩ := List.pairwise_cons.mp s
    refine List.pairwise_cons.mpr ⟨?_,ih r⟩
    intro v b
    obtain ⟨u,a,p⟩ := Table.memberRight t b
    exact mt (Walk.order k h p).mpr (l u a)

theorem lower_restrict (p : ∀ w ∈ xs, R5ZYZone.Internal w) (h : w ∈ xs) :
    Increasing Y.score Y.score (Used w (words.low (directory xs))) :=
  restrict (lower (directory_valid p)) (fun _ _ b => ⟨directory_mem.mpr ⟨_,h,b.1⟩,b.2⟩)

theorem compressed_all (p : ∀ w ∈ xs, R5ZYZone.Internal w) (s : Sorted xs) :
    ∃ ys, compressAll xs = some ys ∧ (∀ w ∈ ys, Prepared w) ∧ Sorted ys ∧ R5ZYZone.Strict ys ∧
      ys.mapM (rename (words.high (directory xs))) = some xs := by
  let f := words.low (directory xs)
  obtain ⟨ys,e⟩ : ∃ ys, xs.mapM (rename f) = some ys := by
    apply Table.map_all.mpr
    intro w m;apply rename_defined.mpr
    exact fun x h => low_total _ _ (directory_mem.mpr ⟨w,m,h⟩)
  have a := Table.map_iff.mp e
  have k := lower (directory_valid p)
  have q (v) (b : v ∈ ys) : Prepared v ∧ ∀ z ∈ supportLeaves v, ∃ i, z = words.tag i := by
    obtain ⟨w,h,r⟩ := Table.memberRight a b
    have u := lower_restrict p h
    refine ⟨prepared (p _ h) u r,?_⟩
    intro z g
    obtain ⟨_,_,j⟩ := ((renamed (p _ h) u r).2.2.2.2.1 z).mp g
    obtain ⟨i,_,rfl⟩ := Option.map_eq_some_iff.mp j
    exact ⟨i,rfl⟩
  have d : Sorted ys := by
    apply sorted _ k s
    apply List.forall₂_iff_get.mpr
    refine ⟨a.length_eq,?_⟩
    intro j b c
    exact walk (p _ (List.getElem_mem b)) k
      (fun _ _ g => ⟨directory_mem.mpr ⟨_,List.getElem_mem b,g.1⟩,g.2⟩) ((List.forall₂_iff_get.mp a).2 j b c)
  refine ⟨ys,e,fun _ m => (q _ m).1,d,tag_strict (fun _ m => (q _ m).1) d (fun _ m => (q _ m).2),?_⟩
  apply Table.reverse_map e
  intro w m v h
  apply inverse (p _ m) (lower_restrict p m) h
  rintro x y ⟨_,b⟩
  obtain ⟨i,j,rfl⟩ := Option.map_eq_some_iff.mp b
  rw [high,words_ok.index];exact (Table.lookup (directory_valid p).order).mp j

theorem compressed_strict (p : R5ZYZone.Internal w) :
    ∃ t, compress w = some t ∧ Prepared t ∧ R5ZYZone.Strict [t] ∧
      rename (words.high (supportLeaves w)) t = some w := by
  obtain ⟨t,e,_,_,_,r,b⟩ := compressed p
  have q := prepared p (lower_increasing p) e
  refine ⟨t,e,q,tag_strict (by simpa using q) (List.pairwise_singleton _ _) ?_,b⟩
  intro u m z a
  obtain rfl := List.mem_singleton.mp m
  rw [r] at a
  obtain ⟨j,_,f⟩ := List.mem_map.mp a;exact ⟨_,f.symm⟩

end R5ZRenameY

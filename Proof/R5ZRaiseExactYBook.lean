import R5ZRaiseHighY
import R5ZRaiseJointY
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZRaiseExactY
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone
open R5Z.Letter (Word Blocks Sorted Admissible)
open R5ZRaiseHighY (Tables Full Candidate)
open R5ZRaiseJointY
variable {b c d : Books} {f w : Word} {bs xs ys : Blocks}

/-- 单头有限表示的输入。这里没有原头、反读或升层运行条件。 -/
structure Input (b : Books) (bs : Blocks) : Prop where
  letters : LettersOK bs
  sorted : Sorted bs
  tables : Tables b
  full : Full b (R5ZRenameY.directory bs)

/-- 两段各自按实际出现的名取有序并，保留段间的区别。 -/
structure Merge (b c d : Books) : Prop where
  left : Extension b d
  right : Extension c d
  old : ∀ x, x ∈ d.old ↔ x ∈ b.old ∨ x ∈ c.old
  high : ∀ x, x ∈ d.high ↔ x ∈ b.high ∨ x ∈ c.high

theorem Merge.unique {e : Books} (p : Merge b c d) (q : Merge b c e) : d = e := by
  have h := p.left.dst.high.eq_of_mem_iff q.left.dst.high (fun x => (p.high x).trans (q.high x).symm)
  have l := p.left.dst.old.order.eq_of_mem_iff q.left.dst.old.order (fun x => (p.old x).trans (q.old x).symm)
  cases d;cases e;exact congrArg₂ Named.Books.mk h l

theorem Input.candidate (i : Input b bs) : ∃! w, Candidate b bs w :=
  R5ZRaiseHighY.construct i.letters i.sorted i.tables i.full

/-- 合并所需的可计价性只在片树上检查。 -/
theorem together (p : Candidate b bs w) (h : RealHead f) :
    Named.Admissible Y (max f.length w.length) (trees f ++ trees w) := by
  have a := input h.1
  have k := p.admissible
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t m;rcases List.mem_append.mp m with j|j
    · exact (a.depth _ j).trans (le_max_left _ _)
    exact (k.depth _ j).trans (le_max_right _ _)
  · rw [List.flatMap_append];exact List.forall_mem_append.mpr ⟨a.native,k.native⟩
  exact List.forall_mem_append.mpr ⟨a.ordered,k.ordered⟩

theorem merge (p : Candidate b bs w) (h : RealHead f) : Merge (book f) b (common f w) := by
  have a := (R5ZTreeY.directory h.1).1
  have k := p.covers
  have r := Named.covers word_ready (together p h).toInput
  have o : Named.BookOrder words Y (common f w) := ⟨words_ok,Named.words_order,r.valid,r.high_order⟩
  have l (x) : x ∈ (common f w).old ↔ x ∈ (book f).old ∨ x ∈ b.old := by
    unfold common book
    rw [a.old,k.old,r.old,List.flatMap_append,member_directory,member_directory,member_directory]
    simp only [List.mem_append];grind
  have t (x) : x ∈ (common f w).high ↔ x ∈ (book f).high ∨ x ∈ b.high := by
    unfold common book;rw [a.high,k.high,r.high,List.flatMap_append,List.mem_append]
  exact ⟨⟨⟨words_ok,Named.words_order,a.valid,a.high_order⟩,o,fun _ m => (l _).mpr (.inl m),fun _ m => (t _).mpr (.inl m)⟩,
    ⟨⟨words_ok,Named.words_order,k.valid,k.high_order⟩,o,fun _ m => (l _).mpr (.inr m),fun _ m => (t _).mpr (.inr m)⟩,l,t⟩

/-- 即使整头尚未许可，非空片也不能在新册上获得空价。 -/
theorem paid (cnd : Candidate b bs w) (q : List.Forall₂ (Charged c) (trees w) ys) :
    List.Forall₂ (Paid c) (packets (atHead true w)) ys := by
  obtain ⟨l,f⟩ := List.forall₂_iff_get.mp (List.forall₂_map_left_iff.mp q)
  refine List.forall₂_iff_get.mpr ⟨l,?_⟩
  intro j a b
  have r := f j a b
  have m := List.get_mem (l:=packets (atHead true w)) ⟨j,a⟩
  generalize (packets (atHead true w)).get ⟨j,a⟩ = p at m r ⊢
  obtain ⟨ds,v⟩ := p
  have g := (cnd.packets_ok _ m).1
  refine ⟨g,?_,r.data⟩
  intro h
  have k := r.back;rw [h] at k
  have e : forest ds v = .tail [] := Option.some.inj k.symm
  rw [e] at g
  cases g with
  | tail =>
    obtain ⟨n,t⟩ := R5ZTreeY.member.mp m
    obtain ⟨d,y,p,_⟩ := cnd.scan
    rw [y] at t
    exact live (m:=n) p (by simpa [front] using t)

/-- 共同册中的逐片价格正是原价按该册重标的结果。 -/
theorem repriced (p : Candidate b bs w) (e : Extension b c)
    (q : List.Forall₂ (Charged c) (trees w) ys) (r : prices w = some xs) :
    xs.mapM (words.rename (relabel b c)) = some ys := by
  obtain ⟨_,g,l⟩ := batch p.admissible
  obtain rfl := Option.some.inj (g.symm.trans r)
  change List.Forall₂ (Charged (book w)) (trees w) _ at l
  rw [p.actual] at l
  exact e.values l q
end R5ZRaiseExactY

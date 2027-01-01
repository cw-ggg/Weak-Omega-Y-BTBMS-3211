import R5ZCantorLiftCover
import R5ZRaiseHighY

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZCoverY
open R5Z R5Z.Cantor R5Z.Cantor.Queries.LiftRun R5ZTreeY R5ZZoneYRun R5ZRaisedY R5ZRaiseHighY
open R5Z.Letter (Word Blocks Sorted Admissible)
variable {b : Books} {w : Blocks} {x : Word}

/-- 两边均严格递增，故逐个标签的成员等价已经确定整个目录。 -/
theorem full_iff (a : LettersOK w) : Full b (R5ZRenameY.directory w) ↔
    ∀ z, z ∈ w.flatMap yRun.site.q.support ↔
      ∃ i < b.old.length + b.high.length, z = yRun.site.c.tag i := by
  have ord : ((List.range (b.old.length + b.high.length)).map Codec.words.tag).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun l => Codec.word_ready.tag_order l)
  have mem (z : Word) : z ∈ w.flatMap yRun.site.q.support ↔ z ∈ R5ZRenameY.directory w :=
    List.mem_flatMap.trans R5ZRenameY.directory_mem.symm
  constructor
  · intro h z
    rw [mem,show R5ZRenameY.directory w = _ from h,List.mem_map]
    exact ⟨fun ⟨i,p,e⟩ => ⟨i,List.mem_range.mp p,e.symm⟩,
      fun ⟨i,p,e⟩ => ⟨i,List.mem_range.mpr p,e.symm⟩⟩
  intro h
  apply (R5ZRenameY.directory_valid a).order.eq_of_mem_iff ord
  intro z
  rw [←mem,h,List.mem_map]
  exact ⟨fun ⟨i,p,e⟩ => ⟨i,List.mem_range.mpr p,e.symm⟩,
    fun ⟨i,p,e⟩ => ⟨i,List.mem_range.mp p,e.symm⟩⟩

theorem cover_iff : CoverY b w ↔
    LettersOK w ∧ Sorted w ∧ Tables b ∧ Full b (R5ZRenameY.directory w) := by
  constructor
  · intro c
    have a : LettersOK w := fun _ m => R5ZYFirst.native_iff.mp (c.supply _ m)
    exact ⟨a,(Queries.sorted w).mp c.desc,⟨c.old,c.high,c.real⟩,(full_iff a).mpr c.full⟩
  rintro ⟨a,s,o,f⟩
  exact ⟨o.old,o.high,o.real,fun _ m => R5ZYFirst.native_iff.mpr (a _ m),
    (Queries.sorted w).mpr s,(full_iff a).mp f⟩

theorem lands_iff : LandsY b w ↔ CoverY b w ∧ StrictHigh b w := by
  rw [cover_iff]
  exact image_iff.trans (by simp only [and_assoc])

/-- 只假定覆盖时，反装与再升层均成功。实头许可恰由严格不等式决定。 -/
theorem candidate (c : CoverY b w) : ∃! x, yRun.lower b w = some x ∧
    book x = b ∧ yRun.raise x = some (b,w) ∧ (RealHead x ↔ StrictHigh b w) := by
  obtain ⟨a,s,o,f⟩ := cover_iff.mp c
  obtain ⟨x,⟨p,_,_,k⟩,_⟩ := candidate_iff a s o f
  exact ⟨x,⟨p.inverse,p.actual,p.forward,k⟩,fun _ r => Option.some.inj (r.1.symm.trans p.inverse)⟩

theorem inverse (c : CoverY b w) (k : StrictHigh b w) : ∃! x, RealHead x ∧
    book x = b ∧ yRun.raise x = some (b,w) ∧ yRun.lower b w = some x ∧
    (w = [] ∨ Admissible w) ∧ (∀ z, z ∈ supportLeaves x ↔
      z ∈ b.old ∨ ∃ h ∈ b.high, z ∈ supportLeaves h) := by
  obtain ⟨a,s,o,f⟩ := cover_iff.mp c
  obtain ⟨x,⟨h,t,p,q,m,l⟩,_⟩ := R5ZRaiseHighY.inverse a s o f k
  exact ⟨x,⟨h,t,p,q,m,by simpa only [used_iff f] using l⟩,
    fun _ r => Option.some.inj (r.2.2.2.1.symm.trans q)⟩

theorem of_raise (h : RealHead x) (p : yRun.raise x = some (b,w)) : CoverY b w ∧ StrictHigh b w :=
  lands_iff.mp ⟨x,h,p⟩

theorem real (h : RealHead x) : ∃ w, yRun.raise x = some (book x,w) ∧
    CoverY (book x) w ∧ StrictHigh (book x) w ∧ yRun.lower (book x) w = some x := by
  obtain ⟨_,_,_,_,s⟩ := stage h
  obtain ⟨_,_,p,_,q,_⟩ := R5ZRaisedInsideY.result s
  exact ⟨_,p,(of_raise h p).1,(of_raise h p).2,q⟩

theorem raise_iff (h : RealHead x) : yRun.raise x = some (b,w) ↔
    CoverY b w ∧ yRun.lower b w = some x := by
  refine ⟨fun p => ⟨(of_raise h p).1,lowerY h p⟩,?_⟩
  rintro ⟨c,q⟩
  obtain ⟨_,⟨p,_,t,_⟩,_⟩ := candidate c
  obtain rfl := Option.some.inj (p.symm.trans q)
  exact t

theorem strict_empty (e : b.high = []) : StrictHigh b w := by
  rintro _ ⟨i,k,_⟩
  simp [e] at k

theorem lands_empty (e : b.high = []) : LandsY b w ↔ CoverY b w :=
  lands_iff.trans (and_iff_left (strict_empty e))
end R5ZCoverY

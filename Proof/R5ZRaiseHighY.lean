import R5ZRaiseHighYInternal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZRaiseHighY
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone
open R5Z.Letter hiding Stop
variable {b c : Books} {w v f : Word} {bs ds ys : Blocks}

/-- 高名必须来自上层字母列中实际出现的那个下标。 -/
def Used (b : Books) (bs : Blocks) (f : Word) := ∃ i, b.high[i]? = some f ∧
  words.tag (b.old.length+i) ∈ R5ZRenameY.directory bs

theorem used_iff (d : Full b (R5ZRenameY.directory bs)) : Used b bs f ↔ f ∈ b.high := by
  refine ⟨fun ⟨_,h,_⟩ => List.mem_of_getElem? h,fun h => ⟨_,List.getElem?_idxOf h,?_⟩⟩
  rw [show R5ZRenameY.directory bs = _ from d]
  exact List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr h) _),rfl⟩

/-- 只比较实际高名。对空返回，此全称式恒真，故它不提供解码成功。 -/
def StrictHigh (b : Books) (bs : Blocks) := ∀ f, Used b bs f → ∀ w ∈ demote b bs, f < w

theorem criterion (o : Tables b) (p : Candidate b bs w) :
    (RealHead w ↔ Children w) ∧ (Children w ↔ Below b w) := by
  refine ⟨?_,(bound_iff p).symm⟩
  rw [←bound_iff p]
  refine ⟨?_,fun k => ⟨internal p o k,p.shape⟩⟩
  intro h f m
  rw [←p.actual] at m
  exact (high_size h.1 m).2.1

theorem strict_iff (d : Full b (R5ZRenameY.directory bs)) (p : Candidate b bs w) :
    StrictHigh b bs ↔ Below b w := by
  refine ⟨fun h f m => h f ((used_iff d).mpr m) _ p.inverse,?_⟩
  intro h f m x k
  obtain rfl := Option.some.inj (p.inverse.symm.trans k)
  exact h f ((used_iff d).mp m)

theorem candidate_iff (a : LettersOK bs) (s : Sorted bs) (o : Tables b)
    (d : Full b (R5ZRenameY.directory bs)) :
    ∃! w, Candidate b bs w ∧ (RealHead w ↔ Children w) ∧
      (Children w ↔ Below b w) ∧ (RealHead w ↔ StrictHigh b bs) := by
  obtain ⟨w,p,u⟩ := construct a s o d
  obtain ⟨l,h⟩ := criterion o p
  exact ⟨_,⟨p,l,h,l.trans (h.trans (strict_iff d p).symm)⟩,fun _ t => u _ t.1⟩

theorem inverse (a : LettersOK bs) (s : Sorted bs) (o : Tables b)
    (d : Full b (R5ZRenameY.directory bs)) (k : StrictHigh b bs) :
    ∃! w, RealHead w ∧ book w = b ∧ promote w = some (b,bs) ∧ demote b bs = some w ∧
      (bs = [] ∨ Admissible bs) ∧ (∀ z, z ∈ supportLeaves w ↔
        z ∈ b.old ∨ ∃ f, Used b bs f ∧ z ∈ supportLeaves f) := by
  obtain ⟨w,⟨p,_,_,l⟩,_⟩ := candidate_iff a s o d
  have h := l.mpr k
  refine ⟨w,⟨h,p.actual,p.forward,p.inverse,R5ZRaiseImageY.admitted a s
    (R5ZRaiseImageY.tagged ⟨_,d⟩),?_⟩,fun _ t => Option.some.inj (t.2.2.2.1.symm.trans p.inverse)⟩
  intro z
  rw [R5ZRaiseTagsY.support_book h,p.actual]
  simp only [used_iff d]

theorem image_iff : (∃ w, RealHead w ∧ promote w = some (b,bs)) ↔
    LettersOK bs ∧ Sorted bs ∧ Tables b ∧ Full b (R5ZRenameY.directory bs) ∧ StrictHigh b bs := by
  constructor
  · rintro ⟨w,h,p⟩
    obtain ⟨_,_,_,_,a⟩ := stage h
    obtain ⟨_,g,q,_,e,l,t⟩ := R5ZRaisedInsideY.result a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (p.symm.trans q))
    have k := g.sorted (siblings a)
    have j : LettersOK _ := fun _ m => R5ZYFirst.native_iff.mp (t _ m).1
    have r := (R5ZTreeY.directory h.1).1
    refine ⟨j,k,⟨r.valid,r.high_order,fun _ m => (l _ m).1⟩,?_,?_⟩
    · rw [←R5ZRaiseImageY.support j k g.exec.2,supportLeaves,a.values_eq];exact a.directory_eq
    rintro f ⟨_,m,_⟩ z eq
    obtain rfl := Option.some.inj (e.symm.trans eq)
    exact (l _ (List.mem_of_getElem? m)).2.1
  rintro ⟨a,s,o,d,k⟩
  obtain ⟨w,⟨h,_,p,_⟩,_⟩ := inverse a s o d k
  exact ⟨_,h,p⟩

/-- 可直接接入共同册重新计价的结果，待检验头不必已许可。 -/
theorem Candidate.reprice (p : Candidate b bs w)
    (q : List.Forall₂ (Paid c) (packets (atHead true w)) ys) :
    ∃ x u, w = 4::x ∧ lifted w ys = base u ∧ Trace c anchor x u := by
  obtain ⟨g,h,l,e⟩ := p.scan
  rw [h] at q
  obtain ⟨_,k,a⟩ := p.shape
  rw [(List.cons.inj (k.symm.trans e)).2] at a
  exact ⟨_,_,e,by rw [lifted,h];rfl,Trace.legal l q a (by simp [anchor])⟩
end R5ZRaiseHighY

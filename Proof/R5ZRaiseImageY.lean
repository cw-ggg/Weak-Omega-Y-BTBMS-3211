import R5ZRaiseImageYCommon
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaiseImageY
open R5Z R5Z.Letter R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone
open R5Z.Cantor R5Z.Cantor.Codec
variable {u v w x : Word} {ds bs xs ys : Blocks} {n : ℕ}

theorem raw_order (a : LettersOK bs) (k : Sorted bs) (b : LettersOK ds) (j : Sorted ds) :
    bs < ds ↔ raisedRestore bs < raisedRestore ds := by
  obtain ⟨_,_,_,e,_,f,rfl,_⟩ := restored a k
  obtain ⟨_,_,_,d,_,g,rfl,_⟩ := restored b j
  rw [e,d];exact f.order g

theorem raw_read (h : Upper u) : ∃ bs, LettersOK bs ∧ Sorted bs ∧ raisedLetters (base u) = some bs ∧
    raisedRestore bs = base u ∧ supportLeaves (4 :: u) = R5ZRenameY.directory bs := by
  obtain ⟨v,xs,ds,f,k⟩ := frame h
  have i : Internal (4 :: v) := internal_prefix (t:=xs.flatten)
    (by rw [List.cons_append,←f.eq];exact h.1) (high_double f.high.1)
  have p : LettersOK (topped v ds) := fun _ m => R5ZYFirst.native_iff.mp (f.native (fun _ => i) _ m)
  exact ⟨_,p,f.sorted k,f.exec.1,f.exec.2,support p (f.sorted k) f.exec.2⟩

theorem raw_iff : (Upper u ∧ raisedLetters (base u) = some bs) ↔
    LettersOK bs ∧ Sorted bs ∧ raisedRestore bs = base u := by
  constructor
  · rintro ⟨h,y⟩
    obtain ⟨ds,a,k,e,g,_⟩ := raw_read h
    obtain rfl := Option.some.inj (e.symm.trans y);exact ⟨a,k,g⟩
  rintro ⟨a,k,e⟩;exact (read_iff a k).mpr e

/-- 第一枚 ε 名空缺，第二枚单独出现。 -/
def gapLetter : Word := [4] ++ lowOut 4 (words.tag 1)

theorem gap_data : Internal gapLetter ∧ names gapLetter = [words.tag 1] ∧
    (words.read (words.tag 1)).term = .atom (words.tag 1) := by
  obtain ⟨z,f,q⟩ := Small.nativeY 1
  have e : Y.raw z = words.tag 1 := f
  have p : Point (words.tag 1) := ⟨_,e⟩
  refine ⟨R5ZTreeY.put (upper bottom) (ds:=[]) (by simp [LettersOK]) (by simp [Sorted]) (by simp) p,?_,?_⟩
  · let g : Zones := [.hole 4 [] (words.tag 1)]
    have l : Legal false [1,2,4] g :=
      .hole ⟨by simp [Pieces],fun _ => rfl,p,fun _ => mt (empty_iff p 4).mp (by decide)⟩ rfl (by simp [R5ZZoneYRun.Stop,render]) (.nil _)
    have b : gapLetter = 4 :: render g := by simp [gapLetter,g,render_hole,show render [] = [] from rfl];rfl
    rw [b,names]
    rw [at_four,l.scan le_rfl];rfl
  have r := words_ok.read z
  rw [e] at r
  apply Normal.unique Y.identify r.1 (.leaf (by rw [words_ok.tag,Small.epsilon]))
  exact r.2.trans (q.trans (words_ok.tag 1).symm)

theorem gap_directory : R5ZRenameY.directory [gapLetter] = [words.tag 1] := by
  obtain ⟨i,e,q⟩ := gap_data
  apply (R5ZRenameY.directory_valid (List.forall_mem_singleton.mpr i)).order.eq_of_mem_iff (List.pairwise_singleton _ _)
  intro x
  simp only [R5ZRenameY.directory,List.flatMap_singleton,e,member_directory,List.mem_singleton,
    exists_eq_left,q];exact List.mem_singleton

theorem gap_example : Tagged [gapLetter] ∧ Admissible [gapLetter] ∧
    (∃ u, Upper u ∧ RealHead (4 :: u) ∧ raisedRestore [gapLetter] = base u ∧
      demote (common 2) [gapLetter] = some (4 :: u)) ∧
    ¬ ∃ w, RealHead w ∧ (book w).high = [] ∧ promote w = some (book w,[gapLetter]) := by
  have a : LettersOK [gapLetter] := List.forall_mem_singleton.mpr gap_data.1
  have k : Sorted [gapLetter] := List.pairwise_singleton _ _
  have s : R5ZRenameY.directory [gapLetter] ⊆ (common 2).old := by
    rw [gap_directory];intro z m;obtain rfl := List.mem_singleton.mp m;exact List.mem_map.mpr ⟨1,by decide,rfl⟩
  obtain ⟨u,h,i,_,_,e,_,j,b⟩ := common_inverse a k s
  refine ⟨in_common.mpr ⟨2,s⟩,j.resolve_left (by simp),⟨u,h,i,e,b⟩,?_⟩
  rw [image_iff,gap_directory]
  rintro ⟨_,_,n,t⟩
  have r : n = 1 := by simpa using (congrArg List.length t).symm
  subst n
  exact (by decide : 1 ≠ 0) (words_ok.tag_inj (List.cons.inj t).1)
end R5ZRaiseImageY

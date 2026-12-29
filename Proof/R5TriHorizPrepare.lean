import R5TriHorizStrip

namespace R5TriHoriz
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
variable {X Z : Diagram} {r s : Line} {q p v n Q P x : ℕ}

/-- The physical top before the horizontal copy. -/
structure Control (X Z : Diagram) (Q P n : ℕ) : Prop where
  std : Path D Z
  prior : X <+: Z.dropLast
  size : Z.length = X.length+1+n
  fan : Strip Z Q P (X.length+1) n

theorem Control.active_zero (c : Control X Z Q P 0) : active Z = three Q P Z.length := by
  rw [←activeLine,c.size,Nat.add_zero,c.fan.base]

theorem Control.active_pos (c : Control X Z Q P n) (a : 0 < n) :
    active Z = quad Q P (X.length+1) Z.length := by
  rw [←activeLine,c.size,c.fan.tail n a le_rfl]

abbrev firstBlock (X : Diagram) (s : Line) : Block := ⟨X++[s],0⟩

theorem first_value (h : AtBlock (firstBlock X s)) (g : CanSend s x) (u : x < s.pivot) :
    (firstBlock X s).φ x = Shift.move X s x := by
  have e : (firstBlock X s).C = s := lastLine _ _
  rcases lt_or_ge x (firstBlock X s).A with a|a
  · rw [h.old _ a,move_low _ (by rw [←e]; exact a)]
  have b : x < (firstBlock X s).P := by rw [Block.P,e]; exact u
  have m : x ∈ (firstBlock X s).C.pts := by
    rw [e]; exact List.mem_of_mem_take (g (by rw [←e]; exact a) u)
  rw [h.middle a b m]
  change shiftPt (X++[s]) x = _
  rw [shiftPt,lastLine,List.length_append,List.length_singleton]; rfl

theorem first_strip (t : OK X s) (pos : 0 < v) (e : s.pivot = v)
    (a : Strip X q p v n) (b : v+n ≤ X.length)
    (eq : Shift.move X s q = Q) (ep : Shift.move X s p = P) :
    let k := firstBlock X s
    AtBlock k ∧ Strip (out k) Q P (X.length+1) n ∧ X.length+1+n ≤ (out k).length := by
  let k := firstBlock X s
  have d : k.P = v := by change (active (X++[s])).pivot = _; rw [lastLine,e]
  have h : AtBlock k := AtBlock.first t (by rw [lastLine,e]; exact pos)
  have l : k.P ≤ v := d.le
  have u : v+n < k.X.length := by change v+n < (X++[s]).length; simp; omega
  have f : Strip k.X q p v n := a.lift (List.prefix_append X [s]) pos b
  have w := f.copy h l u
  have row : line k.X v = three q p v := f.base
  have sh := h.rows v pos (by omega)
  rw [row] at sh
  have act : active k.X = s := lastLine _ _
  have value : ∀ x, x ∈ [q,p,v] → x < v → k.φ x = Shift.move X s x := by
    intro x mem lt
    apply first_value h _ (by rw [e]; exact lt)
    rw [←act]
    exact h.dom l (by omega) (by rw [row]; exact mem)
  have fq : k.φ q = Q := (value q (by simp) (sh.beforeEnd (j:=0) (by simp))).trans eq
  have fp : k.φ p = P := (value p (by simp) sh.left).trans ep
  have fv : k.φ v = X.length+1 := by
    rw [←d]; exact h.startSite.trans (by simp [k])
  exact ⟨h,by rw [←fq,←fp,←fv]; exact w.strip,by rw [←fv]; exact w.bound⟩

theorem prepare_zero (t : OK X s) (pos : 0 < v) (e : s.pivot = v)
    (a : Strip X q p v 0) (eq : Shift.move X s q = Q) (ep : Shift.move X s p = P) :
    Rewind X s (three Q P (X.length+1)) := by
  obtain ⟨z,w⟩ := t.rewind (by rw [e]; exact pos)
  have f := w.triple (by rw [e,a.base]; rfl) (by rw [e,a.base])
  rw [e,a.base] at f
  change z = three (Shift.move X s q) (Shift.move X s p) _ at f
  rwa [f,eq,ep] at w

theorem prepare_pos (t : OK X s) (pos : 0 < v) (e : s.pivot = v)
    (a : Strip X q p v n) (b : v+n ≤ X.length)
    (eq : Shift.move X s q = Q) (ep : Shift.move X s p = P) :
    let Y := out (firstBlock X s)
    Path (X++[s]) Y ∧ Control X (Y.take (X.length+1+n)) Q P n := by
  obtain ⟨h,f,bnd⟩ := first_strip t pos e a b eq ep
  let Y := out (firstBlock X s)
  let Z := Y.take (X.length+1+n)
  have len : Z.length = X.length+1+n := List.length_take.trans (min_eq_left bnd)
  have pre : X <+: Y := by
    have := h.retained
    change (X++[s]).dropLast <+: Y at this
    rwa [List.dropLast_concat] at this
  have sub : Z <+: Y := List.take_prefix _ _
  refine ⟨h.reaches,h.out_std.trans (Path.ofPrefix sub),?_,len, f.trim sub (by omega) len.ge⟩
  change X <+: Z.dropLast
  rw [List.dropLast_eq_take,len]
  exact List.prefix_take_iff.mpr ⟨List.prefix_take_iff.mpr ⟨pre,by omega⟩,by omega⟩

theorem prepare (t : OK X r) (seek : Seek X r s) (pos : 0 < v) (e : s.pivot = v)
    (a : Strip X q p v n) (b : v+n ≤ X.length)
    (eq : Shift.move X s q = Q) (ep : Shift.move X s p = P) :
    ∃ Z, Path (X++[r]) Z ∧ Control X Z Q P n := by
  have ts := t.read seek.reads
  rcases Nat.eq_zero_or_pos n with rfl|_
  · have w := prepare_zero ts pos e a eq ep
    exact ⟨_,seek.reads.trans w.reads,w.out,by rw [List.dropLast_concat],
      by simp,⟨last_new _ _ rfl,by intros; omega⟩⟩
  obtain ⟨path,c⟩ := prepare_pos ts pos e a b eq ep
  exact ⟨_,seek.reads.trans (path.trans (Path.ofPrefix (List.take_prefix _ _))),c⟩

#print axioms Control.active_zero
#print axioms Control.active_pos
#print axioms first_value
#print axioms first_strip
#print axioms prepare_zero
#print axioms prepare_pos
#print axioms prepare
end R5TriHoriz

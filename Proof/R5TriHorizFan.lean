import R5TriHorizRoot
import R5TriFrameRead

namespace R5TriHoriz
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext R5TriFrame
variable {X : Diagram} {q p v d cap cap' A Q P : ℕ} {k : Block}

theorem toStrip (a : Fan X q p v d cap) (t : Path D X) (pos : 0 < v)
    (b : v+(d-1) ≤ X.length) : Strip X q p v (d-1) := by
  refine ⟨a.three_eq t pos (by omega),?_⟩
  intro i l u
  exact a.quad_eq t l (by omega) (by omega)

theorem Strip.toFan (a : Strip X q p v (d-1)) (b : v+(d-1) < cap) : Fan X q p v d cap := by
  refine ⟨by rw [a.base],by rw [a.base],b,?_⟩
  intro i l u
  rw [a.tail i l (by omega)]; exact ⟨rfl,rfl⟩

theorem kept {Y : Diagram} (pre : X.dropLast <+: Y.dropLast) : Kept X Y (X.length-1) := by
  have len := pre.length_le
  rw [List.length_dropLast,List.length_dropLast] at len
  refine ⟨by omega,?_⟩
  intro i pos b
  have u : i ≤ X.dropLast.length := by rw [List.length_dropLast]; exact b
  exact (lineInitial (pre.trans (List.dropLast_prefix _)) u pos).trans
    (lineInitial (List.dropLast_prefix _) u pos).symm

theorem fanCopy (a : Fan X q p v d cap) (h : AtBlock k) (pre : X.dropLast <+: k.X.dropLast)
    (l : k.P ≤ v) (b : v+(d-1) < X.length) : Copied k q p v (d-1) := by
  have pos := h.src_piv.trans_le l
  have f := (kept pre).fan a pos (by omega)
  have len := pre.length_le
  rw [List.length_dropLast,List.length_dropLast] at len
  exact (toStrip f h.std pos (by omega)).copy h l (by omega)

theorem copyFan (a : Fan X q p v d cap) (h : AtBlock k) (pre : X.dropLast <+: k.X.dropLast)
    (l : k.P ≤ v) (b : v+(d-1) < X.length) (space : k.φ v+(d-1) < cap') :
    Fan (out k) (k.φ q) (k.φ p) (k.φ v) d cap' :=
  (fanCopy a h pre l b).strip.toFan space

theorem copyFanBefore (a : Fan X q p v d cap) (h : AtBlock k) (pre : X.dropLast <+: k.X.dropLast)
    (l : k.P ≤ v) (b : v+(d-1) < X.length) :
    Fan (out k) (k.φ q) (k.φ p) (k.φ v) d (k.φ cap) :=
  copyFan a h pre l b ((fanCopy a h pre l b).before cap a.space)

theorem Growth.secondFan (g : Growth k A Q P d) (pos : 0 < d) :
    Fan (out k) Q P (k.φ Q) d (k.φ P) := (g.fan pos).toFan g.space

#print axioms toStrip
#print axioms Strip.toFan
#print axioms kept
#print axioms fanCopy
#print axioms copyFan
#print axioms copyFanBefore
#print axioms Growth.secondFan
end R5TriHoriz

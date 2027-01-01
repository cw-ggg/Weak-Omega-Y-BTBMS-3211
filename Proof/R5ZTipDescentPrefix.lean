import R5ZTipDescentForest

namespace R5ZTipDescent
open R5ZTipDepth R5ZTipStruct R5ZHeadWF R5Z.Cantor.Queries
open R5Z.Cantor.Weak (Word)
open R5Z.Cantor.Codec (words forests)
open R5ZTipCompress (Input)
open R5Z.Cantor (Named)
open BTBMS (Forest)
set_option maxHeartbeats 2000000

/-- 不切到首列之前。 -/
structure Cut {α : Type} (s t : List α) : Prop where
  first : s ≠ []
  start : s <+: t
  shorter : s.length < t.length

theorem Cut.lt {α : Type} [LinearOrder α] {s t : List α} (k : Cut s t) : s < t :=
  lt_of_le_of_ne (le_of_not_gt k.start.le) (fun e => k.shorter.ne (congrArg List.length e))

theorem prefixY {c h : Word} (v : yFace.real c) (i : Cut h c) : yFace.real h ∧ h < c := by
  refine ⟨?_,i.lt⟩
  obtain ⟨u,⟨r,rfl,a⟩⟩ := v
  obtain ⟨w,e⟩ := i.start
  cases h with
  | nil => exact (i.first rfl).elim
  | cons x h =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    have b : R5ZZoneYRun.Above 6 h := fun _ j => a _ (List.mem_append_left _ j)
    obtain ⟨_,s,q,l⟩ := u
    refine ⟨⟨⟨_,rfl,fun z j => lt_trans (by decide) (b z j)⟩,
      OmegaY.Expansion.Dynamics.take s (1::2::4::h).length,?_,?_⟩,_,rfl,b⟩
    · change s.val.take _ = _
      rw [q]; exact List.take_left (l₁:=1::2::4::h)
    rw [OmegaY.Normalization.Scale.code_take]
    exact R5ZYZone.trim_local l _

open R5Z.Phys R5ZFan

theorem prefixB {c h : Forest} (v : bFace.real c) (i : Cut h.cols c.cols) : bFace.real h ∧ h < c := by
  obtain ⟨w,e⟩ := i.start
  have l : ∀ z ∈ h.cols.tail, z ∈ c.cols.tail := by
    rw [← e];cases t : h.cols with
    | nil => exact (i.first t).elim
    | cons x xs => exact fun _ m => List.mem_append_left _ m
  have a : DoubleBlock h := by
    refine ⟨?_,fun z j => v.1.1.2 _ (l z j)⟩
    have g := v.1.1.1
    unfold isDouble at g ⊢
    rw [← e] at g
    cases t : h.cols with
    | nil => exact (i.first t).elim
    | cons x xs => rw [t] at g;exact g
  refine ⟨⟨R5ZTreeBT.prefix_supplied v.1 a e.symm,fun m => v.2.1 (l _ m),fun m => v.2.2 (l _ m)⟩,?_⟩
  rw [← R5ZPaste.node_cols h,← R5ZPaste.node_cols c,board_lt]
  exact Cut.lt ⟨by simp [board,i.first],i.start.map tokens,by simpa [board] using i.shorter⟩

variable {m : ℕ} {k : Grade}

theorem evenY {p : Port Word} {c h d : Word} {w : List (Packet Word)}
    {ts : List (Named ℕ Word)} {atoms : List (Tip Word)}
    (v : yFace.real c) (i : R5ZYZone.Internal d)
    (a : Input words R5Z.Cantor.Y p.key p.depth m [] w ts)
    (l : w.length = (R5ZZoneYRun.names d).length)
    (e : (sourceY p).compressTip m k (R5ZTipCompress.YSide.frame.body d) w = some (h,atoms))
    (s : Cut h c) (kids : ∀ t ∈ collect w, TipOK (sourceY p) m (Prior yFace c) t) :
    TipOK (sourceY p) m (Prior yFace c) (.even k (R5ZTipCompress.YSide.frame.body d) w) := by
  obtain ⟨pack,fin⟩ := finiteY i a l e
  obtain ⟨real,lt⟩ := prefixY v s
  exact packed pack ⟨fin.mpr real,lt⟩ kids

theorem evenB {p : Port Forest} {c h d : Forest} {w : List (Packet Forest)}
    {ts : List (Named ℕ Forest)} {atoms : List (Tip Forest)}
    (v : bFace.real c) (i : R5ZZoneBTRun.Regular d)
    (a : Input forests R5Z.Cantor.B p.key p.depth m .empty w ts)
    (l : w.length = (R5ZZoneBTRun.values d).length)
    (e : (sourceB p).compressTip m k (R5ZTipCompress.BT.frame.body d) w = some (h,atoms))
    (s : Cut h.cols c.cols) (kids : ∀ t ∈ collect w, TipOK (sourceB p) m (Prior bFace c) t) :
    TipOK (sourceB p) m (Prior bFace c) (.even k (R5ZTipCompress.BT.frame.body d) w) := by
  obtain ⟨pack,fin⟩ := finiteB i a l e
  obtain ⟨real,lt⟩ := prefixB v s
  exact packed pack ⟨fin.mpr real,lt⟩ kids
end R5ZTipDescent

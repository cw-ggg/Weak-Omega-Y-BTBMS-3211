import R5TriFrameVertical
import R5TriSpliceCut
import R5TriQuietBand
import R5TriGeomBuild
import R5TriGeomDrop

/-! §8. Read the actual control line, keep the old columns, and cut at its A pivot. -/
set_option autoImplicit false
namespace R5TriPaste
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.AtBlock OmegaY YNext YNext.TreeBook
open R5TriFrame R5TriGeom R5TriSplice
variable {F H : Frame} {K c u m : ℕ} {b s t : Row} {X : Diagram} {M : Marks}
  {v : ℕ → ℕ} {k : Block}

theorem prepare (a : Layout K F X M) (p : Align F H K c u b b)
    (tail : Tails F X M (m+1) v) (pos : 1 ≤ m) :
    ∃ k : Block, IBLP.Path X k.X ∧ X.dropLast <+: k.X.dropLast ∧
      Nonempty (Vertical F H K c u b M k) ∧ Layout K F (out k) M := by
  obtain ⟨W,r,rfl⟩ := split_last (Nat.zero_lt_of_lt tail.terminal.1)
  obtain ⟨C,seek,control⟩ := a.vertical tail p.edge
  have pivot := Nat.zero_lt_of_lt (a.leaf p.old (p.orig.shape p.edge).2.2.1).pair.first.lt
  have h := (after_seek a.path seek (control.pivot.trans_gt pivot)).1
  have pre : (W++[r]).dropLast <+: (W++[C]).dropLast := by simp
  have q := a.path.trans seek.reads
  have table := retain a tail pos (pre.trans (List.dropLast_prefix _)) q
  refine ⟨firstBlock W C,seek.reads,pre,⟨⟨p,h,rfl,table,?_⟩⟩,
    retain a tail pos (pre.trans h.retained) (q.trans h.reaches)⟩
  change StraightA F M c u b (active (W++[C]))
  rwa [lastLine]

variable (g : Vertical F H K c u b M k) (S : Segments F H c)
include g

theorem cut (a : Layout K F X M) (tail : Tails F X M (m+1) v)
    (pre : X.dropLast <+: k.X.dropLast) : R5TriQuiet.Cut k K F X M c := by
  have p := g.align
  have e := (p.orig.shape p.edge).2.2.1
  refine ⟨g.stage,a,pre,tail.terminal.1,p.old,g.start.ge,?_,fun _ i _ l => g.thin i l⟩
  rw [g.pivot]
  exact ((a.leaf p.old e).pair.second.lt.trans
    (a.toSite p.old (.inr rfl) (.inr e) (p.orig.bounded p.old e)).1).le

theorem single (i : In F c s) (l : k.P ≤ M.A c s) : S.last c s = s :=
  (g.align.root_after S i (le_of_not_gt fun e => l.not_gt ((g.before_iff i).mpr e))).mp
    (S.finish c s)

theorem middle (i : In F c s) (l : M.A c s < k.P) :
    width k (M.B c s) = R5TriMarks.growth S c s :=
  (root_interval g.align S g.table g.stage g.first (List.prefix_refl _) g.control
    i ((g.before_iff i).mp l)).2.1

local notation "N" => R5TriMarks.build S k M

theorem edges (i : In F c s) (l : M.A c s < k.P) (j : S.child c s t) :
    Qedge (out k) ((N).prior H c t) ((N).A c t) ∧ Qedge (out k) ((N).A c t) ((N).B c t) := by
  have r := (g.before_iff i).mp l
  obtain ⟨d,_,adj⟩ := g.align.orig.follow g.align.old i
  obtain ⟨m,_,upper⟩ := (g.align.root_before S adj r).mp j
  exact root_edges g.align S g.table g.stage g.first (List.prefix_refl _) g.control m
    (upper.trans_le (adj.stop (g.align.orig.shape g.align.edge).2.2.1 r))

end R5TriPaste

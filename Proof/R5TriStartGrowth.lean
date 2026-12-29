import R5TriStartBase

namespace R5TriStart.StartRows
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext YNext.Band
noncomputable section
variable {K i m t : ℕ} {X : Diagram} {f g : ℕ → ℕ} (s : StartRows K X f g)

def col (X : Diagram) (f : ℕ → ℕ) (m : ℕ) := site X m ∘ f

include s

theorem trigger : Face (active X) f g 15 := by
  have e := s.faces 15 (by decide) le_rfl
  unfold Vertical at e
  rw [s.tail,activeLine] at e
  exact e

theorem pos : 0 < (active X).pivot := by
  rw [s.trigger.pivot]; exact s.front.pos (by decide) (by decide)

theorem block (m : ℕ) : AtBlock ⟨X,m⟩ := AtBlock.all s.valid s.pos m

theorem sub (l : m≤t) : expand X m <+: expand X t :=
  (s.block 0).ready.more (s.block 0).ctrl l

theorem high (u : i≤14) : (active X).pivot ≤ g i ∧ g i<X.length := by
  rw [s.trigger.pivot,←s.tail]
  exact ⟨(s.front.le (by decide : 15≤16) le_rfl).trans
    (s.joint.le.trans (s.side.le (Nat.zero_le _) (by omega))),s.side.strict (by omega) le_rfl⟩

theorem mark (m : ℕ) (l : i≤14) : col X f (m+1) i = col X g m i := by
  have h := s.block m
  have c := s.trigger.cell i (by omega)
  have a : (active X).minPt ≤ f i := by rw [s.trigger.left]; exact s.front.le (Nat.zero_le _) (by omega)
  have b : f i < (active X).pivot := by rw [s.trigger.pivot]; exact s.front.strict (by omega) (by decide)
  have e : shiftPt X (f i) = g i := c.mate h.ctrl
  exact (h.siteMid a b (List.mem_of_mem_take (c.left h.ctrl)) m).trans (congrArg (site X m) e)

theorem fit (m : ℕ) : col X g m 14 ≤ (expand X m).length := by
  obtain ⟨u,v⟩ := s.high (i:=14) le_rfl
  cases m with
  | zero => rw [expand_zero,List.length_dropLast];change g 14 ≤ _;omega
  | succ m => exact (s.block m).in_φ u v

/-- The two edges just beyond the retained part of each source column
pass through the last thin stair entry and the following three-point row. -/
theorem source (q : Track (expand X m) (col X g m) 14) :
    Track (expand X (m+1)) (col X f (m+1)) 16 := by
  have h := s.block m
  have old := (q.extend (s.sub (Nat.le_succ m))).switch
    (g:=col X f (m+1)) (fun _ l => s.mark _ l)
  constructor
  intro i l
  rcases lt_or_ge i 14 with u|u
  · exact old.edge _ u
  have lo : (Block.mk X m).P ≤ f (i+1) := by
    change (active X).pivot ≤ _
    rw [s.trigger.pivot]; exact s.front.le (by omega) l
  have hi : f (i+1)<(Block.mk X m).X.length :=
    (s.front.le l le_rfl).trans_lt (s.joint.trans_lt (s.high (i:=0) (by decide)).2)
  have thin : ((Block.mk X m).row (f (i+1))).count ≤ 2 := by
    change (line X _).count ≤ 2
    rcases (show i=14 ∨ i=15 by omega) with rfl|rfl
    · exact s.thin
    rw [show 15+1=16 by rfl,s.joint];exact s.blue
  have e := (Exact.same_iff h lo hi).mp (Exact.thin_width h lo hi thin)
  change Qedge _ ((Block.mk X m).φ (line X (f (i+1))).father) _ at e
  rw [(s.front.edge i l).father] at e
  exact e

theorem track (m : ℕ) : Track (expand X m) (col X g m) 14 := by
  induction m with
  | zero =>
    have bound := s.fit 0
    rw [expand_zero] at bound ⊢
    exact (s.side.slice (by decide : 14≤15)).trim (List.dropLast_prefix _) bound
  | succ m ih =>
    have h := s.block m
    have old := s.source ih
    constructor
    intro i l
    obtain ⟨lo,hi⟩ := s.high (i:=i+1) l
    have w := s.faces (i+1) (Nat.succ_pos _) (by omega)
    have rate : width (Block.mk X m) (g (i+1)) = 0 := by
      rw [Exact.pivot h (h.complex lo hi w.large)]
      change width (Block.mk X m) (line X (g (i+1))).pivot = 0
      rw [w.pivot,Exact.width_eq (k:=(Block.mk X m)) (s.front.edge i (by omega))]
      exact congrArg List.length (old.edge i (by omega)).inner
    have e := (Exact.same_iff h lo hi).mp rate
    change Qedge _ ((Block.mk X m).φ (line X (g (i+1))).father) _ at e
    rw [(s.side.edge i (by omega)).father] at e
    exact e

theorem stretch (m : ℕ) : Stretch (Block.mk X m) f (col X f (m+1)) 1 0 16 := by
  refine ⟨by decide,?_,?_⟩
  · rw [lift_nil]; exact s.source (s.track m)
  intro i _;rw [lift_nil];rfl

theorem copied (m : ℕ) (p : 0 < i) (l : i≤14) :
    Vertical (expand X (m+1)) (col X f (m+1)) (col X g (m+1)) i := by
  have h := s.block m
  have w : Vertical (Block.mk X m).X f g i := s.faces i p (by omega)
  obtain ⟨a,b⟩ := s.high l
  have aligned : Band.Aligned (Block.mk X m) g (col X g (m+1)) 1 0 i := by
    intro u _ j z
    rw [more_nil] at z
    rw [lift_nil,show j=0 by omega];rfl
  have e := w.grow h a b ((s.stretch m).slice (by omega)) aligned (Nat.zero_le _)
  rw [lift_nil,Nat.add_zero] at e
  exact e

#print axioms copied
#print axioms track
end
end R5TriStart.StartRows

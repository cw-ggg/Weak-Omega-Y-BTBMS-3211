import R5TriHorizAddress
import R5TriHorizResolve
import R5TriSpliceMap

namespace R5TriHoriz.Stage
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext R5TriFrame OmegaY YNext.TreeBook
open R5TriMarks R5TriSplice
variable {X : Diagram} {K l d m c x j : ℕ} {k : Block} {F : TreeBook.Frame} {M : Marks}
  {a s t : Row} {w : ℕ → ℕ} (b : Stage X M F c a l d k) (L : Layout K F X M)
  (T : Tails F X M (m+1) w) (p : Push F K c a l)
local notation "H" => extend F c a l
local notation "S" => p.segments
local notation "N" => build S k M

theorem copyBefore (lt : x < c) : Copy F H M N id x := by
  have h y (u : y ≤ x) := frozen S k M (u.trans_lt lt)
  exact ⟨strictMono_id,rfl,fun _ u => p.static (u.trans_lt lt),fun y u => (h y u).1,
    fun y u => (h y u).2.1,fun y u => (h y u).2.2.1,fun y u => (h y u).2.2.2⟩

theorem calmKeep {r z : Line} (h : Calm F M c r)
    (v : z.count ≤ 2 ∨ z.pivot = r.pivot ∧ 2 < r.count) : Calm H N c z := by
  rcases v with thin|⟨eq,large⟩
  · exact .inl thin
  rcases h with thin|⟨x,lt,old⟩
  · exact (large.not_ge thin).elim
  have f := frozen S k M lt
  refine .inr ⟨x,lt,?_⟩
  rw [eq,f.1,f.2.2.1]
  exact old.imp_right fun ⟨u,siteU,t⟩ => ⟨u,siteU.imp_left (by rw [In,In,p.static lt]; exact id),t⟩

theorem sameCalm {r : Line} (h : Calm F M c r) : Calm H N c r :=
  calmKeep p h (by rcases le_or_gt r.count 2 with e|e; exact .inl e; exact .inr ⟨rfl,e⟩)

include b L T p

theorem prior_rows : Kept X (out k) (M.B c F.limit) := by
  have sub := b.pre.trans b.grow.valid.retained
  have u : M.B c F.limit ≤ X.dropLast.length := by
    rw [List.length_dropLast]; have := (b.cut L T p).bound p.source; omega
  refine ⟨u.trans sub.length_le,?_⟩
  intro i l h
  exact (lineInitial sub (h.trans u) l).trans (lineInitial (List.dropLast_prefix _) (h.trans u) l).symm

theorem secondLeaf : Leaf H (out k) N c (a.bump l) := by
  have e := L.pair p.source b.adj.next
  have hi := (b.cut L T p).site_le p.source b.adj.next
  have old := (b.prior_rows L T p).pair e hi
  have g := b.grow
  refine ⟨?_,fun x h => (p.root_new x h.edge).elim,fun _ => ?_,?_⟩
  · constructor
    · rw [b.secondPrior p,b.secondA p]; exact g.edge₂
    · rw [b.secondA p,secondB p]; exact g.edge₃
    rw [b.secondA p]; exact sameCalm p old.calm
  · rw [secondB p]
    apply calmKeep p e.calm
    rcases g.calm with f|⟨r,_,z⟩
    · exact .inl f
    have rr := (b.cut L T p).row (Nat.zero_lt_of_lt e.first.lt)
      ((e.second.lt.trans_le hi).trans ((b.cut L T p).bound p.source))
    rw [rr] at r z
    exact .inr ⟨r,z⟩
  intro _ z i eq pos j adj
  have deg := OmegaY.PTO.bump_degree eq
  subst i
  rw [b.secondPrior p,b.secondA p,secondB p,b.after_second p adj]
  exact g.secondFan pos

theorem oldLeaf (e : In F c s) (le : s ≤ a) : Leaf H (out k) N c s := by
  have orig := (b.prior_rows L T p).leaf L p.source e le_rfl
  have aa := b.addrA L p e le
  have bb := b.addrB L p e le
  have pp := b.addrPrior L p e le
  refine ⟨⟨by rw [aa,pp]; exact orig.pair.first,by rw [aa,bb]; exact orig.pair.second,
    by rw [aa]; exact sameCalm p orig.pair.calm⟩,?_,?_,?_⟩
  · intro x parent
    have old := (S).root_max.mp parent
    have src := (L.frame.shape old.edge).1
    have cp := copyBefore (M:=M) (k:=k) p src
    have ax : (N).A x = M.A x := cp.A x le_rfl
    have bx : (N).B x = M.B x := cp.B x le_rfl
    have cells {r} (v : Cells F M x c s r) : Cells H N x c s r :=
      cp.cellsTo v le_rfl
        (fun t u z => b.addrA L p (L.frame.lower old.edge u z.le |> L.frame.shape |>.2.2.2) (z.le.trans le))
        (fun t u z => b.addrPrior L p (L.frame.lower old.edge u z |> L.frame.shape |>.2.2.2) (z.trans le))
    obtain ⟨u,v⟩ := orig.parent x old
    rw [aa,bb]
    refine ⟨⟨cells u.toCells,by rw [ax];exact u.pivot,by rw [bx];exact u.center⟩,
      ⟨cells v.toCells,by rw [ax,bx,aa];exact v.last,by rw [bx];exact v.pivot,?_⟩⟩
    intro j adj
    rw [ax]
    exact v.center j (Align.adj_of (p.static src).symm rfl adj)
  · intro n
    rw [bb]
    exact sameCalm p (orig.root ((S).root_no.mp n))
  intro n z i bump pos j adj
  obtain ⟨u,h,r⟩ := b.nextA L p e le adj
  rw [aa,bb,pp,r]
  exact orig.fan ((S).root_no.mp n) z i bump pos u h

theorem lowLeaf (e : In F c s) (le : s ≤ a) (h : (S).child c s t) : Leaf H (out k) N c t := by
  rcases le.eq_or_lt with rfl|lt
  · rcases (show Push.child F c s l c s t from h) with v|⟨_,_,rfl⟩
    · rw [v,show TreeBook.move F c s l c s = s.bump l from last_a p]
      exact b.secondLeaf L T p
    exact b.oldLeaf L T p e le_rfl
  have eq := le_antisymm ((S).bounds h).2 ((last_other p e lt.ne).le.trans ((S).later h))
  rw [eq,last_other p e lt.ne]
  exact b.oldLeaf L T p e lt.le

theorem edges (e : In F c s) (lo : M.A c s < k.P) (h : (S).child c s t) :
    Qedge (out k) ((N).prior H c t) ((N).A c t) ∧ Qedge (out k) ((N).A c t) ((N).B c t) := by
  have q := (b.lowLeaf L T p e (le_of_not_gt (fun u => lo.not_ge (b.high L p e u))) h).pair
  exact ⟨q.first,q.second⟩

#print axioms copyBefore
#print axioms calmKeep
#print axioms sameCalm
#print axioms prior_rows
#print axioms secondLeaf
#print axioms oldLeaf
#print axioms lowLeaf
#print axioms edges
end R5TriHoriz.Stage

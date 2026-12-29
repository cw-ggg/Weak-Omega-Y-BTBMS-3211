import R5TriHorizStage
import R5TriFrameVertical

namespace R5TriHoriz
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext R5TriFrame OmegaY YNext.TreeBook
variable {X : Diagram} {K c l d m y x n q p v cap : ℕ} {r : Line} {F : TreeBook.Frame} {M : Marks}
  {a t : Row} {w : ℕ → ℕ}

theorem fan_shorten (h : Fan X q p v d cap) (e : l < d) (b : cap ≤ n) :
    Fan X q p v (l+1) n := by
  have := h.space
  exact ⟨h.pts,h.period,by omega,fun i u z => h.siblings _ u (by omega)⟩

theorem star_bound (L : Layout K F X M) (T : Tails F X M (m+1) w) (hy : y < F.width) :
    M.starA y ≤ X.length := by
  rcases (show y ≤ F.width-1 by omega).eq_or_lt with rfl|lt
  · rw [←T.first,←T.last]; exact (T.along (by omega) le_rfl).le
  exact (L.star (show y+1 < F.width by omega)).first.bound

theorem source_data (L : Layout K F (X++[r]) M) (T : Tails F (X++[r]) M (m+1) w)
    (g : Push F K c a l) (e : l < d) (y : ℕ)
    (hy : y < F.width ∧ R5TriFrame.Site F y (a.bump d)) :
    0 < M.B y (a.bump d) ∧ M.B y (a.bump d) ≤ X.length ∧
      (Fan (X++[r]) (M.prior F y (a.bump d)) (M.A y (a.bump d)) (M.B y (a.bump d)) (l+1)
        (X++[r]).length ∨
      ∃ z, (z < F.width ∧ R5TriFrame.Site F z (a.bump d)) ∧ z < y ∧ M.B z (a.bump d) < M.B y 0 ∧
        Relay (line (X++[r]) (M.B y (a.bump d))) (M.B z 0) (M.prior F z (a.bump d))
          (M.A z (a.bump d)) (M.B z (a.bump d)) (M.prior F y (a.bump d)) (M.A y (a.bump d))) := by
  obtain ⟨b,h⟩ := hy
  refine ⟨Nat.zero_lt_of_lt (L.pair b h).second.lt,(L.reachB b h T).1,?_⟩
  rcases h with leaf|eq
  · have u := L.leaf b leaf
    rcases L.frame.toOrdered.parent_cases _ y with none|⟨z,incoming⟩
    · obtain ⟨i,_,adj⟩ := L.frame.follow b leaf
      exact .inl (fan_shorten (u.fan none a d rfl (by omega) i adj) e (L.pair b adj.next).first.bound)
    obtain ⟨lt,_,sz,_⟩ := L.frame.shape incoming.edge
    have j := (u.parent z incoming).2
    exact .inr ⟨z,⟨lt.trans b,.inl sz⟩,lt,
      (L.below (lt.trans b) (.inr sz)).1.trans (L.earlier lt b),
      j.large,j.head.ge,j.pivot,j.left _ sz le_rfl,j.last⟩
  rw [eq]
  rcases (L.boundary b).extra with f|⟨z,lt,u⟩
  · exact .inl (fan_shorten f g.height (star_bound L T b))
  exact .inr ⟨z,⟨lt.trans b,.inr rfl⟩,lt,L.earlier lt b,u⟩

theorem resolve_stage (L : Layout K F (X++[r]) M) (T : Tails F (X++[r]) M (m+1) w)
    (g : Push F K c a l) (adj : Adj F c a d) : ∃ k, Stage (X++[r]) M F c a l d k := by
  have e : l < d := adj.maximal g.room g.cap
  let t := a.bump d
  have cur := L.pair g.source adj.next
  have z := (L.reachB g.source adj.next T).2
  have seek := Seek.ancestor L.path z
  have ctrl : R5TriFrame.Control X (two (M.B c t) (X.length+1)) (M.B c 0) (M.prior F c t)
      (M.A c t) (M.B c t) (M.B c a) (M.A c t) := by
    refine ⟨rfl,((L.head g.source adj.next).trans cur.second.lt).le,?_,move_pair _ _ _ cur.second.lt⟩
    rw [move_pair _ _ _ (cur.first.lt.trans cur.second.lt),Marks.prior,prev_bump adj]
  obtain ⟨x,C,hx,s,p,f⟩ := R5TriFrame.resolve
    (S:=fun x => x < F.width ∧ R5TriFrame.Site F x t) (head:=fun x => M.B x 0)
    (q:=fun x => M.prior F x t) (p:=fun x => M.A x t) (v:=fun x => M.B x t)
    (cap:=fun _ => (X++[r]).length) (d:=l+1) L.path (source_data L T g e)
    ⟨g.source,adj.next⟩ seek ctrl
  have bound := f.space
  rw [List.length_append,List.length_singleton,Nat.add_sub_cancel] at bound
  exact stage L g.source adj s p.pivot p.left p.right
    (Nat.zero_lt_of_lt (L.pair hx.1 hx.2).second.lt) f (Nat.lt_succ_self _) (Nat.le_of_lt_succ bound)

theorem realize (L : Layout K F X M) (T : Tails F X M (m+1) w) (p : Push F K c a l) :
    ∃ d k, Stage X M F c a l d k := by
  obtain ⟨d,_,adj⟩ := p.base.follow p.source p.room.leaf
  obtain ⟨Y,r,rfl⟩ := split_last (Nat.zero_lt_of_lt T.terminal.1)
  exact ⟨d,resolve_stage L T p adj⟩

#print axioms fan_shorten
#print axioms star_bound
#print axioms source_data
#print axioms resolve_stage
#print axioms realize
end R5TriHoriz

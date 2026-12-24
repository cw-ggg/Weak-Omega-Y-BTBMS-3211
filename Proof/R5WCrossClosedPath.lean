import R5WCrossSizePath
import R5WCrossStepCheck
import R5WHistoryCursorStd

/-! 沿同一条步迹定位两端，避免把相同层字的不同副本混用。 -/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace R5WCrossClosed
open OneY.PairPTO.ACA R5WInternal R5WCode R5WPool R5WBranches R5WCrossStep
open R5WBlocks (Walk Link node Closed)
open R5WHistory (Context Route Line)
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank Encodable
open scoped R5WCode
noncomputable section
variable {E F : Forest} {π : Route} {p : Line} {u n i z w : Nat}

abbrev stepCol (u i : Nat) := StdM.left (StdM.right (node StdM u i))
abbrev stepHead (u i : Nat) := StdM.right (StdM.right (node StdM u i))

def AtLayer (E : Forest) (u i : Nat) (π : Route) (p : Line) (F : Forest) :=
  Context E π p F ∧ StdM.left (node StdM u i) = code F ∧ level StdM u i = p.length

theorem enter_std (v : Context E π p F) (j k : Nat)
    (r : j < len StdM (code F)) (s : k < len StdM (get StdM (code F) j)) :
    ∃ q G, Context E (π ++ [(j,k)]) q G ∧ StdM.right (get StdM (get StdM (code F) j) k) = code G ∧
      StdM.S (add StdM p.length j) = List.length q := by
  rw [length] at r
  rw [cellAt r,len_col] at s
  rw [cellAt r,R5WHistory.first_height _ _ s]
  have bound : k < F.cols[j].length := by rw [entries,List.length_map] at s;exact s
  refine ⟨_,_,v.child (List.getElem?_eq_getElem r) (List.getElem?_eq_getElem bound),?_,?_⟩
  · simp only [entries,List.getElem_map];rfl
  rw [add_std,List.length_append,List.length_take,columns,List.length_map,min_eq_left r,← Nat.add_assoc]
  rfl

theorem step (a : AtLayer E u i π p F)
    (h : Link StdM (node StdM u i) (node StdM u (i+1))) :
    ∃ q G, AtLayer E u (i+1) (π ++ [(stepCol u i,stepHead u i)]) q G := by
  obtain ⟨v,x,b⟩ := a
  obtain ⟨r,s,t⟩ := h
  rw [x] at r s t
  obtain ⟨q,G,c,y,f⟩ := enter_std v _ _ r s
  refine ⟨q,G,c,t.trans y,?_⟩
  change level StdM u (StdM.S i) = _
  rw [level_step,b];exact f

theorem continue_walk (h : Walk StdM (code E) u n) (l : i ≤ n) (a : AtLayer E u i π p F) :
    ∃ ρ q G, AtLayer E u n (π ++ ρ) q G := by
  induction n, l using Nat.le_induction with
  | base => exact ⟨[],p,F,by rw [List.append_nil];exact a⟩
  | succ n _ ih =>
    obtain ⟨ρ,q,G,d⟩ := ih ⟨h.1,fun j e => h.2 j (Nat.lt_succ_of_lt e)⟩
    obtain ⟨s,J,f⟩ := step d (h.2 n (Nat.lt_succ_self _))
    exact ⟨ρ ++ [(stepCol u n,stepHead u n)],s,J,by rw [← List.append_assoc];exact f⟩

theorem at_depth (h : Walk StdM (code E) u n) (l : i ≤ n) :
    ∃ π p F, AtLayer E u i π p F := by
  have start : AtLayer E u 0 [] [] E :=
    ⟨⟨rfl,rfl,fun j o e => (Nat.not_lt_zero j (ColAddr.resolve_lt e)).elim⟩,h.1,level_zero StdM _⟩
  obtain ⟨ρ,p,F,v⟩ := continue_walk (n := i) ⟨h.1,fun j e => h.2 j (e.trans_le l)⟩ (Nat.zero_le _) start
  exact ⟨_,p,F,v⟩

def Located (E : Forest) (z : Nat) (π : Route) (p : Line) (F : Forest) :=
  Context E π p F ∧ word StdM z = code F ∧ base StdM z = p.length

theorem Located.site_eq (a : Located E z π p F) :
    loc StdM z = site StdM (code F) p.length (R5WBranches.col StdM z) := by
  rw [← a.2.1,← a.2.2,site,R5WBranches.word,base,R5WBranches.col,layer,R5WPool.bottom,StdM.pair_unpair,StdM.pair_unpair]

theorem gate (src : InL E) (a : Located E z π p F) (h : Gate StdM z i) :
    R5WBranches.col StdM z ≤ i ∧ i < stop E ⟨π,R5WBranches.col StdM z⟩ := by
  obtain ⟨l,r,s⟩ := h
  rw [a.2.1,length] at r
  refine ⟨l,(window src a.1 (l.trans_lt r) r l).mp ?_⟩
  intro j t u
  apply (high_iff a.1 (show j < F.cols.length by omega)).mp
  have q := s j t u
  change StdM.zero < len StdM (get StdM (word StdM z) j) ∧
    add StdM (base StdM z) (R5WBranches.col StdM z) < StdM.left (get StdM (get StdM (word StdM z) j) StdM.zero) at q
  rw [a.2.1,a.2.2,add_std] at q;exact q

/-- 共同前缀给真实同源的首父祖先，含同层和任意深度。 -/
theorem below_std (src : InL E) (e : StdM.left z = code E) (b : Below StdM z w) :
    ∃ π p F ρ q G, Located E z π p F ∧ Located E w ρ q G ∧
      Under E ⟨π,R5WBranches.col StdM z⟩ ⟨ρ,R5WBranches.col StdM w⟩ ∧
      (⟨ρ,R5WBranches.col StdM w⟩ : ColAddr) ≠ ⟨π,R5WBranches.col StdM z⟩ := by
  obtain ⟨v,h,pre,eq,lev⟩ := R5WCrossStep.Valid.walk StdM b.2.1
  rw [← b.2.2.1,e] at h
  rcases b.2.2.2 with ⟨f,t,s⟩|d
  · obtain ⟨π,p,F,a⟩ := at_depth h le_rfl
    have y : Located E w π p F := ⟨a.1,eq.trans a.2.1,lev.trans a.2.2⟩
    have x : Located E z π p F := ⟨a.1,f.2.2.1.trans y.2.1,f.2.2.2.trans y.2.2⟩
    have g := gate src x (i := R5WBranches.col StdM w) ⟨t.le,by rw [f.2.2.1];exact b.2.1.2.1,s⟩
    refine ⟨π,p,F,π,p,F,x,y,?_,fun r => t.ne' (congrArg ColAddr.col r)⟩
    exact (block_mem.mp ((row_iff src).mpr g)).2
  obtain ⟨u,g,old,line,level'⟩ := R5WCrossStep.Valid.walk StdM b.1
  rw [e] at g
  have same (j) (l : j < depth StdM z) : node StdM u j = node StdM v j :=
    (old _ l).symm.trans ((d.2.1 _ l).trans (pre _ (l.trans d.1)))
  obtain ⟨π,p,F,a⟩ := at_depth h d.1.le
  have x : Located E z π p F := ⟨a.1,line.trans ((R5WCrossSize.common StdM g h d.1 same).trans a.2.1),
    level'.trans ((level_eq StdM same).trans a.2.2)⟩
  have s := d.2.2.1
  rw [pre _ d.1] at s
  have inGate := gate src x s
  obtain ⟨p',F',a'⟩ := step a (h.2 _ d.1)
  obtain ⟨ρ,q,G,c⟩ := continue_walk h d.1 a'
  rw [List.append_assoc,List.singleton_append] at c
  have r := b.2.1.2.1
  rw [eq,c.2.1,length] at r
  refine ⟨_,p,F,_,q,G,x,⟨c.1,eq.trans c.2.1,lev.trans c.2.2⟩,?_,?_⟩
  · exact (block_mem.mp ((R5KRank.inner_iff (xs := ρ) src rfl (mem c.1 r)).mpr inGate)).2
  intro bad
  have k := congrArg (fun t => t.path.length) bad
  simp at k
end
end R5WCrossClosed

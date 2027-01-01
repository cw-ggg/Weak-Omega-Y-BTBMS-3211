import R5ZFanBase
import R5ZCheckOuter

/-! 按空外列切分，逐块从零编号。首项和余表都属于原生严格初段。 -/
set_option maxHeartbeats 1200000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global R5Global.Layers R5Series
open R5Series.Figure.Gate.Anchor (eq_rank)
open R5ZCheck.Outer
open BTBMS (Forest Tree)
open Ordinal
open scoped Ordinal
variable {x y a v : Cut}

def combine (xs : List Forest) := xs.foldr plus .empty

theorem zero_exists : ∃ x : Cut, x.val.val = .empty := by
  obtain ⟨_,_,_,e,_⟩ := R5Global.empty
  exact ⟨_,e⟩

theorem start (h : 0 < R x) : ∃ cs, x.val.val.cols = [] :: cs := by
  obtain ⟨cs,e⟩ := Ordinary.front h
  rw [R5PointAnchor.code,R4Validity.columns] at e
  cases t : x.val.val.cols with
  | nil => rw [t] at e;contradiction
  | cons c ds =>
    rw [t,List.map_cons] at e
    rw [(R4Validity.col_nil _).mp (List.cons.inj e).1]
    exact ⟨_,rfl⟩

theorem clean_cols (h : Ordinary.Clean a) : ∃ cs, a.val.val.cols = [] :: cs ∧ [] ∉ cs := by
  obtain ⟨cs,e⟩ := start (Ordinary.positive h)
  have s := h.2
  rw [R5PointAnchor.code,R4Validity.columns,e,List.map_cons,List.tail_cons] at s
  exact ⟨cs,e,fun m => s (List.mem_map.mpr ⟨[],m,rfl⟩)⟩

theorem components_plus (h : Ordinary.Clean a) (v : Cut) :
    components (plus a.val.val v.val.val) = a.val.val :: components v.val.val := by
  obtain ⟨cs,e,u⟩ := clean_cols h
  have b : moved a.val.val.cols.length v.val.val.cols = [] ∨
      ∃ zs, moved a.val.val.cols.length v.val.val.cols = [] :: zs := by
    rcases (zero_le : 0 ≤ R v).eq_or_lt with t|t
    · rw [empty.mpr t.symm];exact .inl rfl
    obtain ⟨_,k⟩ := start t
    rw [k];exact .inr ⟨_,rfl⟩
  have g : Tree.node a.val.val.cols = a.val.val := by cases a.val.val;rfl
  have r := divided _ u b
  rw [← e] at r
  rw [components,plus,Tree.cols,R5ZCheck.Outer.shifted,r,reset_cons,g,moved_chunks,reset_shift];rfl

theorem plus_empty (f : Forest) : plus f .empty = f := by
  cases f;rw [plus,Tree.cols,R5ZCheck.Outer.shifted];simp [R5ZCheck.Outer.moved,BTBMS.Tree.empty,BTBMS.Tree.cols]

theorem singleton (h : Ordinary.Clean a) : components a.val.val = [a.val.val] := by
  obtain ⟨v,e⟩ := zero_exists
  have t := components_plus h v
  rw [e,plus_empty] at t;exact t

theorem add (h : Ordinary.Clean a) (l : R v < R a * ω) :
    ∃ x : Cut, x.val.val = plus a.val.val v.val.val ∧ R x = R a + R v := by
  obtain ⟨z,k⟩ := Ordinary.clean_room h
  exact k.add (l.trans_eq k.rank.symm)

structure First (a v x : Cut) : Prop where
  clean : Ordinary.Clean a
  raw : x.val.val = plus a.val.val v.val.val
  rank : R x = R a + R v
  small : R v < R x
  top : R x < R a * ω

theorem first (h : 0 < R x) : ∃ a v, First a v x := by
  by_cases p : IsPrincipal (· + ·) (R x)
  · obtain ⟨v,k⟩ := zero_exists
    have t := empty.mp k
    refine ⟨x,v,(Ordinary.clean_iff x).mpr ⟨h,p⟩,by rw [k,plus_empty],by rw [t,add_zero],
      t.trans_lt h,?_⟩
    exact (mul_one (R x)).symm.trans_lt ((isNormal_mul_right h).strictMono one_lt_omega0)
  obtain ⟨u,w,d,q,l,s,m,e⟩ := Powers.split h p
  obtain ⟨a,rfl⟩ := lowerAt l
  obtain ⟨v,rfl⟩ := lowerAt s
  have c := (Ordinary.clean_iff a).mpr ⟨d,q⟩
  obtain ⟨b,f,t⟩ := add c m
  obtain rfl := eq_rank (t.trans e)
  have y := cap_principal _ d
  have i := (mul_one (R a)).symm.trans_lt ((isNormal_mul_right d).strictMono one_lt_omega0)
  exact ⟨_,_,c,f,t,s,e.symm.trans_lt (y i m)⟩

theorem First.head (f : First a v x) : components x.val.val = a.val.val :: components v.val.val := by
  rw [f.raw,components_plus f.clean]

theorem First.left (f : First a v x) : R a ≤ R x := by rw [f.rank];exact self_le_add_right _ _

theorem combine_components (x : Cut) : combine (components x.val.val) = x.val.val := by
  induction x using R5WEqualityWindow.orderF.wf.induction with
  | h x ih =>
    rcases (zero_le : 0 ≤ R x).eq_or_lt with e|h
    · rw [empty.mpr e.symm];rfl
    obtain ⟨a,v,f⟩ := first h
    rw [f.head,combine,List.foldr_cons,← combine,ih _ ((R5TriProbe.compare _ _).mp f.small),← f.raw]

theorem components_valid (x : Cut) : ∀ f ∈ components x.val.val,
    ∃ a : Cut, a.val.val = f ∧ Ordinary.Clean a ∧ R a ≤ R x := by
  induction x using R5WEqualityWindow.orderF.wf.induction with
  | h x ih =>
    rcases (zero_le : 0 ≤ R x).eq_or_lt with e|h
    · rw [empty.mpr e.symm];exact fun _ m => nomatch m
    obtain ⟨a,v,f⟩ := first h
    rw [f.head]
    intro b m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,rfl,f.clean,f.left⟩
    obtain ⟨z,k,c,l⟩ := ih _ ((R5TriProbe.compare _ _).mp f.small) _ m
    exact ⟨_,k,c,l.trans f.small.le⟩
end R5ZFan

import R5ZThinLocal

/-! 根 1 向下一块首的真实预报。b=1 时源词须为单块。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
variable {s t u v : Expr} {e b : ℕ} {A B : Table}

theorem make_join (x : Letter.Thin s) (z : Shape u) (b : ℕ) : ∃ t : Expr, t.val = join s u b := by
  obtain ⟨w,a⟩ := x.start
  have h : OmegaY.Canonical.Legal (join s u b) := by
    unfold join;rw [a,List.cons_append]
    refine .inr ⟨_,rfl,?_⟩
    intro i k
    rcases List.mem_append.mp k with h|h
    · obtain ⟨r,m,p⟩ := s.property.resolve_left (by rw [a];simp)
      rw [(List.cons.inj (a.symm.trans m)).2] at h;exact p i h
    obtain ⟨j,y,rfl⟩ := List.mem_map.mp h;have := z.min y;omega
  exact ⟨⟨_,h⟩,rfl⟩

theorem join_pre (w : t.val = join s u b) : Same (code t) (code s) (len s) := by
  have m := (take_same (code t) (len s)).symm
  rw [join_take w] at m;exact m

theorem root_agree (x : Letter.Thin s) (y : Letter.Thin t) (l : 1 ≤ e) (k : e < (code t).n) :
    Agree (col (code s) 1) (col (code t) e) 1 := by
  intro g i z
  exact (x.attached (Nat.zero_le _) z le_rfl (by rw [code_n];exact thin_length x)).trans
    (y.attached (Nat.zero_le _) z l k).symm

theorem root_slide (p : Slice A B e b) (o : Ordered B) (m : Same A B 2)
    (v : 1 < A.n) (y : b = 0 ∨ b = 1 ∧ Linked A 1 A.n) : Slide A B 1 (e-1) A.n := by
  have k := p.length
  have z := p.pos
  have a : Anchor A B 1 (e-1) := by
    apply Anchor.basic o m
    rw [Nat.add_sub_of_le z]
    intro g i r
    rw [col,col,p.low (Nat.zero_le _) r le_rfl v,p.fill (by omega) le_rfl (by omega)]
    simp [show i=0 by omega]
  apply slide_of_parent a
  · intro h i j w f
    rcases lt_or_ge i 1 with l|l
    · have u := lt f
      obtain ⟨rfl,rfl⟩ := (p.low (Nat.zero_le _) l (by omega) w).mp f
      rw [push_left Nat.one_pos,push_right u]
      exact (p.fill (by omega) (by omega) (by omega)).mpr ⟨rfl,Nat.zero_le _⟩
    rw [← mv_slide p.cross f l z,← mv_shift z l,← mv_shift z (l.trans (lt f).le)]
    exact p.fwd l w f
  intro h i j l w f
  rw [← mv_shift z l.le] at f
  rcases lt_or_ge i e with c|c
  · obtain ⟨rfl,d⟩ := (p.fill c (mv_ge l.le) (bound f)).mp f
    rcases Nat.eq_zero_or_pos i with rfl|r
    · exact ⟨0,Nat.zero_le _,G,(p.low le_rfl Nat.one_pos l.le w).mpr ⟨rfl,rfl⟩,le_rfl⟩
    rcases y with rfl|⟨rfl,t⟩
    · omega
    exact ⟨1,by rw [push_at];omega,G,t l w,le_rfl⟩
  have u := p.rev c (bound f) f
  rw [mv_cancel l.le] at u
  exact ⟨mv e 1 i,(mv_unshift z c).ge,_,u,(mv_slide_rev p.toFooting.cross f c z).ge⟩

theorem common (w : t.val = join s u b) (w' : v.val = join s t b) (x : Letter.Thin t)
    (z : Letter.Thin u) : Same (code v) (code t) (len s+1) := by
  obtain ⟨p,f⟩ := x.start
  obtain ⟨q,g⟩ := z.start
  have r : v.val = (s.val ++ [2+b]) ++ p.map (· + b) := by rw [w',join,f,List.append_assoc];rfl
  have a : t.val = (s.val ++ [2+b]) ++ q.map (· + b) := by rw [w,join,g,List.append_assoc];rfl
  simpa only [List.length_append,List.length_singleton,len] using code_front r a

theorem root_fails (v : Block s) (z : Letter.Thin u) (w : t.val = join s u b) (h : b ≤ 1) :
    (∃ j, (code t).Over 1 (len s-1) j) ↔ t.val < u.val := by
  have k := thin_length v.toThin
  have y : b = 0 ∨ b = 1 ∧ Block s := by rcases h.eq_or_lt with rfl|l;exact .inr ⟨rfl,v⟩;exact .inl (by omega)
  have x := join_start v.toThin (.inr z) w
  obtain ⟨r,g⟩ := make_join v.toThin (.inr x) b
  have f := join_slice v.toThin (.inr x) g y
  have n := thin_length x
  have m := thin_length z
  have l := join_width (.inr z) w
  have r' := common w g x z
  have e : Prediction (code t) (code r) 1 (len s-1) := by
    refine ⟨by omega,by rw [code_n];omega,by have := f.length;omega,
      by rw [Nat.add_sub_of_le k.le];exact r',?_⟩
    apply root_slide f (code_order _) (r'.symm.restrict (by omega)) (by rw [code_n];omega)
    rcases y with h|⟨rfl,_⟩
    · exact .inl h
    exact .inr ⟨rfl,(join_block v (.inr z) w).link⟩
  rw [e.fails,g,join]
  conv => lhs;rhs;rw [w,join]
  rw [lex_left,lex_shift]
  obtain ⟨_,a⟩ := z.start
  obtain ⟨_,d⟩ := x.start
  rw [a,d];simp

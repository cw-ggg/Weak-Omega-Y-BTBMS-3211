import R5SeriesFigureAnyBare

/-! 任意公开单头位置的同下标展开。结果全部回到双头形状。 -/
set_option autoImplicit false
set_option maxHeartbeats 960000
namespace R5Series.Figure.All
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open Grid (Stamp dbl)
open R5WReselectReview (Cut)
open R5PointAnchor (child)
open R5TriProbe (R)
open Affine (num)
variable {K j i n r m d : ℕ} {p q : Data} {A : Table} {y : GeneratedExpr} {x : Cut}
  {cs : List TBMS.Native.Column}

theorem Stem.earlier (s : Stem K r A cs) : r < cs.length := by
  have := s.peak.left;omega

theorem Stem.step (s : Stem K r A cs) (e : (R5PointAnchor.code x).columns = cs ++ [R5PointAnchor.bare (r+1)])
    (n : ℕ) : Shape K (term s.peak n) (R5PointAnchor.code (child x n)).columns := by
  have l := s.live
  have u := s.earlier
  obtain ⟨a,m,t,p,v,f⟩ := s.shape.atCol l u
  have w' := lt t.high
  have k := lt t.low
  have h := Grid.bare_repetition e f (by omega) (by omega)
  have a0 := Stamp.pop s.peak (t.same (take_same _ _ (by omega : r+2 < cs.length+2)))
  have r0 : 2 < r+2 := by omega
  induction n with
  | zero => rw [h.1,term_zero];exact s.shape
  | succ n ih =>
    have c := s.cross.next s.peak r0.le (n+1)
    have y := s.attached.next s.peak r0.le (n+1)
    have b0 := Grid.roll s.peak r0 n
    rw [show cs.length+2-(r+2)=cs.length-r by omega] at b0
    rw [h.2]
    apply ih.splice _ l _ _ b0 c y
    · rw [List.length_append,List.length_singleton]
      have uw : cs.length+2 < border (cs.length+2) (r+2) (n+1) := by
        rw [border,Nat.succ_mul];omega
      refine Shape.append ?_ (by rw [take_n,term_n];omega) (c.take _) (y.take _) ?_ p v
      · rw [take_take _ (by omega),term_cut _ _ le_rfl];exact s.shape
      exact a0.same (fun {_ _} => (((tiles s.peak _).start (Nat.lt_succ_self _)).symm.trans
        ((take_same _ _).symm uw)).trans ((take_same _ _).symm (Nat.lt_succ_self _)))
    · have b := ih.len;rw [term_n,border] at b;omega
    rw [List.length_append,List.length_singleton];omega

theorem Stem.after (s : Stem K r A cs) : Layer.After A (cs.length+2) (r+2) := by
  have w := s.size
  have u := s.live
  refine ⟨by omega,s.peak.left,fun {j} l h => ?_,?_⟩
  · obtain rfl : cs.length+2 = j := by omega
    exact s.peak.bit
  intro g i j _ l b
  have := bound b
  obtain rfl : cs.length+2 = j := by omega
  have eq := ((s.peak.high b).1).antisymm (minG b)
  exact ⟨eq,(s.peak.high b).2 eq⟩

theorem Stem.level (s : Stem K r A cs)
    (e : (R5PointAnchor.code x).columns = cs ++ [R5PointAnchor.bare (r+1)]) : Nest.Level K A x := by
  obtain ⟨P,t,f⟩ := s.shape.trace
  obtain ⟨z,a,u,_⟩ := Nest.Floor.one_exists K
  have v := s.size
  have m := s.shape.wide
  have w : wt (cs.length+2) A = R z := by
    rw [wt_blank v (by omega : cs.length+2 ≤ cs.length+2) (fun h b => h.not_gt (lt b)),
      wt_empty (by rw [take_n];omega),Order.succ_eq_add_one,zero_add,u]
  have z0 := Grid.Trace.part (A:=A) (by omega : cs.length+2 ≤ A.n) t s.after (f (.inr s.live) s.earlier) w
  have c : (R5PointAnchor.code x).columns = Socket.run cs r (R5PointAnchor.code z) := by
    rw [e,a,Socket.run,TBMS.Native.one,TBMS.Native.Expr.columns,TBMS.Native.Expr.columns,List.nil_append,List.map_cons,
      List.map_nil,Socket.port_nil]
  exact ⟨by rw [← take_take _ (by omega : 5 ≤ cs.length+2),s.shape.beginY],z0.chain,s.attached,Grid.solve _ z0 c⟩

theorem Bare.matched (a : Bare K j r p) : Nest.Matched K p := by
  obtain ⟨y,x,cs,h,_,t,e⟩ := a
  exact ⟨y,x,h,t.level e⟩

theorem Bare.child (a : Bare K j r p) (n : ℕ) : Good K (next p n) ∧ width (next p n) = j+n*(j-r) := by
  obtain ⟨y,x,cs,rfl,rfl,s,e⟩ := a
  have u := s.step e n
  rw [raw_next]
  refine ⟨⟨_,_,rfl,by rw [native _ s.size s.peak];exact u⟩,?_⟩
  change (R5PointAnchor.code (R5PointAnchor.child x n)).columns.length = _
  have a := u.len
  rw [term_n,border,show cs.length+2-(r+2)=cs.length-r by omega] at a;omega

theorem Bare.width (a : Bare K j r p) : Figure.width p = j+1 := by
  obtain ⟨y,x,cs,rfl,rfl,_,e⟩ := a
  change (R5PointAnchor.code x).columns.length = _
  rw [e,List.length_append];rfl

theorem Bare.pos (a : Bare K j r p) : 2 ≤ r ∧ r < j := by
  obtain ⟨_,_,_,_,rfl,b,_⟩ := a;exact ⟨b.live,b.earlier⟩

theorem Bare.size (a : Bare K j r p) : p.1.length = j+2+1 := by
  obtain ⟨y,_,_,rfl,rfl,b,_⟩ := a;exact (code_n y.val).symm.trans b.size

theorem Bare.col (a : Bare K j r p) : (cols p)[j]? = some (R5PointAnchor.bare (r+1)) := by
  obtain ⟨y,x,cs,rfl,rfl,_,e⟩ := a
  change (R5PointAnchor.code x).columns[cs.length]? = _
  rw [e,List.getElem?_append_right le_rfl,Nat.sub_self];rfl

end R5Series.Figure.All

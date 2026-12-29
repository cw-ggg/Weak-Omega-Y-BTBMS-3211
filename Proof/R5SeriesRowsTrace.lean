import R5SeriesHats

/-! 可跨越私有前缀的有限行单向比较。true 表示弱侧为源，false 表示普通侧为源。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Rows
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (Ready code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Layer (Points only more After)
noncomputable section

inductive Trace (δ : Bool) : Table → List TBMS.Native.Column → Points → Prop
  | base {A : Table} {x : Cut} (w : 2 < A.n) (c : Cross A 2 1) (g : Linked A 2 A.n)
      (r : Ready (code x).columns) (h : Rel δ (wt 2 A) (R x)) : Trace δ A (code x).columns only
  | mark {A : Table} {cs : List TBMS.Native.Column} {P : Points} {e n m : ℕ} {f : ℕ → ℕ} {u : Family}
      (w : A.n = e+1) (c : Cross A 2 1) (t : Trace δ (A.take e) cs P)
      (q : Mark δ A e n f m u) (s : PointsTo P m u) :
      Trace δ A (cs ++ [heads m u]) (more P e cs.length)
  | part {A : Table} {cs : List TBMS.Native.Column} {P : Points} {e r v : ℕ} {z : Cut}
      (w : e ≤ A.n) (t : Trace δ (A.take e) cs P) (s : After A e r)
      (site : P r v) (eq : Rel δ (wt e A) (R z)) : Trace δ A (Socket.run cs v (code z)) P

variable {A B : Table} {e r x n a i j k d v : ℕ} {P Q : Points} {cs b : List TBMS.Native.Column} {δ : Bool}

namespace Trace

theorem info (t : Trace δ A cs P) (l : P i j) :
    i < A.n ∧ j < cs.length ∧ (i = 2 ∧ j = 0 ∨ 2 < i ∧ 0 < j ∧
      ∃ n f m u, Mark δ A i n f m u ∧ PointsTo P m u ∧ cs[j]? = some (heads m u) ∧
        ∀ k, k < m → (u k).2 < j) := by
  induction t generalizing i j with
  | @base A x w c g r h =>
    obtain ⟨rfl,rfl⟩ := l
    exact ⟨w,Nat.zero_lt_one.trans r.1,.inl ⟨rfl,rfl⟩⟩
  | @mark A cs P e n m f u w c t p site ih =>
    rcases l with l|⟨rfl,rfl⟩
    · obtain ⟨b,y,z⟩ := ih l
      rw [take_n] at b
      refine ⟨by omega,by rw [List.length_append];omega,?_⟩
      rw [List.getElem?_append_left y]
      rcases z with z|⟨x,y,n,f,m,u,g,d,q⟩
      · exact .inl z
      exact .inr ⟨x,y,n,f,m,u,g.same (take_same _ _ (by omega)),fun {_} h => .inl (d h),q⟩
    have h := p.double
    have a := (ih (site (show 0 < m by omega))).2.1
    refine ⟨bound p.lines.start.1,by simp,.inr ⟨lt p.lines.start.2,by omega,n,f,m,u,p,
      fun {_} h => .inl (site h),?_,fun k b => (ih (site b)).2.1⟩⟩
    rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  | @part A cs P e r v z w t s site eq ih =>
    obtain ⟨f,u,a⟩ := ih l
    rw [take_n] at f
    refine ⟨by omega,by rw [Socket.run,List.length_append];omega,?_⟩
    rw [Socket.run,List.getElem?_append_left u]
    rcases a with z|⟨x,y,n,f',m,u,g,d,b⟩
    · exact .inl z
    exact .inr ⟨x,y,n,f',m,u,g.same (take_same _ _ (by omega)),d,b⟩
theorem cross (t : Trace δ A cs P) : Cross A 2 1 := by
  induction t with
  | base _ c => exact c
  | mark _ c => exact c
  | @part A cs P e r v z w t s site eq ih =>
    intro h i j y l b
    rcases lt_or_ge j e with k|k
    · exact ih y l (take_bit.mpr ⟨k,b⟩)
    exact ⟨(s.limit (y.trans (s.root.trans s.early)) k b).1,Nat.one_pos⟩

theorem chain (t : Trace δ A cs P) : Linked A 2 A.n := by
  induction t with
  | base _ _ g => exact g
  | @mark A cs P e n m f u w c t s site ih =>
    intro j y l
    rcases lt_or_ge j e with k|k
    · exact (take_bit.mp (ih y (lt_min k l))).2
    obtain rfl : j=e := by omega
    have o := s.lines.start
    exact Table.lower o.2 (Loc.of_bit ((branch o.2 (by decide : 0 < 2) Grid.GH.le).mp o.1)) Grid.GH.le
  | @part A cs P e r v z w t s site eq ih =>
    intro j y l
    rcases lt_or_ge j e with k|k
    · exact (take_bit.mp (ih y (lt_min k l))).2
    exact Table.trans (take_bit.mp (ih s.root (lt_min s.early (s.early.trans_le w)))).2 (s.site k l)

theorem safe (t : Trace δ A cs P) : 1 < cs.length ∧ ∃ u, cs = .nil :: u ∧ ∀ c ∈ u, c ≠ .nil := by
  induction t with
  | base _ _ _ h _ =>
    obtain ⟨l,cs,r,f⟩ := h
    refine ⟨l,cs,r,?_⟩
    intro c m e;subst c;have u := f _ m 0 2 (by decide);contradiction
  | mark _ _ _ mk _ ih =>
    obtain ⟨l,u,rfl,q⟩ := ih
    refine ⟨by simp only [List.length_append];omega,_ ++ [_],rfl,?_⟩
    intro c m;rcases List.mem_append.mp m with a|a
    · exact q _ a
    rw [List.mem_singleton.mp a];exact ne (Nat.zero_lt_two.trans_le mk.double)
  | @part A cs P e r v z w t s site eq ih =>
    obtain ⟨l,u,r',q⟩ := ih
    rw [Socket.run,r']
    refine ⟨by rw [r'] at l;rw [List.length_append];omega,_ ++ _,rfl,?_⟩
    intro c m;rcases List.mem_append.mp m with a|a
    · exact q _ a
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a;exact Socket.nonempty _ _ _

theorem ready {y : Cut} (t : Trace δ A (code y).columns P) : Ready (code y).columns := by
  obtain ⟨l,u,r,q⟩ := t.safe
  exact ⟨l,u,r,fun c m => Outlet.clear (y:=y) (by rw [r];simp [m]) (q _ m)⟩

end Trace
end
end R5Series.Rows

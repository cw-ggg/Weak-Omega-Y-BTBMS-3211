import R5SeriesInsert
import R5SeriesPort

/-! 两行公开图。`P` 中的每一对都是实际可用的共同父列，列号从 0 起。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Series.Layer
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (Ready code)
open R5WReselectReview (Cut)
open R5TriProbe (R)
noncomputable section
abbrev Points := ℕ → ℕ → Prop

def only (i j : ℕ) := i = 2 ∧ j = 0

def more (P : Points) (e v i j : ℕ) := P i j ∨ (i = e ∧ j = v)

def paircol (u : ℕ) := (R5PointAnchor.bare (u+1)).snoc 1 .nil

inductive Trace : Table → List TBMS.Native.Column → Points → Prop
  | base {A : Table} {x : Cut} (w : 2 < A.n) (c : Cross A 2 1) (g : Linked A 2 A.n)
      (h : EqualFixed A x) : Trace A (code x).columns only
  | mark {A : Table} {cs : List TBMS.Native.Column} {P : Points} {e r v : ℕ}
      (w : A.n = e+1) (c : Cross A 2 1) (t : Trace (A.take e) cs P)
      (m : EndPoint A e r) (site : P r v) :
      Trace A (cs ++ [paircol v]) (more P e cs.length)
  | part {A : Table} {cs : List TBMS.Native.Column} {P : Points} {e r v : ℕ} {z : Cut}
      (w : e ≤ A.n) (t : Trace (A.take e) cs P) (s : After A e r)
      (site : P r v) (eq : wt e A = R z) : Trace A (Socket.run cs v (code z)) P

variable {A B : Table} {e r x n a i j k d v u : ℕ} {P Q : Points} {cs b : List TBMS.Native.Column}

namespace Trace

theorem info (t : Trace A cs P) (l : P i j) :
    i < A.n ∧ j < cs.length ∧ (i = 2 ∧ j = 0 ∨ 2 < i ∧ 0 < j ∧ ∃ u, cs[j]? = some (paircol u) ∧ u < j) := by
  induction t generalizing i j with
  | @base A x w c g h =>
    obtain ⟨rfl,rfl⟩ := l
    exact ⟨w,Nat.zero_lt_one.trans h.ready.1,.inl ⟨rfl,rfl⟩⟩
  | @mark A cs P e r v w c t p site ih =>
    rcases l with l|⟨rfl,rfl⟩
    · obtain ⟨f,u,z⟩ := ih l
      rw [take_n] at f
      refine ⟨by omega,by rw [List.length_append];omega,?_⟩
      rw [List.getElem?_append_left u];exact z
    obtain ⟨_,v',_⟩ := ih site
    refine ⟨p.mark.bound,by simp,.inr ⟨p.mark.left,by omega,v,?_,v'⟩⟩
    rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  | @part A cs P e r v z w t s site eq ih =>
    obtain ⟨f,u,a⟩ := ih l
    rw [take_n] at f
    refine ⟨by omega,by rw [Socket.run,List.length_append];omega,?_⟩
    rw [Socket.run,List.getElem?_append_left u];exact a

theorem cross (t : Trace A cs P) : Cross A 2 1 := by
  induction t with
  | base _ c => exact c
  | mark _ c => exact c
  | @part A cs P e r v z w t s site eq ih =>
    intro h i j y l b
    rcases lt_or_ge j e with k|k
    · exact ih y l (take_bit.mpr ⟨k,b⟩)
    exact ⟨(s.limit (y.trans (s.root.trans s.early)) k b).1,Nat.one_pos⟩

theorem chain (t : Trace A cs P) : Linked A 2 A.n := by
  induction t with
  | base _ _ g => exact g
  | @mark A cs P e r v w c t m site ih =>
    intro j y l
    rcases lt_or_ge j e with k|k
    · exact (take_bit.mp (ih y (lt_min k l))).2
    obtain rfl : j=e := by omega
    obtain ⟨p,_,_⟩ := t.info site
    have f := ((m.mark.right_iff m.lower).mp m.site).1
    rcases m.lower.eq_or_lt with rfl|q
    · exact f
    exact Table.trans (take_bit.mp (ih q p)).2 f
  | @part A cs P e r v z w t s site eq ih =>
    intro j y l
    rcases lt_or_ge j e with k|k
    · exact (take_bit.mp (ih y (lt_min k l))).2
    exact Table.trans (take_bit.mp (ih s.root (lt_min s.early (s.early.trans_le w)))).2 (s.site k l)

theorem safe (t : Trace A cs P) : 1 < cs.length ∧ ∃ u, cs = .nil :: u ∧ ∀ c ∈ u, c ≠ .nil := by
  induction t with
  | base _ _ _ h =>
    obtain ⟨l,cs,r,f⟩ := h.ready
    refine ⟨l,cs,r,?_⟩
    intro c m e;subst c;have u := f _ m 0 2 (by decide);contradiction
  | mark _ _ _ _ _ ih =>
    obtain ⟨l,u,rfl,q⟩ := ih
    refine ⟨by simp only [List.length_append];omega,_ ++ [_],rfl,?_⟩
    intro c m;rcases List.mem_append.mp m with a|a
    · exact q _ a
    rw [List.mem_singleton.mp a];simp [paircol]
  | @part A cs P e r v z w t s site eq ih =>
    obtain ⟨l,u,r',q⟩ := ih
    rw [Socket.run,r']
    refine ⟨by rw [r'] at l;rw [List.length_append];omega,_ ++ _,rfl,?_⟩
    intro c m;rcases List.mem_append.mp m with a|a
    · exact q _ a
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a;exact Socket.nonempty _ _ _

theorem ready {y : Cut} (t : Trace A (code y).columns P) : Ready (code y).columns := by
  obtain ⟨l,u,r,q⟩ := t.safe
  exact ⟨l,u,r,fun c m => Outlet.clear (y:=y) (by rw [r];simp [m]) (q _ m)⟩

end Trace
end
end R5Series.Layer

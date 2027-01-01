import R5ZChainArmsOrigin

/-! 所有实际需计价的直接父只有三种来源。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OneY.Normalization (push)
variable {T U : Table} {h g u : Addr} {a x n i j t d k r : ℕ}

inductive Origin (q : T.Peak x h a) (n : ℕ) : Addr → ℕ → ℕ → Prop where
  | old {k i j : ℕ} {u : Addr} (l : k ≤ n) (v : j < x) (b : RecordEdge T u i j) :
      Origin q n (u.map (mv x a k)) (mv x a k i) (mv x a k j)
  | lower {k i : ℕ} {u : Addr} (l : k < n) (z : a < i) (b : RecordEdge T u i x) (f : u < h) :
      Origin q n (u.map (mv x a k)) (mv x a k i) (mv x a k x)
  | root {k : ℕ} {u : Addr} (l : k < n) (b : RecordEdge q.down u a x) (f : u < h) :
      Origin q n (u.map (mv x a k)) (mv x a k a) (mv x a k x)

theorem seam_origin (q : T.Peak x h a) (k' : k < n)
    (b : RecordEdge (term q n) g t (mv x a k x)) : Origin q n g t (mv x a k x) := by
  obtain ⟨i,u,rfl,m,rfl⟩ := RecordEdge.body q k'.le q.left le_rfl b
  rcases lt_trichotomy i a with l|rfl|l
  · have v := donor q m l
    have e := Origin.old (n:=n) (q:=q) k' q.left v
    have o := (loc v.bit).size.trans l
    rw [new_root q.left,prefix_move _ _ _ _ (valid v.bit) o,show mv x a (k+1) i = i from push_left l] at e
    rw [prefix_move _ _ _ _ (valid v.bit) o,show mv x a k i = i from push_left l];exact e
  · exact .root k' m (down_right q m.toDirect le_rfl).2
  obtain ⟨p,t⟩ := late q m l
  exact .lower k' l p t

theorem origins (q : T.Peak x h a) (b : RecordEdge (term q n) g i j) : Origin q n g i j := by
  rcases lt_or_ge j x with u|u
  · have o := Origin.old (q:=q) (Nat.zero_le n) u (b.same (term_pre q n).symm u)
    rw [push0,Addr.map_id] at o;exact o
  have e := (Table.bound b.bit).trans_eq (term_n q n)
  obtain ⟨k,l,f|⟨r,y,v,f⟩⟩ := R4Splice.position q.left u e
  · have p : j = mv x a k x := f.trans (push_right q.left.le).symm
    rw [p] at b ⊢;exact seam_origin q l b
  have p : j = mv x a (k+1) r := f
  rw [p] at b ⊢
  obtain ⟨t,w,rfl,c,rfl⟩ := RecordEdge.body q l y v.le b
  exact .old l v (c.same q.down_same.symm v)
end R5ZChainArms

import R5ZLetterOnto
import ScaleDivision

/-! 原生末数先减一，插入新锚，搬移整列，再将新末数加一。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open R5Z.Failure (Local)
variable {A B C : Table} {a x i j : ℕ} {J h g : Addr}

/-- 所有条件只涉及两张有序表的列。无需先检验输出返回或比较秩。 -/
structure Split (A B : Table) (a : ℕ) (J : Addr) (x : ℕ) : Prop where
  cut : a < x
  left : A.n = x+1
  width : B.n = x+1+1
  ordered : B.Ordered
  same : B.Same A (a+1)
  link : B J a (a+1)
  cap : ∀ {k}, B k a (a+1) → k ≤ J
  early : ∀ {k i}, i < a → (B k i (a+1) ↔ B k i a)
  lower : ∃ h i g j, ∃ p : A.Peak x h i, ∃ q : B.Peak (x+1) g j, p.down.Slide q.down a 1 (x+1)

theorem Split.start (u : Split A B a J x) (v : Split A C a J x) : B.Same C (a+1+1) := by
  have b := u.same.trans v.same.symm
  apply b.column
  intro k i l
  rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|t
  · refine ⟨fun z => Table.lower v.link ?_ (u.cap z),fun z => Table.lower u.link ?_ (v.cap z)⟩
    · exact (b.loc (Nat.lt_succ_self _)).mp (loc z)
    exact (b.loc (Nat.lt_succ_self _)).mpr (loc z)
  exact (u.early t).trans ((b (Nat.lt_succ_self _)).trans (v.early t).symm)

theorem Split.unique (u : Split A B a J x) (v : Split A C a J x) : B = C := by
  obtain ⟨_,_,_,_,p,q,m⟩ := u.lower
  obtain ⟨_,_,_,_,p',q',n⟩ := v.lower
  obtain ⟨rfl,rfl⟩ := p.unique p'
  have y := u.cut
  have z := (q.down_same.restrict (by omega : a+1+1 ≤ x+1)).trans
    ((u.start v).trans (q'.down_same.symm.restrict (by omega)))
  exact q.no_merge q' u.width v.width u.ordered v.ordered
    ((slide_same m n y.le z).eq q.down_n q'.down_n)

theorem of_division (w : A.n = x+1) (d : Division A B a J x) : Split A B a J x := by
  refine ⟨d.left,w,by rw [d.width,w],d.valid,d.same,d.link,d.cap,fun t => d.earlier t,?_⟩
  have b : B.n = x+1+1 := by rw [d.width,w]
  have data := d.data
  rw [take_long w.le,take_long b.le] at data
  obtain ⟨Y,T,D,K,y,M,r,p,q,eq,_,f,_,k⟩ := data
  subst T
  rcases k with ⟨e,_⟩|⟨_,_,_,_,_,⟨i,t,z⟩,_⟩
  · exact ⟨_,_,_,_,p,q,by rw [e];exact f.floor⟩
  have := z.path.bound
  omega

theorem split_exists (o : A.Ordered) (w : A.n = x+1) (h : TallAt A a J x)
    (v : Loc A a J) : ∃! B, Split A B a J x := by
  have e : EndAt A a J x := ⟨h,by
    rintro ⟨i,l,r⟩
    have := r.path.bound;omega⟩
  obtain ⟨B,d⟩ := Division.build o e v
  exact ⟨B,of_division w d,fun _ z => z.unique (of_division w d)⟩

theorem Split.division (u : Split A B a J x) (o : A.Ordered) (h : TallAt A a J x) :
    Division A B a J x := by
  have e : EndAt A a J x := ⟨h,by
    rintro ⟨i,l,r⟩
    exact (r.path.bound.not_ge (u.left.le.trans l)).elim⟩
  obtain ⟨C,d⟩ := Division.build o e ((u.same.loc (Nat.lt_succ_self _)).mp (loc u.link))
  rwa [u.unique (of_division u.left d)]
end R5Z.Letter

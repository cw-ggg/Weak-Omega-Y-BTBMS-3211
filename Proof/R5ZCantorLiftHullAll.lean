import R5ZCantorLiftHullNext
/-! Lift a pair of stable suborders through arbitrarily many promotions. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Z.Cantor.Queries.LiftRun.Hull
open Named (Books)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
variable {N : Names α} {M : Names β} {S P U : α → Prop} {T Q V : β → Prop}
variable {b : Books α α} {w : List α} {c : Books β β} {v : List β}
variable {f : α → Option β} {g : β → Option α} {x : α} {y : β} {n : ℕ}

theorem base (a : Bridge A D F G N M S T) (i : Basis A F N U) (j : Basis D G M V)
    (p : Segment F G U V f) (q : Segment G F V U g) (h : Returns U f g) :
    Result A D F G U V f g ∧ Returns V g f := by
  obtain ⟨z,k⟩ := align a i j (n:=0) p q h
  refine ⟨⟨p,h,?_,?_⟩,k⟩
  · intro x l y e
    exact (level_zero.mp (i.stable _ l)).2.trans
      (level_zero.mp (j.stable _ (p.result l e).1)).2.symm
  intro x l y e b w u
  obtain ⟨t,o⟩ := p.result l e
  obtain ⟨d,m,r,r'⟩ := a.left.point_info (i.stable _ l)
  obtain ⟨d',m',s,s'⟩ := a.right.point_info (j.stable _ t)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (u.symm.trans r))
  have v := z.nat.dense _ l _ e
  rw [m,m',Option.bind_some] at v
  refine ⟨_,_,transfer_iff.mpr ⟨?_,rfl,?_⟩,s⟩
  · rw [a.left.codec,a.right.codec];exact o
  simp only [List.mapM_cons,List.mapM_nil,a.left.finite a.right z.empty r'.fin.1 s'.fin.1 v];rfl

theorem layers (a : Bridge A D F G N M S T) (d : Bridge D A G F M N T S)
    (i : Basis A F N U) (j : Basis D G M V) (r : Recurs A D F f) (s : Recurs D A G g)
    (p : Segment F G U V f) (q : Segment G F V U g) (h : Returns U f g) (n : ℕ) :
    Result A D F G (A.Layer F U n) (D.Layer G V n) f g ∧
    Result D A G F (D.Layer G V n) (A.Layer F U n) g f := by
  induction n with
  | zero =>
    obtain ⟨l,t⟩ := base a i j p q h
    exact ⟨l,(base d j i q p t).1⟩
  | succ _ ih => exact ⟨extend a i j r s ih.1 ih.2,extend d j i s r ih.2 ih.1⟩

theorem union (h : ∀ n, Result A D F G (A.Layer F U n) (D.Layer G V n) f g) :
    Result A D F G (A.Hull F U) (D.Hull G V) f g := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rintro x ⟨n,i⟩
    obtain ⟨y,e,j,t⟩ := (h n).seg.out _ i
    exact ⟨y,e,⟨n,j⟩,t⟩
  · rintro x ⟨n,i⟩ y ⟨m,j⟩
    exact (h (max n m)).seg.lt _ (i.up (le_max_left _ _)) _ (j.up (le_max_right _ _))
  · rintro x ⟨n,i⟩;exact (h n).ret _ i
  · rintro x ⟨n,i⟩;exact (h n).st _ i
  rintro x ⟨n,i⟩;exact (h n).sq _ i

theorem all (a : Bridge A D F G N M S T) (d : Bridge D A G F M N T S)
    (i : Basis A F N U) (j : Basis D G M V) (r : Recurs A D F f) (s : Recurs D A G g)
    (p : Segment F G U V f) (q : Segment G F V U g) (h : Returns U f g) :
    Result A D F G (A.Hull F U) (D.Hull G V) f g ∧
    Result D A G F (D.Hull G V) (A.Hull F U) g f := by
  have e := layers a d i j r s p q h
  exact ⟨union fun n => (e n).1,union fun n => (e n).2⟩
end R5Z.Cantor.Queries.LiftRun.Hull

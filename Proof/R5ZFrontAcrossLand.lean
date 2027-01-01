import R5ZFrontAcrossOrder

/-! 目标反装在整头严格界以前完成。 -/
namespace R5ZFrontAcross
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open Named (Books)
set_option maxHeartbeats 2200000
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {N : Names α} {M : Names β} {S U : α → Prop} {T Q : β → Prop} {f : α → Option β}
  {b : Books α α} {c : Books β β} {w : List α} {v : List β}
  {h : Option α} {n : ℕ} {x z : α} {y t : β}
  (s : Source A F N S U h) (right : RenameTree D G M T)
  (m : Local A D F G N M S T (Slice A F h n) Q f)
include s right m

/-- 从源词许可给出的严格比较出发。只在高头处使用前层方块。 -/
theorem high (sq : Square A D (Slice A F h n) f)
    (l : Slice A F h (n+1) x) (i : A.raise x = some (b,w))
    (e : A.transfer D f b w = some (c,v)) :
    ∀ j ∈ c.high, ∃ a u, D.raise j = some (a,u) ∧ JointLT G a u c v := by
  have p := s.localPiece l i
  have old := (s.image b w p.cover).mp ⟨_,l.2.fin.1,i⟩
  intro j mem
  obtain ⟨z,k,t⟩ := Table.memberRight (Table.map_iff.mp (transfer_iff.mp e).2.1) mem
  have r := p.prior _ (.inl k)
  obtain ⟨b',w',o,lt⟩ := old _ k
  obtain ⟨a,u,e',j'⟩ := sq _ r _ t _ _ o
  exact ⟨a,u,j',across s right m ⟨r.1,r.2.next⟩ l o i e' e lt⟩

variable (d : Rules D G M T)
include d

theorem land (sq : Square A D (Slice A F h n) f)
    (l : Slice A F h (n+1) x) (i : A.raise x = some (b,w))
    (e : A.transfer D f b w = some (c,v)) : D.Lands G.real c v :=
  (d.image c v (m.cover (s.localPiece l i) e)).mpr (high s right m sq l i e)

/-- 反装输出唯一，带有限性、原号支撑和目标调用资格。 -/
theorem lower (sq : Square A D (Slice A F h n) f)
    (l : Slice A F h (n+1) x) (i : A.raise x = some (b,w))
    (e : A.transfer D f b w = some (c,v)) :
    ∃ y, G.Fin y ∧ Tracks F G x y ∧ D.raise y = some (c,v) ∧ D.lower c v = some y ∧
      (∀ j, D.Calls c v j → Q j) ∧ ∀ t, G.real t → D.raise t = some (c,v) → t = y := by
  obtain ⟨y,r,o⟩ := land s right m d sq l i e
  have p := s.localPiece l i
  obtain ⟨g,j⟩ := m.tracks p e l.2.fin r (s.uses _ l.2.fin.1 _ _ i) (d.uses _ r _ _ o)
  have u := d.lower _ r _ _ o
  exact ⟨y,g,j,o,u,m.target_calls p e,fun _ q v' => Option.some.inj
    ((d.lower _ q _ _ v').symm.trans u)⟩

/-- 推进后两头比较只要求两像真实，尚不要求它们低于目标截点。 -/
theorem compare_at (sq : Square A D (Slice A F h (n+1)) f)
    (l : Slice A F h (n+1) x) (r : Slice A F h (n+1) z)
    (j : G.real y) (p : G.real t) (e : f x = some y) (g : f z = some t) (lt : x < z) : y < t := by
  obtain ⟨_,_,i⟩ := s.total l.2.fin
  obtain ⟨_,_,i'⟩ := s.total r.2.fin
  obtain ⟨_,_,o,v'⟩ := sq _ l _ e _ _ i
  obtain ⟨_,_,o',w'⟩ := sq _ r _ g _ _ i'
  apply (d.compare _ _ j p _ _ _ _ v' w').mpr
  exact across s right m l r i i' o o' ((s.compare _ _ l.2.fin.1 r.2.fin.1 _ _ _ _ i i').mp lt)
end R5ZFrontAcross

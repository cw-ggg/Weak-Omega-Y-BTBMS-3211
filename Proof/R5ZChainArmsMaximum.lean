import R5ZChainArmsMove

/-! 同一步内仅须在有限组合法低价中取最大。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open WeakE.Cover (Letter)
variable {A : Table} {h g : Addr} {r t i j a x k : ℕ} {v w : Digits}

abbrev Count := Addr → ℕ → ℕ → Digits
def fees (p : Count) : Rates := fun h i j => charge h (p h i j)

theorem rated (o : Layer A) (p : Count) : Rated A (fees p) := by
  intro u i j m b
  have e := legal_charge (o.kinds (m.trans (Table.lt b.bit).le) b.bit) m (loc b.bit).root (p u i j)
  exact ⟨e.1,e.2.1⟩

theorem acceptable (o : Layer A) (q : A.Peak x h a) (l : 4 ≤ a)
    (v : Digits) (b : A g i x) (m : 4 ≤ i) (e : charge g v < charge h w) :
    Budget (x-2) (charge g v) (charge h w) := by
  have y := l.trans q.left.le
  have t := legal_charge (o.kinds y q.bit) l (loc q.bit).root w
  have d := legal_charge (o.kinds y b) m (loc b).root v
  have f := Table.lt b
  refine ⟨t.2.2.1,t.1,t.2.2.2 _ (List.getLast_mem _),e,d.2.2.1,?_⟩
  intro z h;have u := (d.2.1.mono (by omega : i-2 ≤ x-2-1)) z h
  rwa [show x-2-1+1=x-2 by omega] at u

theorem maximum (o : Layer A) (q : A.Peak x h a) (l : 4 ≤ a) (w : Digits)
    (f : Addr → ℕ → ℕ → Digits) (n : ℕ) : ∃ δ, Budget (x-2) δ (charge h w) ∧
    ∀ ⦃g i k⦄, A g i x → 4 ≤ i → k < n → charge g (f g i k) < charge h w → charge g (f g i k) ≤ δ := by
  let S := {z : List Letter | ∃ g i k, A g i x ∧ 4 ≤ i ∧ k < n ∧ z = charge g (f g i k) ∧ z < charge h w}
  have b : S.Finite := by
    let f' : Addr × ℕ × ℕ → List Letter := fun e => charge e.1 (f e.1 e.2.1 e.2.2)
    have t : {g | ∃ i, A g i x}.Finite := A.finite x
    apply ((t.prod ((Set.finite_Iio x).prod (Set.finite_Iio n))).image f').subset
    rintro _ ⟨g,i,k,z,_,m,rfl,_⟩;exact ⟨(g,i,k),⟨⟨i,z⟩,Table.lt z,m⟩,rfl⟩
  by_cases e : S.Nonempty
  · obtain ⟨δ,z,r⟩ := Set.Finite.exists_maximalFor id _ b e
    obtain ⟨g,i,k,p,m,_,rfl,u⟩ := z
    refine ⟨_,acceptable o q l _ p m u,?_⟩
    intro g i k d y b' f'
    exact le_of_not_gt fun z => z.not_ge (r ⟨g,i,k,d,y,b',rfl,f'⟩ z.le)
  have t := legal_charge (o.kinds (l.trans q.left.le) q.bit) l (loc q.bit).root w
  have d : [] < charge h w := by
    obtain ⟨_,_,z⟩ := List.exists_cons_of_ne_nil t.1;rw [z];exact List.nil_lt_cons _ _
  refine ⟨[],⟨t.2.2.1,t.1,t.2.2.2 _ (List.getLast_mem _),d,by simp [WordPrice.Desc],by simp⟩,?_⟩
  intro g i k p y b' f';exact (e ⟨_,g,i,k,p,y,b',rfl,f'⟩).elim
end R5ZChainArms

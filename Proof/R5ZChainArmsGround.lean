import R5ZChainArmsBare

/-! 无高行整类的无条件结论。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY (C)
open WeakE.Cover WeakE.Cover.Search
open R5PointAnchor (code child)
open R5TriProbe (R)
variable {T : Table} {h : OmegaY.Normalization.Scale.Addr} {a x n i j t k : ℕ}

theorem base_step (o : Ground T) (q : T.Peak x h a) (l : 4 ≤ a) (n : ℕ) :
    RatesStep q n basic basic (predecessor h) := by
  refine ⟨base_budget o q l,?_,?_,?_⟩
  · intro u i j k _ _ _ b _;exact (base_move l b.bit).le
  · intro u i k _ _ b f _;exact ⟨base_lower o q l b.bit f,(base_move l b.bit).le⟩
  intro u k _ b f _
  have v := ((q.right_iff le_rfl).mp b.bit).1
  exact ⟨_,by simp [basic],base_small l v,base_lower o q l v f,(base_move l v).le⟩

theorem ground_book : Book (fun T p => Ground T ∧ p = basic) := by
  constructor
  · rintro T _ ⟨_,rfl⟩ h i j l b;exact ⟨by simp [basic],base_small l b.bit⟩
  · rintro T _ x ⟨v,rfl⟩ _ _;exact ⟨basic,fun ⦃_ _ _⦄ _ _ _ => le_rfl,v.trim _,rfl⟩
  rintro T _ x h a ⟨v,rfl⟩ _ q l n
  exact ⟨_,_,base_step v q l _,v.copy q l _,rfl⟩

theorem ground_four (o : Ground T) (w : 6 ≤ T.n)
    (r : ∀ ⦃h i j⦄, 4 ≤ i → RecordEdge T h i j → h.q ≤ 4) : wt 4 T < R (child C 4) := by
  have e : T.n = T.n-3+3 := by omega
  apply at_four e (by omega)
  apply ground_book.schedule (p:=basic) ⟨o,rfl⟩;apply initial_bills _ e
  intro h i j l b
  have z := r l b
  have g : basic h i j ≤ high (h.q-2) :=
    (List.cons_lt_cons_self.mpr (List.nil_lt_cons _ _)).le
  exact g.trans (high_mono (by omega))
end R5ZChainArms

import R5ZOYRows

/-! §9.1 原生换父的真实路径和最后发送者的余列界。 -/
namespace R5Z.OY
open OmegaY.Normalization.Scale
variable {A : Table} {x i j u q : ℕ} {b g : Addr} {U V : Column}

/-- `gᵞ_b` 的图，包括向前跨过零个或多个低位。 -/
def Next (U : Column) (b : Addr) (i : ℕ) : Prop :=
  (∃ h, b < h ∧ U h i) ∧ ∀ ⦃j h⦄, b < h → U h j → j ≤ i

theorem Next.unique (p : Next U b i) (q : Next U b j) : i = j := by
  obtain ⟨h,l,t⟩ := p.1
  obtain ⟨_,w,y⟩ := q.1
  exact le_antisymm (q.2 l t) (p.2 w y)

theorem Next.record (v : Fits A x U) (p : Next U b i) : ∃ h, b < h ∧ RecAt U h i := by
  obtain ⟨h,l,t⟩ := p.1
  obtain ⟨g,r,u⟩ := record_of_paid v (g := h) (i := i) ⟨t,fun ⦃_⦄ => p.2 l⟩
  exact ⟨g,l.trans_le u,r⟩

def SameLow (U V : Column) (b : Addr) (i : ℕ) : Prop :=
  ∀ ⦃k h⦄, k < i → h ≤ b → (U h k ↔ V h k)

def high (U : Column) (b : Addr) : Column := fun h k => b < h ∧ U h k

theorem SameLow.high_dom (e : SameLow U V b u) (o : Dom U V u) :
    Dom (high U b) (high V b) u := by
  rintro i h l ⟨t,y⟩ w
  obtain ⟨k,g,a,c,z,f⟩ := o l y fun m => w ⟨t,m⟩
  have d : b < g := lt_of_not_ge fun p => f ((e c p).mpr z)
  exact ⟨k,g,a,c,⟨d,z⟩,fun m => f m.2⟩

theorem SameLow.step (o : A.Ordered) (t : u < x)
    (e : SameLow (col A x) (col A u) b u) (l : i < u)
    (p : Next (col A x) b i) :
    ∃ v, i ≤ v ∧ v < u ∧ Next (col A u) b v ∧ SameLow (col A x) (col A v) b v := by
  obtain ⟨h,c,w⟩ := p.1
  have ex : ∃ k, k < u ∧ ∃ g, b < g ∧ A g k u := by
    by_cases z : A h i u
    · exact ⟨i,l,h,c,z⟩
    obtain ⟨k,g,_,a,y,_⟩ := e.high_dom (o t) l ⟨c,w⟩ (fun r => z r.2)
    exact ⟨k,a,g,y⟩
  obtain ⟨v,a,⟨g,d,y⟩,later⟩ := last_on ex
  have z : Next (col A u) b v :=
    ⟨⟨g,d,y⟩,fun ⦃j h⦄ p w => later _ (Table.lt w) ⟨h,p,w⟩⟩
  refine ⟨v,?_,a,z,fun ⦃k f⦄ r m => (e (r.trans a) m).trans (Table.branch y r (m.trans d.le))⟩
  by_cases b : A h i u
  · exact z.2 c b
  obtain ⟨k,h',r,_,w,_⟩ := e.high_dom (o t) l ⟨c,w⟩ (fun m => b m.2)
  exact r.le.trans (z.2 w.1 w.2)

/-- 由旧表 `gᵞ_b` 箭头走零步或多步。 -/
def Path (A : Table) (b : Addr) := Relation.ReflTransGen (fun v j => Next (col A v) b j)

theorem SameLow.path (o : A.Ordered) (t : q < x)
    (e : SameLow (col A x) (col A q) b q) (l : i < q)
    (p : Next (col A x) b i) :
    ∃ u, Path A b q u ∧ Next (col A u) b i ∧
      SameLow (col A x) (col A u) b u ∧ Dom (high (col A x) b) (high (col A u) b) u := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    obtain ⟨v,r,s,z,w⟩ := e.step o t l p
    rcases r.eq_or_lt with rfl|r
    · exact ⟨q,.refl,z,e,e.high_dom (o t)⟩
    obtain ⟨k,y,a⟩ := ih v s (s.trans t) w r
    exact ⟨k,Relation.ReflTransGen.head z y,a⟩

/-- 只用真实旧表的有序性、当前格和下一父，返回最后发送者及反列界。 -/
theorem turn_path (o : A.Ordered) (qbit : A b q x) (l : i < q)
    (p : Next (col A x) b i) :
    ∃ u, Path A b q u ∧ Next (col A u) b i ∧
      SameLow (col A x) (col A u) b u ∧ Dom (high (col A x) b) (high (col A u) b) u :=
  SameLow.path o (Table.lt qbit) (fun ⦃_ _⦄ l e => Table.branch qbit l e) l p

end R5Z.OY

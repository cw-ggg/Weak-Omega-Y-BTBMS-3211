import R5ZChainHZY

/-! 弱侧祖先表的封闭后段。计秩从宿主的下一列开始。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZChain.HZY.Segment
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Series
open OmegaY.PTO (child)
open Ordinal
noncomputable section
variable {T V : Table} {a x n i j d : ℕ} {h : Addr}

structure Closed (T : Table) (a : ℕ) : Prop where
  low : Cross T (a+1) 1
  linked : Linked T a T.n

def mass (T : Table) (a : ℕ) := wt (a+1) T

theorem Closed.trim (c : Closed T a) (r : ℕ) : Closed (T.take r) a :=
  ⟨c.low.take _,fun ⦃_⦄ l b => take_bit.mpr ⟨(lt_min_iff.mp b).1,c.linked l (lt_min_iff.mp b).2⟩⟩

theorem Closed.step (c : Closed T a) (e : Edge (a+1) V T) :
    Closed V a ∧ V.take (a+1) = T.take (a+1) ∧ mass V a < mass T a := by
  refine ⟨?_,?_,lt_wt e⟩
  · cases e with
    | take => exact c.trim _
    | copy _ p l t b =>
      rw [term_eq p t b]
      refine ⟨c.low.next p l _,?_⟩
      intro j k y
      obtain ⟨r,s,u,f⟩ := inherited p l k (y.trans_eq (term_n p _))
      exact (f (Nat.lt_succ_self a)).mpr (c.linked s (u.trans p.bound))
  cases e with
  | take _ l => exact take_take _ l
  | copy _ p l t b => rw [term_eq p t b,term_cut p _ (l.trans p.left.le)]

theorem Closed.move (c : Closed T a) (e : Relation.ReflTransGen (Edge (a+1)) V T) :
    Closed V a ∧ V.take (a+1) = T.take (a+1) ∧ mass V a ≤ mass T a := by
  induction e with
  | refl => exact ⟨c,rfl,le_rfl⟩
  | tail _ h ih =>
    obtain ⟨b,k,l⟩ := c.step h
    obtain ⟨m,f,g⟩ := ih b
    exact ⟨m,f.trans k,g.trans l.le⟩

theorem descend {β : Ordinal.{0}} (l : β ≤ wt d T) :
    ∃ V, Relation.ReflTransGen (Edge d) V T ∧ wt d V = β := by
  induction T using (R5Series.wf d).induction with
  | h T ih =>
    rcases l.eq_or_lt with e|e
    · exact ⟨T,.refl,e.symm⟩
    have f : ∃ V, Edge d V T ∧ β ≤ wt d V := by
      by_contra! k
      exact e.not_ge (wt_le k)
    obtain ⟨V,g,q⟩ := f
    obtain ⟨W,z,r⟩ := ih V g q
    exact ⟨W,z.tail g,r⟩

theorem Closed.classify (c : Closed T a) (w : T.n = x+1) (l : a < x) (p : T.Peak x h i) :
    a+1 ≤ i ∨ (h = G ∧ i = a ∧ mass T a = mass (T.take x) a + 1) := by
  rcases le_or_gt (a+1) i with u|u
  · exact .inl u
  obtain rfl := (c.low u l p.bit).1
  have f := (p.high (c.linked l p.bound)).2 rfl
  refine .inr ⟨rfl,by omega,?_⟩
  unfold mass
  rw [wt_blank w l,Order.succ_eq_add_one]
  intro g j b t
  exact u.not_ge (c.low.active p b t)

theorem Closed.control (c : Closed T a) (w : T.n = x+1) (l : a < x) :
    ∃ h i, T.Peak x h i := (split_last T x).resolve_left (fun z => z (c.linked l (by omega)))

theorem Closed.real {s : GeneratedExpr} (c : Closed (R5Series.board s) a) (e : Edge (a+1) V (R5Series.board s)) :
    ∃ n, V = R5Series.board (child s n) := by
  cases e with
  | take w l =>
    obtain ⟨_,_,p⟩ := c.control w l
    exact ⟨0,by rw [R5Series.native _ w p,term_zero]⟩
  | copy w p _ t b => exact ⟨_,by rw [R5Series.native _ w p,term_eq p t b]⟩

theorem attach {s : GeneratedExpr} (c : Closed (R5Series.board s) a)
    (e : Relation.ReflTransGen (Edge (a+1)) V (R5Series.board s)) :
    ∃ t : GeneratedExpr, V = R5Series.board t ∧ OmegaY.Expansion.Dynamics.Path s.val t.val := by
  generalize eq : R5Series.board s = T at e
  induction e generalizing s with
  | refl => exact ⟨s,eq.symm,.refl _⟩
  | tail _ step ih =>
    subst_vars
    obtain ⟨n,rfl⟩ := c.real step
    obtain ⟨t,b,k⟩ := ih (c.step step).1 rfl
    have ne : s.val.val ≠ [] := by
      intro z
      have y := (c.step step).2.2
      rw [mass,mass,wt_empty (A:=R5Series.board s) (by rw [R5Series.board,code_n,len,z]; simp)] at y
      exact (not_lt_of_ge zero_le) y
    exact ⟨t,b,((OmegaY.Expansion.Dynamics.Path.refl s.val).tail n ne).trans k⟩

theorem all_ranks {s : GeneratedExpr} (c : Closed (R5Series.board s) a) {β : Ordinal.{0}}
    (h : β ≤ mass (R5Series.board s) a) : ∃ t : GeneratedExpr,
    OmegaY.Expansion.Dynamics.Path s.val t.val ∧ Closed (R5Series.board t) a ∧
    (R5Series.board t).take (a+1) = (R5Series.board s).take (a+1) ∧ mass (R5Series.board t) a = β := by
  obtain ⟨V,e,m⟩ := descend h
  obtain ⟨t,rfl,k⟩ := attach c e
  exact ⟨t,k,(c.move e).1,(c.move e).2.1,m⟩
end
end R5ZChain.HZY.Segment

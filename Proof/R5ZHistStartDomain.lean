import R5ZHistStartExample
/-! 初表和首笔之后的两阶段不变量。余菜单在两个阶段都由初表限定。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}
variable {M : Menu}

theorem idle_read (n : Nested (A.length+1) D) (u : Tick A b D s none) : CanRead A b s D := by
  have no : ∀ P R V, Draw A.length b s D P R V → ∀ G, Closes (A ++ [b]) (project A.length V) G →
      forest P < G → False := by
    intro P R V d G cl gt
    cases u with
    | skip f => exact f d.matched
    | flat h c l =>
      obtain ⟨rfl,rfl,rfl⟩ := d.same h
      rw [Protect.close_same cl c] at gt
      exact gt.not_ge l
  refine ⟨?_,?_,fun _ _ _ d _ c g => (no _ _ _ d _ c g).elim,fun _ _ _ d _ c g => (no _ _ _ d _ c g).elim⟩
  · intro m
    cases u with
    | skip f => exact (f m).elim
    | flat h => exact ⟨_,_,_,h⟩
  intro P R V d
  rw [show (receive A b s).length=A.length+1+1 by simp [receive]]
  exact (read_nested d n).weak (by omega)

theorem idle_no_write (u : Tick A b t.before t.fee none) (w : Write A b t) : False := by
  have k : Tick A b t.before t.fee (some t) := .grow rfl rfl w
  have e := u.unique k (by simp)
  contradiction

def Stage (A : Stack) (b : Column) (D : Forest) (M : Menu) (F : Forest) :=
  M ⊆ menu A.length D ∧ M.Pairwise (· < ·) ∧ (D = F ∨ ∃ t, t.before = D ∧ Write A b t ∧
    t.result A.length = F ∧ ∀ s ∈ M, t.fee < s)

theorem begins (A : Stack) (b : Column) (D : Forest) : Stage A b D (menu A.length D) D :=
  ⟨List.Subset.refl _,menu_order _ _,.inl rfl⟩

theorem domain (a : Ready A b D) : Domain A b (Stage A b D) := by
  constructor
  · rintro s K F ⟨sub,_,rfl|⟨t,rfl,w,rfl,lt⟩⟩ _
    · have m := sub List.mem_cons_self
      exact can_read a.start.entry a.enter.shape a.order.borders (menu_ok m) (a.guard _ m)
    exact idle_read (a.enter.advance a.start.host a.start.entry w).2.1.shape
      (later_flat a.toOpening a.order w (lt _ List.mem_cons_self) (menu_ok (sub List.mem_cons_self)))
  · rintro s K F ⟨sub,sort,h⟩ _ _
    refine ⟨fun _ y => sub (List.mem_cons_of_mem _ y),(List.pairwise_cons.mp sort).2,?_⟩
    exact h.imp_right fun ⟨t,e,w,y,lt⟩ => ⟨t,e,w,y,fun _ m => lt _ (List.mem_cons_of_mem _ m)⟩
  rintro t K ⟨sub,sort,rfl|⟨u,rfl,w,r,lt⟩⟩ o v
  · exact ⟨(a.enter.advance a.start.host o v).1,fun _ y => sub (List.mem_cons_of_mem _ y),
      (List.pairwise_cons.mp sort).2,.inr ⟨t,rfl,v,rfl,(List.pairwise_cons.mp sort).1⟩⟩
  have z := later_flat a.toOpening a.order w (lt _ List.mem_cons_self) (menu_ok (sub List.mem_cons_self))
  rw [r] at z
  exact (idle_no_write z v).elim

end R5Z.HistStart

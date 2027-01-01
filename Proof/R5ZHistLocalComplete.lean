import R5ZHistLocalPreserve
/-! 只在初始底体核验两项，不再逐次假定收到的冠符合 Check。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

structure Entrance (A : Stack) (b : Column) (D : Forest) : Prop where
  upper : Ceilings (A ++ [b]) D.cols
  shape : Nested (A.length+1) D

theorem Entrance.advance (e : Entrance A b t.before) (h : Host A b) (o : Current A b t.before)
    (w : Write A b t) : Check A b t ∧ Entrance A b (t.result A.length) ∧ Nested (A.length+1) t.new ∧
    Framed (HistRun.anchor A.length t+1) (area A.length t) := by
  have weak : Weak A.length (receive A b t.fee).length t.read := by
    rw [show (receive A b t.fee).length=A.length+1+1 by simp [receive]]
    exact (read_nested w.read e.shape).weak (by omega)
  obtain ⟨f,g⟩ := receive_checks h w o.fit e.upper
  obtain ⟨n,u⟩ := write_nested w e.shape o.fit.1
  exact ⟨⟨weak,f,g⟩,⟨write_ceilings h w o e.upper weak,u⟩,n,read_framed w e.shape⟩

theorem carry {M : Menu} (h : Host A b) (o : Current A b D) (e : Entrance A b D)
    (run : exec A b M D = some L) :
    Entrance A b (finalBody A.length D L) ∧ ∀ t ∈ L, Entrance A b t.before ∧ Check A b t ∧
      Entrance A b (t.result A.length) ∧ Nested (A.length+1) t.new ∧
      Framed (HistRun.anchor A.length t+1) (area A.length t) := by
  induction M generalizing D L with
  | nil => simp only [exec_nil,Option.some.injEq] at run;subst L;exact ⟨e,by simp⟩
  | cons s M ih =>
    rcases exec_cons run with ⟨_,y⟩|⟨t,T,rfl,k,y⟩
    · exact ih o e y
    obtain ⟨rfl,rfl,w⟩ := tick_write k
    have v := e.advance h o w
    obtain ⟨f,p⟩ := ih (w.step h o v.1).2.1 v.2.1 y
    refine ⟨f,?_⟩
    intro u m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨e,v⟩
    exact p u m

theorem checks (h : Start A b D) (e : Entrance A b D) (run : execute A b D = some L) :
    ∀ t ∈ L, Check A b t := fun t m => ((carry h.host h.entry e run).2 t m).2.1

theorem complete_local (h : Start A b D) (e : Entrance A b D) (run : execute A b D = some L) :
    Finished A b D L ∧ Entrance A b (finalBody A.length D L) :=
  ⟨HistRun.complete h run (checks h e run),(carry h.host h.entry e run).1⟩

end R5Z.HistLocal

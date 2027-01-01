import R5ZHistRunNest
/-! 只查入口附高的宿主，往后每次写回仍逐槽满足两裸上界。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x z i : ℕ} {A B R : Stack} {a b c : Column} {D G V : Forest} {s : List Key} {t : Patch} {U : List Patch}
    {M : List ℕ} {K : Menu}

theorem paid_limits (h : Paid M z G) : Limits z G := by
  intro P a H u p F m B c J v
  obtain ⟨L,_,k⟩ := pay_to_place h u
  obtain ⟨_,y,g⟩ := pay_to_place (k.2 _ m) v
  exact g.1 _ (y List.mem_cons_self)

theorem limits_paid (h : Limits z G) (y : ∀ x ∈ M, Limit x z G two) : Paid M z G := by
  induction n : sizeOf G using Nat.strongRecOn generalizing z M G with
  | ind m ih =>
    cases G with
    | node R =>
      refine .node ?_
      intro P a T e
      have u : Place z (forest R) P a (PhysBT.body (z+P.length) T) := by rw [e];exact here _ _ _ _
      refine ⟨fun _ t => y _ t _ _ _ u,?_⟩
      rintro ⟨p,F⟩ k
      have small : sizeOf F < m := by
        have g := List.sizeOf_lt_of_mem (show a ∈ R by rw [e];simp)
        have l := List.sizeOf_lt_of_mem k
        rw [Tree.node.sizeOf_spec] at n;rw [Prod.mk.sizeOf_spec] at l;omega
      have len (B : Stack) : z+(P ++ [a] ++ B).length=z+P.length+1+B.length := by simp;omega
      refine ih _ small ?_ ?_ rfl
      · intro B c J v q V r
        have w := h _ _ _ (nested_place u k v) q V r
        rw [len] at w;exact w
      intro x mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact h _ _ _ u _ _ k
      intro B c J v
      have w := y _ mem _ _ _ (nested_place u k v)
      rw [len] at w;exact w

theorem pay_iff : Paid [] z G ↔ Limits z G := ⟨paid_limits,fun h => limits_paid h (by simp)⟩

theorem graded_paid (h : History.Graded z G) : Paid [] z G := by
  rw [pay_iff]
  intro P a H u p F m B c J v i y
  obtain ⟨k,t⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨r,b,g⟩ := v
  exact host_due (h _ _ _ u _ _ _ _ _ _ _ _ t g).2 y

theorem paid_trace (h : Host A b) (d : Current A b D) (n : K.Pairwise (· < ·))
    (eq : exec A b K D = some U) (q : ∀ t ∈ U, Check A b t) (start : Paid [] (A.length+1) D) :
    Paid [] (A.length+1) (finalBody A.length D U) ∧ ∀ t ∈ U, Paid [] (A.length+1) t.new := by
  induction K generalizing D U with
  | nil => simp only [exec_nil,Option.some.injEq] at eq;subst U;exact ⟨start,by simp⟩
  | cons s K ih =>
    have y := (List.pairwise_cons.mp n).2
    rcases exec_cons eq with ⟨_,e⟩|⟨t,T,rfl,k,e⟩
    · exact ih d y e q start
    obtain ⟨rfl,rfl,wr⟩ := tick_write k
    have c := q _ List.mem_cons_self
    obtain ⟨p,u⟩ := wr.paid start d.fit.1 c.weak
    obtain ⟨g,k⟩ := ih (wr.step h d c).2.1 y e (fun _ m => q _ (List.mem_cons_of_mem _ m)) u
    exact ⟨g,fun _ v => (List.mem_cons.mp v).elim (by rintro rfl;exact p) (k _)⟩

end R5Z.HistRun

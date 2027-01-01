import R5ZHistoryChange
/-! 首遇上取和复补的总性。可从标准原件取得正文，无须先给一次完成动作。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {s : List Key}
    {D H F V E G J K : Forest} {o y r : ColAddr}

theorem original_form (f : Formed (original w P l q H c R)) :
    Formed (forest P) ∧ (∀ e ∈ l, Formed e.2) ∧ Formed H := by
  cases f with
  | node ne a =>
    have h := a _ (List.mem_append.mpr (.inr List.mem_cons_self))
    refine ⟨formed_back (w := w) (d := 1) ?_,?_,h (q,H) (by simp)⟩
    · rw [Phys.shift_cols]
      exact .node (fun v m => ne _ (List.mem_append.mpr (.inl m)))
        (fun v m => a _ (List.mem_append.mpr (.inl m)))
    intro e m
    have k : (shiftVal w 1 e.1,shift w 1 e.2) ∈ move w 1 l := by
      rw [move,mapCol_eq_map];exact List.mem_map.mpr ⟨_,m,rfl⟩
    exact formed_back (w := w) (d := 1) (h _ (List.mem_append.mpr (.inl k)))

theorem Hit.form (h : Hit w V G) (v : Formed V) : Formed G := by
  induction h with
  | here =>
    obtain ⟨p,a,_⟩ := original_form v
    exact bit_formed.mpr ⟨p,a,.node (by simp) (by simp)⟩
  | inside _ _ _ _ _ _ ih =>
    obtain ⟨p,a,b⟩ := original_form v
    exact bit_formed.mpr ⟨p,a,ih b⟩

theorem project_form (w : ℕ) (v : Formed V) : Formed (project w V) := by
  rcases crop w v with ⟨G,rfl⟩|⟨G,h⟩
  · rw [project_shift];exact formed_back v
  rw [h.project];exact h.form v

theorem projection_unique (A : Stack) (w : ℕ) (v : Formed V) :
    ∃! G, Closes A (project w V) G := by
  obtain ⟨G,f⟩ := (project_form w v).close A
  exact ⟨G,f,fun _ h => Protect.close_same h f⟩

theorem Selection.projects (sel : Selection A b s P V (Phys.body E r))
    (std : IsStd E) (st : StackAt E r A) (get : E.colAt r = some b)
    (er : Early A.length s) :
    ∃! G, Closes (A ++ [b]) (project A.length V) G ∧ (Rows (A.length+1) G → Scanned A.length s G.cols) := by
  obtain ⟨y,_,_,_,k⟩ := sel.at_source st get
  have f := formed_back (Protect.shorter_formed (Protect.native_body_formed (std_inL std).2.1 y) k.subset)
  obtain ⟨G,g,u⟩ := projection_unique (A ++ [b]) A.length f
  exact ⟨G,⟨g,sel.high std st get er g⟩,fun _ m => u _ m.1⟩

end R5Z.History

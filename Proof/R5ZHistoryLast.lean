import R5ZHistoryMove
/-! 末裸已经降号时，所有重新补入的内容都在第一处旧号之后。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w e z : ℕ} {A P : Stack} {H F V U : Forest} {s : List Key} {c : Column}

theorem end_prefix (t : Horizontal A P c F) (e : ℕ) :
    gwordAt e (forest (P ++ [c])) <+: gwordAt e F := by
  cases t with
  | off => exact List.prefix_refl _
  | on =>
    simp only [complete,forest,gwordAt,gwordCols_append_E3]
    exact List.prefix_append _ _

theorem close_prefix (t : Closes A H F) (e : ℕ) : gwordAt e H <+: gwordAt e F := by
  induction t generalizing e with
  | empty => exact List.prefix_refl _
  | flat _ h => exact end_prefix h e
  | @deep A P l p U V G _ _ h ih =>
    refine List.IsPrefix.trans ?_ (end_prefix h e)
    obtain ⟨D,f⟩ := final_layout e P l
    change gwordAt e (lastBit P l p U) <+: gwordAt e (lastBit P l p V)
    rw [f,f]
    obtain ⟨T,q⟩ := ih (e+1)
    exact ⟨T,by rw [List.append_assoc,List.cons_append,q]⟩

theorem width_saturated (p : ℕ) (a : Atom) (r : BT.parent a = ↑p) (D T : List Atom) :
    projectWord p (D ++ a::T) = projectWord p (D ++ [a]) := by
  induction D with
  | nil => simp [projectWord,width,List.foldr_cons,r]
  | cons b D ih =>
    have k (L : List Atom) : width p (b::L) = if BT.parent b = ↑p then 1 else width p L+1 := rfl
    unfold projectWord at *
    rw [List.cons_append,List.cons_append,k,k]
    split <;> simp [ih]

theorem nudged (t : Nudge w s z (shift w 1 H) U) (b : Closes A U V) : project w V = H := by
  obtain ⟨D,a,r,_,f⟩ := t.layout 0
  obtain ⟨T,x⟩ := close_prefix b 0
  change gword U = _ at f
  change gword U ++ T = gword V at x
  refine Eq.trans (b := project w U) ?_ t.project
  apply gword_injective
  rw [project_word,project_word,← x,f,List.append_assoc,List.singleton_append,width_saturated _ a r]

/-- 实际两个支路。末降会在去链处截住，未降则移位后的补全恰等于原体的插号。 -/
theorem restore_branch {B : Forest} {T : Stack} (a : Insertion w A T) (b : Peels A F B)
    (u : Drops w s T.length (shift w 1 B) U) (v : Closes T U V) (sealed : Sealed A F) :
    (Nudge w s T.length (shift w 1 B) U ∧ project w V = B) ∨
    (U = shift w 1 B ∧ V = shift w 1 F) := by
  rcases u with u|⟨_,rfl⟩
  · exact .inl ⟨u,nudged u v⟩
  exact .inr ⟨rfl,Protect.close_same v (a.close (b.close sealed))⟩

theorem sealed_close (h : Sealed A F) (t : Formed F) : Closes A F F := by
  induction t generalizing A with
  | @node R nz _ ih =>
    cases R using List.reverseRecOn with
    | nil => exact .empty
    | append_singleton P c =>
      have l : c ∈ P ++ [c] := by simp
      have e := nz _ l
      cases c using List.reverseRecOn with
      | nil => contradiction
      | append_singleton L b =>
        obtain ⟨p,U⟩ := b
        cases h with
        | node h k =>
          obtain ⟨_,_,y,r⟩ := start_local h
          obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp y
          by_cases m : Skip (A.length+P.length) U
          · exact .flat m r
          exact .deep m (ih _ l (p,U) (by simp) (k P _ [] rfl (p,U) (by simp))) r

theorem restore_after {B : Forest} {T : Stack} (a : Insertion w A T) (b : Peels A F B)
    (u : Drops w s T.length (shift w 1 B) U) (v : Closes T U V) (sealed : Sealed A F)
    (t : Formed F) : Closes A (project w V) F := by
  rcases restore_branch a b u v sealed with ⟨_,e⟩|⟨_,e⟩
  · rw [e];exact b.close sealed
  rw [e,project_shift];exact sealed_close sealed t

end R5Z.History

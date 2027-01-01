import R5ZRaiseTagsBTClip
set_option maxHeartbeats 2400000
namespace R5ZRaiseTagsBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZBTMaterial hiding pair
open R5ZBTFirst (labels Last LC LL labels_cons labels_app labels_ne LC_eq LL_app LL_cons LC_cons
  gword_append prefix_col prefix_slot)
open R5WReselectReview (Cut)
variable {n p r : ℕ} {d F G : Forest} {cs ds bs ts : List Column} {c a : Column}
  {x y : Cut} {s : Stack}


theorem Clipped.column (h : Clipped (.node (a::cs)) (.node (c::ds))) :
    ∃ k, 1 ≤ k ∧ a = (spCol k c).1 ∧ (cs ≠ [] → a = c) := by
  obtain ⟨b,es,k,e,j,l,r,_⟩ := prefix_col (cs:=[]) (a:=a) (ds:=cs) (congrArg Tree.cols h.take.symm)
  obtain ⟨rfl,rfl⟩ := List.cons.inj e;exact ⟨k,l,j,r⟩

theorem Clipped.inner (h : Clipped (.node (a::cs)) (.node (c::ds)))
    (g : R5ZBTMaterial.Good c) (m : (p,F) ∈ a) : ∃ G, (p,G) ∈ c ∧ Clipped F G := by
  have self (v : (p,F) ∈ c) : ∃ G, (p,G) ∈ c ∧ Clipped F G :=
    ⟨_,v,List.prefix_rfl,.inl rfl⟩
  obtain ⟨k,l,e,j⟩ := h.column
  by_cases ne : cs ≠ []
  · exact self ((j ne) ▸ m)
  push Not at ne;subst cs
  obtain ⟨es,ts,w⟩ := List.append_of_mem m
  cases ts with
  | cons b ts =>
    obtain ⟨q,H⟩ := b
    have r : (spCol k c).1 = (es ++ [(p,F)]) ++ (q,H)::ts := by rw [← e,w,List.append_assoc];rfl
    obtain ⟨_,_,_,eq,_⟩ := prefix_slot l r
    exact self (by rw [eq];simp)
  | nil =>
    obtain ⟨G,u,n,eq,z⟩ := prefix_slot l (e.symm.trans w)
    have mg : (p,G) ∈ c := by rw [eq];simp
    rcases h.2 with t|⟨zero,last⟩
    · exact self ((List.cons.inj (Tree.node.inj t)).1 ▸ m)
    rw [Last,labels_cons] at last
    have lastF := last.left.height m
    by_cases ep : p = 0
    · have off : G = .empty := by
        rcases g with k|⟨q,b,rfl⟩
        · have y : 1 ≤ p := k _ mg;omega
        rcases List.mem_cons.mp mg with v|v
        · exact (Prod.mk.inj v).2
        exact (Prod.mk.inj (List.mem_singleton.mp v)).2
      rw [off] at mg
      rw [R5ZBTFirst.no_body last.left m (by omega)] at *
      exact self mg
    refine ⟨_,mg,by rw [z,clipped_word];exact List.take_prefix _ _,.inr ⟨?_,lastF⟩⟩
    rw [labels_cons] at zero
    rw [show labels (.node []) = [] from rfl,List.append_nil] at zero last
    rw [LC_eq (List.ne_nil_of_mem m),w,LL_app,LL_cons] at zero last
    have i := (List.mem_append.mp zero).resolve_left fun v =>
      Nat.not_succ_le_zero _ (last _ _ rfl (List.cons_ne_nil _ _) _ v)
    have q := (List.mem_cons.mp i).resolve_left (fun j => ep (WithBot.coe_injective j.symm))
    exact (List.mem_append.mp q).resolve_right (fun v => List.not_mem_nil v)
end R5ZRaiseTagsBT

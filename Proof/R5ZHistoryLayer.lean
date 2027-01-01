import R5ZHistoryCrop
/-! 把上取、补全合成一层可读的结构。跳过的最低尾也允许只做上取。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w p q : ℕ} {A P R T : Stack} {H V F J K G : Forest} {c l : Column}

def Finish (A : Stack) (F G : Forest) := G = F ∨ Closes A F G

def Ended (A P : Stack) (c : Column) (G : Forest) :=
  G = forest (P ++ [c]) ∨ Horizontal A P c G

theorem Ended.split (e : Ended A P c G) : ∃ T, G = forest (P ++ c::T) ∧
    (T = [] ∨ T = closeLevel (A.length+P.length) c) := by
  rcases e with rfl|e
  · exact ⟨[],rfl,.inl rfl⟩
  cases e with
  | off => exact ⟨[],rfl,.inl rfl⟩
  | on => exact ⟨_,by rw [complete,List.append_assoc];rfl,.inr rfl⟩

theorem finish_split (h : Finish A (lastBit P l p J) G) :
    ∃ K, Finish (A ++ P ++ [l ++ [(p,J)]]) J K ∧
      Finish (A ++ P ++ [l ++ [(p,K)]]) J K ∧ Ended A P (l ++ [(p,K)]) G := by
  rcases h with rfl|t
  · exact ⟨J,.inl rfl,.inl rfl,.inl rfl⟩
  generalize u : lastBit P l p J = U at t
  cases t with
  | empty => simp [lastBit,forest,Tree.empty] at u
  | flat _ v =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Protect.bit_same u
    exact ⟨_,.inl rfl,.inl rfl,.inr v⟩
  | deep off a v =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Protect.bit_same u
    have b : Tree.empty < J := Forest.empty_lt (fun e => off (.inl e))
    have k := public_send (A ++ P).length p l [] b a.ext
    exact ⟨_,.inr a,.inr (same_close ((Agree.refl _).snoc k) a),.inr v⟩

/-- 首遇确在末列中，或该层全程只有改号。 -/
inductive Last (w : ℕ) (l : Column) (p : ℕ) (J : Forest) (q : ℕ) (H : Forest)
    (c : Column) (R : Stack) : Prop where
  | found : (∀ Q, Hit w (original w Q l q H c R) (lastBit Q l p J)) →
      (q = w ∧ p = w ∧ J = Tree.empty ∨ q = shiftVal w 1 p ∧ Hit w H J) → Last w l p J q H c R
  | whole : q = shiftVal w 1 p → H = shift w 1 J → c = [] → R = [] → Last w l p J q H c R

theorem last_origin (a : Formed V) (e : Finish A (project w V) G) (ne : G ≠ Tree.empty) :
    ∃ P l p J q H c R, V = original w P l q H c R ∧ Last w l p J q H c R ∧
      Finish A (lastBit P l p J) G := by
  rcases crop w a with ⟨K,rfl⟩|⟨K,h⟩
  · rw [project_shift] at e
    have non : K ≠ Tree.empty := by
      rintro rfl
      rcases e with eq|cl
      · exact ne eq
      exact ne (Protect.close_same cl .empty)
    cases K with
    | node B =>
      cases B using List.reverseRecOn with
      | nil => exact (non rfl).elim
      | append_singleton P b =>
        have t : b ≠ [] := by
          intro eq
          subst b
          rw [show shift w 1 (.node (P ++ [[]])) = forest (P.map (move w 1) ++ [[]]) by
            rw [← show forest (P ++ [[]]) = .node (P ++ [[]]) from rfl,Phys.shift_cols,List.map_append];rfl] at a
          cases a with
          | node y _ => exact y [] (by simp) rfl
        cases b using List.reverseRecOn with
        | nil => contradiction
        | append_singleton l v =>
          obtain ⟨p,J⟩ := v
          refine ⟨P,l,p,J,_,_,_,_,?_,.whole rfl rfl rfl rfl,e⟩
          change shift w 1 (forest _) = _
          rw [Phys.shift_cols,List.map_append,List.map_singleton,move_end];rfl
  rw [h.project] at e
  cases h with
  | here P l H c R =>
    exact ⟨_,_,_,_,_,_,_,_,rfl,.found (fun _ => .here _ _ _ _ _) (.inl ⟨rfl,rfl,rfl⟩),e⟩
  | inside P l p c R y =>
    exact ⟨_,_,_,_,_,_,_,_,rfl,.found (fun _ => .inside _ _ _ _ _ y) (.inr ⟨rfl,y⟩),e⟩

end R5Z.History

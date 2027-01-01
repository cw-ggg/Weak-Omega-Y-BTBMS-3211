import R5ZHistorySharp
/-! C++ `removeFirst` 的结构分解。首遇在一列中，或在它的某笔费用中。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w e p : ℕ} {A P R : Stack} {H V F : Forest} {c l : Column}

def original (w : ℕ) (P : Stack) (l : Column) (q : ℕ) (H : Forest) (c : Column) (R : Stack) :=
  forest (P.map (move w 1) ++ (move w 1 l ++ (q,H)::c)::R)

inductive Hit (w : ℕ) : Forest → Forest → Prop where
  | here (P : Stack) (l : Column) (H : Forest) (c : Column) (R : Stack) :
      Hit w (original w P l w H c R) (lastBit P l w Tree.empty)
  | inside {H K : Forest} (P : Stack) (l : Column) (p : ℕ) (c : Column) (R : Stack) :
      Hit w H K → Hit w (original w P l (shiftVal w 1 p) H c R) (lastBit P l p K)

theorem first_missing {α β : Type} (f : α → β) (L : List β) :
    (∃ X, L = List.map f X) ∨ ∃ X b Y, L = List.map f X ++ b::Y ∧ ¬∃ a, b = f a := by
  induction L with
  | nil => exact .inl ⟨[],rfl⟩
  | cons a L ih =>
    by_cases k : ∃ b, a = f b
    · obtain ⟨b,rfl⟩ := k
      rcases ih with ⟨X,rfl⟩|⟨X,u,Y,rfl,g⟩
      · exact .inl ⟨b::X,rfl⟩
      exact .inr ⟨b::X,_,_,rfl,g⟩
    exact .inr ⟨[],_,_,rfl,k⟩

theorem crop (w : ℕ) (a : Formed F) : (∃ G, F = shift w 1 G) ∨ ∃ G, Hit w F G := by
  induction a with
  | @node T _ _ ih =>
    rcases first_missing (move w 1) T with ⟨G,rfl⟩|⟨P,b,R,rfl,u⟩
    · exact .inl ⟨forest G,(Phys.shift_cols w 1 G).symm⟩
    have bmem : b ∈ P.map (move w 1) ++ b::R := by simp
    let step := fun v : ℕ × Forest => (shiftVal w 1 v.1,shift w 1 v.2)
    rcases first_missing step b with ⟨l,rfl⟩|⟨l,⟨p,H⟩,c,rfl,g⟩
    · exact (u ⟨l,by rw [move,mapCol_eq_map];rfl⟩).elim
    have eq : l.map step = move w 1 l := by rw [move,mapCol_eq_map];rfl
    by_cases h : p = w
    · subst p; rw [eq];exact .inr ⟨_,.here P l H c R⟩
    have q : p = shiftVal w 1 (lower w p) := by unfold shiftVal lower;split_ifs <;> omega
    rcases ih _ bmem (p,H) (by simp) with ⟨K,b⟩|⟨K,k⟩
    · exact (g ⟨(lower w p,K),Prod.ext q b⟩).elim
    rw [eq,q];exact .inr ⟨_,.inside P l _ c R k⟩

theorem full_layout (e : ℕ) (P : Stack) (l : Column) (p : ℕ) (H : Forest) (c : Column) (R : Stack) :
    gwordAt e (forest (P ++ (l ++ (p,H)::c)::R)) = gwordAt e (lastBit P l p H) ++
      (gwordLater e c ++ gwordCols e R) := by
  rw [forest,gwordAt,gwordCols_append_E3,gwordCols,lastBit,word_end]
  cases l with
  | nil => simp [gwordCol,gwordLater]
  | cons b l => cases b;simp [gwordCol,gwordLater_append_E3,gwordLater]

theorem moved_layout (w e : ℕ) (P : Stack) (l : Column) : ∃ B,
    (∀ p H, gwordAt e (lastBit P l p H) = B ++ finalAtom e l p :: gwordAt (e+1) H) ∧
    (∀ q H c R, gwordAt e (original w P l q H c R) = B.map (GAtom.map (shiftVal w 1)) ++
      finalAtom e l q :: (gwordAt (e+1) H ++ (gwordLater e c ++ gwordCols e R))) := by
  obtain ⟨B,f⟩ := final_layout e P l
  obtain ⟨T,g⟩ := final_layout e (P.map (move w 1)) (move w 1 l)
  have keep (q : ℕ) : finalAtom e (move w 1 l) q = finalAtom e l q := by
    simp [finalAtom,move,mapCol_eq_map]
  have same := gwordAt_map (shiftVal w 1) e (lastBit P l 0 Tree.empty)
  have y : (lastBit P l 0 Tree.empty).map (shiftVal w 1) =
      lastBit (P.map (move w 1)) (move w 1 l) (shiftVal w 1 0) Tree.empty := by
    change shift _ _ _ = _
    rw [lastBit,Phys.shift_cols,List.map_append,List.map_singleton,move_end];rfl
  rw [y,g,f,keep,List.map_append,List.map_cons,final_map] at same
  have a := (List.append_singleton_inj.mp (show T ++ [finalAtom e l (shiftVal w 1 0)] =
    B.map (GAtom.map (shiftVal w 1)) ++ [finalAtom e l (shiftVal w 1 0)] from same)).1
  refine ⟨B,f,?_⟩
  intro q H c R
  rw [original,full_layout,g,keep,a,List.append_assoc,List.cons_append]

theorem Hit.layout (h : Hit w F H) (e : ℕ) : ∃ L a T, BT.parent a = ↑w ∧
    gwordAt e H = L ++ [a] ∧ gwordAt e F = L.map (GAtom.map (shiftVal w 1)) ++ a::T := by
  induction h generalizing e with
  | here P l K c R =>
    obtain ⟨B,f,t⟩ := moved_layout w e P l
    exact ⟨_,_,_,final_parent e l w,f w Tree.empty,t w K c R⟩
  | @inside H K P l p c R _ ih =>
    obtain ⟨B,f,t⟩ := moved_layout w e P l
    obtain ⟨L,a,U,r,u,d⟩ := ih (e+1)
    refine ⟨B ++ finalAtom e l p :: L,a,U ++ (gwordLater e c ++ gwordCols e R),r,?_,?_⟩
    · rw [f,u,List.append_assoc,List.cons_append]
    rw [t,d,List.map_append,List.map_cons,final_map,List.append_assoc,List.append_assoc,List.cons_append];rfl

theorem Hit.project (h : Hit w F H) : BT.project w F = H := by
  obtain ⟨L,a,T,r,u,d⟩ := h.layout 0
  apply gword_injective
  change gword F = _ at d
  rw [project_word,d,width_saturated _ a r]
  have q : projectWord w (L.map (GAtom.map (shiftVal w 1)) ++ [a]) = L ++ [a] := by
    clear d u
    induction L with
    | nil =>
      have v : GAtom.map (lower w) a = a := by
        obtain ⟨i,j,p⟩ := a
        change p = ↑w at r;subst p
        change ((i,j,WithBot.map (lower w) (↑w)) : ℕ × ℕ × WithBot ℕ) = (i,j,↑w)
        simp [lower];rfl
      simp [projectWord,width,r,v]
    | cons b L ih =>
      have ne : BT.parent (GAtom.map (shiftVal w 1) b) ≠ ↑w := by
        obtain ⟨i,j,p⟩ := b
        change p.map (shiftVal w 1) ≠ ↑w
        induction p using WithBot.recBotCoe with
        | bot => exact WithBot.bot_ne_coe
        | coe n =>
          intro f
          have t : shiftVal w 1 n = w := WithBot.coe_injective f
          unfold shiftVal at t;split at t <;> omega
      have drop : GAtom.map (lower w) (GAtom.map (shiftVal w 1) b) = b := by
        obtain ⟨i,j,p⟩ := b
        change ((i,j,(p.map (shiftVal w 1)).map (lower w)) : ℕ × ℕ × WithBot ℕ) = (i,j,p)
        induction p using WithBot.recBotCoe with
        | bot => rfl
        | coe n => simp [shiftVal,lower];split_ifs <;> omega
      have k (b : Atom) (L : List Atom) : width w (b::L) = if BT.parent b = ↑w then 1 else width w L+1 := rfl
      simp only [projectWord,List.map_cons,List.cons_append,k,if_neg ne,List.take_succ_cons,drop] at ih ⊢
      rw [ih]
  exact q.trans u.symm

end R5Z.History

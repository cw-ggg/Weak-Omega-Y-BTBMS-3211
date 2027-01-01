import R5ZHistLocalUpper
/-! 把相邻上限传过首次旧号及其最低补链。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem short_below (x : ℕ) (R : Row Key) : tokens (shortRest x R) ≤ tokens R := by
  cases R using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton R a =>
    rw [append_short _ _ _ (by simp),cancel_front]
    change [toLex (floorLast x a)] ≤ [toLex a]
    have k : toLex (floorLast x a) ≤ toLex a :=
      Prod.Lex.le_iff.mpr (.inr ⟨by rw [floorLast];split <;> rfl,floor_below _ _⟩)
    rcases k.lt_or_eq with y|y
    · exact le_of_lt (List.Lex.rel y)
    rw [y]

theorem minimum_upper (n : nextMin z c = some a) (m : mark (priceRow z c) = some i) :
    single a ≤ single (full z c i) := by
  obtain ⟨j,g,y⟩ := next_row n
  obtain rfl := Option.some.inj (m.symm.trans g)
  rw [price_le (z+1),y,full,head_relative (by omega) _ (due_early _),minRow,reply,cancel_front]
  exact short_below _ _

theorem level_ceilings (A : Stack) (c : Column) : Ceilings A (c::closeLevel A.length c) := by
  induction f : debt (priceRow A.length c) using Nat.strongRecOn generalizing A c with
  | ind i ih =>
    rw [close_eq,ceilings_cons]
    cases n : nextMin A.length c with
    | none => simp [Upper,Ceilings]
    | some a =>
      constructor
      · intro _ _ m _ e
        obtain rfl := Option.some.inj e
        exact minimum_upper n m
      have k : debt (priceRow (A ++ [c]).length a) < i := by simpa using (debt_min n).trans_eq f
      simpa using ih _ k (A ++ [c]) a rfl

theorem lift_last (g : Gap w 1 A B) (k : Last w l p J q H c R)
    (f : Finish A (lastBit P l p J) (forest (P ++ (l ++ [(p,K)])::T)))
    (old : Ceilings B (P.map (move w 1) ++ (move w 1 l ++ (q,H)::c)::R))
    (slots : Sealed A (forest (P ++ (l ++ [(p,K)])::T)))
    (endcap : Ceilings (A ++ P) ((l ++ [(p,K)])::T)) :
    Ceilings A (P ++ (l ++ [(p,K)])::T) := by
  induction P generalizing A B with
  | nil => simpa using endcap
  | cons a P ih =>
    have r := remove_pre (B := [a]) (P := P) f
    obtain ⟨u,t⟩ := ceilings_cons.mp old
    obtain ⟨s,_,ss⟩ := seal_cons.mp slots
    refine ceilings_cons.mpr ⟨?_,ih (g.append [a]) r t ss (by simpa using endcap)⟩
    cases P with
    | nil =>
      intro active i m b e
      obtain rfl := Option.some.inj e
      apply last_first k r _ (reply_slots active s m)
      have pub : Public (B ++ [move w 1 a]) B.length := by
        simpa [Active] using (g.active [] a).mp (by simpa [Active] using active)
      have mk : mark (priceRow B.length (move w 1 a)) = some i := by
        have eq := moved_inner 1 g.start a
        unfold PhysBT.row at eq
        rw [g.len,eq,moved_mark];exact m
      have eq := u pub i mk _ rfl
      rw [g.len,full_move g.start] at eq
      exact eq
    | cons v P =>
      apply (upper_move g).mp
      intro pub i m b e
      obtain rfl := Option.some.inj e
      exact u pub i m _ rfl

theorem project_ceilings (g : Gap w 1 A B) (v : Formed V) (cl : Closes A (project w V) G)
    (slots : Sealed A G) (old : Ceilings B V.cols) : Ceilings A G.cols := by
  by_cases empty : G = Tree.empty
  · rw [empty];simp [Tree.empty,Tree.cols,Ceilings]
  obtain ⟨P,l,p,J,q,H,c,R,rfl,k,f⟩ := last_origin v (.inr cl) empty
  obtain ⟨K,_,_,fin⟩ := finish_split f
  obtain ⟨T,rfl,tail⟩ := fin.split
  apply lift_last g k f old slots
  rcases tail with rfl|rfl
  · rw [ceilings_cons];simp [Ceilings,Upper]
  simpa only [List.length_append] using level_ceilings (A ++ P) (l ++ [(p,K)])

end R5Z.HistLocal

import R5ZHistoryInsert
/-! 回到未缩号的高段和实际给费根。首列、查询、旧号和高段均用同一个间距。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w d p z i : ℕ} {A B P R T U S : Stack} {a b c : Column} {s Q : List Key}
    {D H F V G J : Forest}

theorem reply_earlier (e : Earlier x b) (h : Early x s) : Earlier (x+1) (headColumn x (x+1) b s) := by
  intro v m
  have t : (v.1,relKey (x+1) v.2) ∈ priceRow (x+1) (headColumn x (x+1) b s) :=
    List.mem_map.mpr ⟨v,m,rfl⟩
  rw [head_relative (by omega) _ h,reply] at t
  rcases List.mem_append.mp t with t|t
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp t
    have r : x = v.1 := congrArg Prod.fst eq
    omega
  exact Nat.lt_succ_of_lt (old_tail e s _ t)

theorem crown_shift (e : Earlier x b) (h : Early x s) (P : Stack) :
    move (x+1) P.length (headColumn x (x+1) b s) = crown x b s P := by
  have t := moved_inner P.length le_rfl (headColumn x (x+1) b s) (w := x+1)
  rw [moved_old _ le_rfl (reply_earlier e h)] at t
  apply (price_eq (x+1+P.length) _ _).mp
  unfold PhysBT.row at t
  rw [t,crown,head_relative (by omega) _ h,head_relative (by omega) _ h]

def installed (A : Stack) (b : Column) (s : List Key) (P : Stack) := A ++ [b] ++ P ++ [crown A.length b s P]

theorem push_space (e : Earlier A.length b) (h : Early A.length s) (P U : Stack) :
    insert (A ++ [b]) P ([headColumn A.length (A.length+1) b s] ++ U) =
    installed A b s P ++ U.map (move (A.length+1) P.length) := by
  rw [insert,List.length_append,List.length_singleton,List.map_append,List.map_singleton,crown_shift e h,
    installed];simp only [List.append_assoc]

theorem space_size (A : Stack) (b : Column) (s : List Key) (P : Stack) :
    (installed A b s P).length = (receive A b s).length+P.length := by
  simp [installed,receive];omega

theorem push_exit (a : Sound (A ++ [b])) (h : Early A.length s) (P : Stack)
    (e : Exit (receive A b s ++ U) c i x) :
    Exit (installed A b s P ++ U.map (move (A.length+1) P.length)) (move (A.length+1) P.length c) i
      (shiftVal (A.length+1) P.length x) := by
  rw [receive,List.append_assoc] at e
  have f := insert_exit a P e
  have k := a A.length (by simp)
  rw [read_prefix (List.prefix_refl _)] at k
  rw [push_space k h,
    List.length_append,List.length_singleton] at f
  exact f

theorem strip_space {L : Log} (a : Sound (A ++ [b])) (h : Early A.length s) (le : x ≤ A.length)
    (early : ∀ e ∈ L, Early x e.1) (old : PhysBT.Bound x D L
      (installed A b s P ++ U.map (move (A.length+1) P.length)) (move (A.length+1) P.length c) i
      (shift (A.length+1) P.length F)) : PhysBT.Bound x D L (receive A b s ++ U) c i F := by
  have k := a A.length (by simp)
  rw [read_prefix (List.prefix_refl _)] at k
  rw [receive,List.append_assoc]
  apply strip_insert (P := P) (by simp;omega) early
  rw [push_space k h,List.length_append,List.length_singleton]
  exact old

theorem strip_own (p : Place (installed A b s P).length (shift (A.length+1) P.length V)
    (U.map (move (A.length+1) P.length)) (move (A.length+1) P.length c) (shift (A.length+1) P.length F))
    (sub : (shift (A.length+1) P.length V).cols <+: H.cols)
    (k : shift (A.length+1) P.length F ≤ shift (A.length+1+P.length)
      ((installed A b s P ++ U.map (move (A.length+1) P.length)).length-(A.length+1+P.length)) H) :
    F ≤ shift (A.length+1) ((receive A b s ++ U).length-(A.length+1)) V := by
  obtain ⟨W,t⟩ := sub
  obtain ⟨_,_,v⟩ := p
  cases H with
  | node R =>
    change _ ++ W = R at t
    subst R
    have y := trim_low W v.short.le _ _ k
    have l : (installed A b s P ++ U.map (move (A.length+1) P.length)).length - (A.length+1+P.length) =
      (receive A b s ++ U).length-(A.length+1) := by
      rw [List.length_append,space_size,List.length_map,List.length_append];omega
    have u (x d n : ℕ) (V : Forest) : shift (x+d) n (shift x d V) = shift x d (shift x n V) := by
      unfold shift;rw [treeMap_map,treeMap_map];congr 1;funext t
      simp only [Function.comp_apply,shiftVal];split_ifs <;> omega
    rw [l,u] at y;exact le_of_not_gt fun g => y.not_gt ((shift_lt_shift _ _).mpr g)

end R5Z.History

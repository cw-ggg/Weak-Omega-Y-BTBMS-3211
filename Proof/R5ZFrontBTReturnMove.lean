import R5ZFrontBTReturnExit
import R5ZHistRunCrown

/-! 对实际紧凑码，截短、插号、上取、末裸降号与复补的出口定理。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT
open R5Z.History (Hit close_prefix Strips Insertion Peels restore_branch nudged)
open R5Z.PhysBT (Closes forest Sealed)
variable {F H X Y Z U V : Forest} {n w z b : ℕ} {A T : R5Z.PhysBT.Stack} {s : List Key}

theorem nested (x : Before X Z) (y : Before Y Z) (l : X ≤ Y) : Before X Y := by
  rcases List.prefix_or_prefix_of_prefix x y with h|h
  · exact h
  rw [l.antisymm (Before.le h)];exact List.prefix_refl _

theorem top_before (X : Forest) : Before (top X) X := Before.columns (List.takeWhile_prefix _)

theorem Before.top (h : Before X Y) : Before (top X) (top Y) :=
  nested ((top_before X).trans h) (top_before Y) (top_mono h.le)

theorem remove_before (n : ℕ) (F : Forest) : Before (removeBase n F) (F.map (· - n)) := by
  rw [Before,word_remove,gword_map,shrink];exact (List.take_prefix _ _).map _

theorem Before.cut (h : Before X Y) (n : ℕ) : Before (cutBody n X) (cutBody n Y) := by
  have v : Before (X.map (· - n)) (Y.map (· - n)) := by
    rw [Before,gword_map,gword_map];exact List.IsPrefix.map _ h
  exact (nested ((remove_before n X).trans v) (remove_before n Y)
    (remove_le.mpr (h.le.trans (remove_le.mp le_rfl)))).top

theorem clip_before (F : Forest) (k : ℕ) : Before (safePrefix F k) F := by
  rw [Before,gword_eq_map_word,word_safePrefix,List.map_take,← gword_eq_map_word]
  exact List.take_prefix _ _

theorem insert (h : w ≤ n) (d : ℕ) (F : Forest) : cutBody (n+d) (shift w d F) = cutBody n F := by
  have g (Y : Forest) : removeBase (n+d) (shift w d F) ≤ Y ↔ removeBase n F ≤ Y := by
    have j := gap_comp (x:=0) (z:=n) d (Nat.zero_le _) h Y
    rw [Nat.sub_zero,Nat.sub_zero] at j
    rw [remove_le,remove_le,←j,←not_lt,shift_lt_shift,not_lt]
  exact congrArg top ((g _).mpr le_rfl |>.antisymm ((g _).mp le_rfl))

theorem project_eq (h : w ≤ n) (F : Forest) : cutBody n (project w F) = cutBody (n+1) F := by
  have g (Y : Forest) : removeBase n (project w F) ≤ Y ↔ removeBase (n+1) F ≤ Y := by
    have j := gap_comp (x:=0) (z:=n) 1 (Nat.zero_le _) h Y
    rw [Nat.sub_zero,Nat.sub_zero] at j
    rw [remove_le,remove_le,project_le,j]
  exact congrArg top ((g _).mpr le_rfl |>.antisymm ((g _).mp le_rfl))

theorem saturated (h : w < n) {a : Atom} (p : R5Z.BT.parent a = ↑w) (L T : List Atom) :
    shrink n (L ++ a::T) = shrink n (L ++ [a]) := by
  have g : old n a = true := decide_eq_true (by rw [p];exact ⟨WithBot.coe_ne_bot,WithBot.coe_lt_coe.mpr h⟩)
  induction L with
  | nil => simp [shrink,spanBefore,g]
  | cons b L ih =>
    have eq (b : Atom) (v : List Atom) : spanBefore n (b::v) =
        if old n b then 1 else spanBefore n v + 1 := rfl
    unfold shrink at ih ⊢
    simp only [List.cons_append,eq];split <;> simp [ih]

theorem hit_close (h : w < n) (k : Hit w F H) (cl : Closes A H Y) :
    cutBody n Y = cutBody (n+1) F := by
  rw [←project_eq h.le,k.project]
  obtain ⟨L,a,_,p,e,_⟩ := k.layout 0
  obtain ⟨T,b⟩ := close_prefix cl 0
  change gword H = _ at e
  change gword H ++ T = gword Y at b
  apply congrArg top;apply gword_injective
  rw [word_remove,word_remove,←b,e,List.append_assoc,List.singleton_append,saturated h p]

theorem nudge_close (h : w ≤ n) (k : Nudge w s z (shift w 1 F) U) (cl : Closes A U V) :
    cutBody (n+1) V = cutBody n F := by rw [←project_eq h,nudged k cl]

theorem peel_before (a : Peels A F H) (e : Sealed A F) : Before H F := close_prefix (a.close e) 0

theorem forward (h : w ≤ n) (a : Insertion w A T) (p : Peels A F H)
    (u : Drops w s T.length (shift w 1 H) U) (c : Closes T U V) (e : Sealed A F) :
    Before (cutBody (n+1) V) (cutBody n F) := by
  rcases restore_branch a p u c e with ⟨g,_⟩|⟨_,rfl⟩
  · rw [nudge_close h g c];exact (peel_before p e).cut n
  rw [insert h];exact List.prefix_refl _

theorem hit_append (h : w < n) (k : Hit w F H) (b : Before H Y) :
    cutBody n Y = cutBody (n+1) F := by
  rw [←project_eq h.le,k.project]
  obtain ⟨L,a,_,p,e,_⟩ := k.layout 0
  obtain ⟨T,b⟩ := b
  change gword H = _ at e
  apply congrArg top;apply gword_injective
  rw [word_remove,word_remove,←b,e,List.append_assoc,List.singleton_append,saturated h p]

/-- 上取触及外号后，不论补写多少列，连回旧后缀仍不改变出口。 -/
theorem write_hit {b : Column} {t : R5Z.HistRun.Patch}
    (r : R5Z.HistRun.Write A b t) (h : A.length < n) (k : Hit A.length t.read H) :
    Before (cutBody n (t.result A.length))
      (cutBody (n+1+t.kept.length) (R5Z.PhysBT.body (R5Z.HistRun.anchor A.length t) t.rest)) := by
  have g := r.close
  rw [k.project] at g
  have p : Before H (t.result A.length) :=
    Before.trans (close_prefix g 0) (Before.columns (t.starts _))
  rw [hit_append h k p,←insert (w:=A.length+1) (n:=n+1) (by omega) t.kept.length t.read]
  exact (Before.columns (R5Z.HistRun.read_prefix_body r)).cut _
end R5ZFrontBTReturn

import R5ZStableProtectBTSlots
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

/-- 同层正向已经装入附件的列，正是逆向暂存前的来列。二者的旧栈只要求
    公用路径相同，且本层内已见父列相同。 -/
theorem staged {n : ℕ} (can : CanLow n A R) (post : LowPost A R T)
    (slots : Agree A B) (localRows : A.drop n = B.drop n) (limit : n ≤ A.length) : LowPre B T R := by
  induction can generalizing B T with
  | nil => cases post;exact .nil
  | @cons n A R b _ _ test ih tail =>
    cases post with
    | @cons _ _ T U _ c names each rest act =>
      have matchRow : LiftSlots (A ++ [b]) b c := ⟨names,each⟩
      obtain ⟨pa,valid⟩ := test _ matchRow
      have agree : Agree (A ++ [b]) (B ++ [c]) := slots.snoc (matchRow.send A.length [])
      refine .cons ?_ names.symm ?_ (tail c matchRow rest (slots.append [c]) ?_ (by simp;omega))
      · rcases act with ⟨off,rfl⟩|⟨v,openGate,w⟩
        · exact .inl ⟨fun ⟨v,h⟩ => off ⟨v,(local_flag slots localRows pa).mpr h⟩,rfl⟩
        obtain ⟨fit,_,cap⟩ := valid T rest v openGate
        right;refine ⟨v,(local_flag slots localRows pa).mp openGate,?_⟩
        rw [← slots.size];exact wrap_back fit cap w
      · intro i p H K h g
        apply ih (p,H) (List.mem_of_getElem? g) (each _ _ _ _ g h) agree
        · simp [slots.size]
        simp
      rw [List.drop_append_of_le_length limit,List.drop_append_of_le_length (limit.trans_eq slots.size),localRows]

theorem low_round {n : ℕ} (h : CanLow n A R) (l : n ≤ A.length) :
    ∃! T, LowPost A R T ∧ ∀ U, LowPre A T U ↔ U = R := by
  obtain ⟨T,f⟩ := h.total
  have b := staged h f (.refl A) rfl l
  exact ⟨T,⟨f,fun _ => ⟨fun q => low_pre_unique q b,by rintro rfl;exact b⟩⟩,fun _ r => low_post_unique r.1 f⟩
end R5ZStableProtectBT

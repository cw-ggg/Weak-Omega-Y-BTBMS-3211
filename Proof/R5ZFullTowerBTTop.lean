import R5ZFullTowerBTShift
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZFullTowerBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5ZStableBT R5ZStableCrownBT
open R5ZFullPairRank (pair row endSlot target headB)
open R5ZFullBTPair (D I pure_key last_key d_pos d_deg is_pure smaller)
variable {q m n k i : ℕ} {A B T : Stack} {b c : Column} {s : List Key}

/-- 正向先处理当前根，再访改写后的下一根。 -/
inductive Rise : ℕ → Column → Stack → Stack → Prop where
  | stop {q b R} : Push q b R [] → Rise q b R []
  | next {q b R T U c} : Push q b R (c::T) → Rise (q+1) c T U → Rise q b R (c::U)

/-- 逆向先还原高子，再重算当前根的纯口。 -/
inductive Fall : ℕ → Column → Stack → Stack → Prop where
  | stop {q b R} : Pop q b [] R → Fall q b [] R
  | next {q b R T U c} : Fall (q+1) c U T → Pop q b (c::T) R → Fall q b (c::U) R

theorem rise_unique (a : Rise q b T A) (d : Rise q b T B) : A = B := by
  induction a generalizing B with
  | stop p =>
    cases d with
    | stop => rfl
    | next t _ => cases push_unique p t
  | next p _ ih =>
    cases d with
    | stop t => cases push_unique p t
    | next t y =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj (push_unique p t)
      rw [ih y]

theorem fall_unique (a : Fall q b T A) (d : Fall q b T B) : A = B := by
  induction a generalizing B with
  | stop p => cases d with | stop t => exact pop_unique p t
  | next _ p ih =>
    cases d with
    | next t y => rw [ih t] at p;exact pop_unique p y

theorem terminal (q k : ℕ) : Rise (q+1) (row q k true) [] [] ∧ Fall (q+1) (row q k true) [] [] := by
  have e : pureTop (q+1) (row q k true) (forest []) = none := by
    simp [pureTop,end_mark,Tree.cols]
  exact ⟨.stop ⟨end_mark _ _,by rw [e]⟩,.stop ⟨end_mark _ _,by rw [e]⟩⟩

theorem tops (h : q + m = k+1) : Rise q (base q) [row q k true] (rows q m) ∧
    Fall q (base q) (rows q m) [row q k true] := by
  induction m generalizing q with
  | zero =>
    rw [Nat.add_zero] at h;subst q
    rw [rows_zero,Nat.add_sub_cancel]
    exact ⟨.next ⟨base_mark _,by rw [last_gate]⟩ (terminal _ _).1,
      .next (terminal _ _).2 ⟨base_mark _,by rw [last_gate]⟩⟩
  | succ m ih =>
    obtain ⟨f,r⟩ := ih (q:=q+1) (by omega)
    exact ⟨.next (push_step (by omega)) f,.next r (pop_step (by omega))⟩

theorem rows_len (q m : ℕ) : (rows q m).length = m+1 := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih => rw [rows_succ,List.length_cons,ih]

theorem rows_start (q m : ℕ) : ∃ r t, rows q m = (R5ZFullPairRank.pair q :: r) :: t := by
  cases m with
  | zero => rw [rows_zero,R5ZFullPairRank.row,List.replicate_succ];exact ⟨_,_,rfl⟩
  | succ => rw [rows_succ,cap,List.replicate_succ];exact ⟨_,_,rfl⟩

theorem rows_body (q m : ℕ) : PhysBT.body q (rows q m) = forest (rows q m) := by
  have u : ∀ z, z ≤ q → ∀ c ∈ rows q m, PhysBT.below z c = true := by
    induction m generalizing q with
    | zero =>
      intro z l c e;rw [List.mem_singleton.mp e,R5ZFullPairRank.row,List.replicate_succ]
      exact decide_eq_true l
    | succ m ih =>
      intro z l c e;rw [rows_succ] at e;rcases List.mem_cons.mp e with rfl|e
      · rw [cap,List.replicate_succ];exact decide_eq_true l
      exact ih _ _ (by omega : z ≤ q+1) _ e
  have p := List.takeWhile_append_of_pos (u q le_rfl) (l₂:=[])
  simp at p
  rw [PhysBT.body,p]
end R5ZFullTowerBT

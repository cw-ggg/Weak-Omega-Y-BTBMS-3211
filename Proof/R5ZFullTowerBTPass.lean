import R5ZFullTowerBTLow
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZFullTowerBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5ZStableBT R5ZStableCrownBT
open R5ZFullPairRank (pair row endSlot target headB)
open R5ZFullBTPair (D I pure_key last_key d_pos d_deg is_pure smaller)
variable {q m n k i : ℕ} {A B T : Stack} {b c : Column} {s : List Key}

/-- 降序正遍逐键保护，升序逆遍实际执行并核对任意冻结询问。 -/
structure Stay (A : Stack) (b : Column) (F : Forest) : Prop where
  cover : ∀ s ∈ menu A.length F, Allowed A.length b F s → ∃ g : Protect.Port,
    g.x = A.length ∧ g.s = s ∧
    Protect.Protected g (A ++ [b]) (forest (top A.length s F.cols)) (forest (top A.length s F.cols))
  ticks : GuardSkip A b F
  run : execute A b F = some []
  history_eq : ∀ U, execute A b F = some U →
    Schedule A b F (log A.length U) (finalBody A.length F U) ∧
    finalBody A.length F U = F ∧ ∀ Q, history F (log A.length U) Q = F

theorem stay {F : Forest} (h : GuardSkip A b F) : Stay A b F := by
  refine ⟨?_,h,h.run,?_⟩
  · intro s j a
    have m : s ∈ candidates A.length F := by
      unfold menu at j;split at j
      · exact j
      contradiction
    obtain ⟨g,x,f⟩ := HistStart.port_exists (candidate_ok m)
    exact ⟨g,x,f,h.cover j a g⟩
  intro U v;obtain rfl := Option.some.inj (v.symm.trans h.run)
  exact ⟨.nil,rfl,fun _ => rfl⟩

/-- 保留访问时传入的完整栈，包含逆低接用来读父的未暂存行。 -/
inductive Visits : Stack → Stack → Prop where
  | nil {A : Stack} : Visits A []
  | cons {A T : Stack} {b : Column} : Public (A ++ [b]) A.length → (∀ e ∈ b, Quiet (A ++ [b]) e.2.cols) →
      Stay A b (PhysBT.body A.length T) → LowIdle A b T → Visits (A ++ [b]) T → Visits A (b::T)

theorem visit_end (x : A.length = k+1) (p : Public (A ++ [base (k+1)]) (k+1)) :
    Visits (A ++ [base (k+1)]) [row (k+1) k true] := by
  have l : (A ++ [base (k+1)]).length = k+2 := by simp [x]
  refine .cons ?_ (quiet_end _ _ _) (stay (guard_end _ _)) ?_ .nil
  · rw [l];apply public_next x p (r:=List.replicate k (R5ZFullPairRank.pair (k+1)) ++ [endSlot (k+1) true]);rfl
  right;rw [l,last_parent x,low_end];exact ⟨rfl,rfl,rfl⟩

theorem visit_rows (x : A.length = q) (l : q+m = k+1) (p : Public (A ++ [base q]) q) :
    Visits A (base q :: rows q m) := by
  induction m generalizing q A with
  | zero =>
    rw [Nat.add_zero] at l
    rw [l] at p x ⊢
    refine .cons (by rw [x];exact p) ?_ (stay ?_) ?_ (visit_end x p)
    · intro e h;rw [(List.mem_replicate.mp h).2];exact quiet_pair _ _
    · rw [x];exact guard_rows x (k:=k) (m:=0) rfl
    left;rw [x];exact low_cap _ _
  | succ m ih =>
    refine .cons (by rw [x];exact p) ?_ (stay ?_) ?_ ?_
    · intro e h;rw [(List.mem_replicate.mp h).2];exact quiet_pair _ _
    · rw [x];exact guard_rows x l
    · left;rw [x];cases q with
      | zero => rfl
      | succ q => exact low_cap _ _
    rw [rows_succ,←base_next]
    apply ih (by simp [x]) (by omega)
    apply public_next x p (r:=List.replicate q (R5ZFullPairRank.pair q));rfl

theorem visit (k : ℕ) : Visits [] (table k).cols :=
  visit_rows (q:=0) (m:=k+1) (k:=k) rfl (by omega) .stop

/-- 整个高段被提升且保护、低接均不写入的实际分支。 -/
def Inflate (E J : Forest) := E.cols.head? = some [] ∧ J.cols.head? = some [] ∧
  Rise 0 [] E.cols.tail J.cols.tail ∧ Visits [] J.cols

def Deflate (J E : Forest) := J.cols.head? = some [] ∧ E.cols.head? = some [] ∧
  Visits [] J.cols ∧ Fall 0 [] J.cols.tail E.cols.tail

theorem passes (k : ℕ) : Inflate (target k true) (table k) ∧ Deflate (table k) (target k true) := by
  obtain ⟨a,b⟩ := tops (q:=0) (m:=k+1) (k:=k) (by omega)
  exact ⟨⟨rfl,rfl,a,visit k⟩,rfl,rfl,visit k,b⟩

theorem roots {E J : Forest} (a : E.cols.head? = some []) (b : J.cols.head? = some [])
    (h : E.cols.tail = J.cols.tail) : E = J := by
  obtain ⟨R,r⟩ := List.head?_eq_some_iff.mp a
  obtain ⟨T,t⟩ := List.head?_eq_some_iff.mp b
  rw [r,t,List.tail_cons,List.tail_cons] at h
  apply cols_inj;rw [r,t,h]

theorem inflate_iff (k : ℕ) (J : Forest) : Inflate (target k true) J ↔ J = table k := by
  have a := (passes k).1
  exact ⟨fun h => roots h.2.1 a.2.1 (rise_unique h.2.2.1 a.2.2.1),by rintro rfl;exact a⟩

theorem deflate_iff (k : ℕ) (E : Forest) : Deflate (table k) E ↔ E = target k true := by
  have a := (passes k).2
  exact ⟨fun h => roots h.2.1 a.2.1 (fall_unique h.2.2.2 a.2.2.2),by rintro rfl;exact a⟩

theorem decoded (k : ℕ) : decodeHead (headB k true) = target k true := by
  rw [← R5ZFullPairRank.encoded];exact decode_encode rfl

theorem native_passes (k : ℕ) :
    R5ZZoneBTRun.RealHead (headB k true) ∧ R5ZStableBT.stable (headB k true) = true ∧
    (∀ J, Inflate (decodeHead (headB k true)) J ↔ J = table k) ∧
    (∀ E, Deflate (table k) E ↔ E = decodeHead (headB k true)) := by
  rw [decoded];exact ⟨R5ZFullPairRank.realB _ _,R5ZFullPairRank.stableB _ _,inflate_iff _,deflate_iff _⟩
end R5ZFullTowerBT

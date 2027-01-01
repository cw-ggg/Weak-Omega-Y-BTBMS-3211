import R5ZStableProtectBTSite
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

/-- 保护遍同层先序、后序分开定义。每列附件按同一规则递入，当前分支要求原样返回。 -/
inductive Pre (r : Step) : Stack → Stack → Stack → Prop where
  | nil {A : Stack} : Pre r A [] []
  | cons {A R T U : Stack} {b : Column} : r A b R T →
      (∀ e ∈ b, Pre r (A ++ [b]) e.2.cols e.2.cols) → Pre r (A ++ [b]) T U → Pre r A (b::R) (b::U)

inductive Post (r : Step) : Stack → Stack → Stack → Prop where
  | nil {A : Stack} : Post r A [] []
  | cons {A R T U : Stack} {b : Column} : (∀ e ∈ b, Post r (A ++ [b]) e.2.cols e.2.cols) →
      Post r (A ++ [b]) U T → r A b T R → Post r A (b::U) (b::R)

variable {r : Step}

theorem pre_unique (h : Single r) (a : Pre r A R T) (b : Pre r A R U) : T = U := by
  induction a generalizing U with
  | nil => cases b;rfl
  | cons f _ _ _ ih =>
    cases b with
    | cons k _ v => obtain rfl := h f k;rw [ih v]

theorem post_unique (h : Single r) (a : Post r A R T) (b : Post r A R U) : T = U := by
  induction a generalizing U with
  | nil => cases b;rfl
  | cons _ _ f _ ih =>
    cases b with
    | cons _ v k => obtain rfl := ih v;rw [h f k]

/-- 附件静止不必逐项给 Tick。在公用位查实际菜单为空。 -/
inductive NoKeys : Stack → Stack → Prop where
  | nil {A : Stack} : NoKeys A []
  | cons {A T : Stack} {b : Column} : (Public (A ++ [b]) A.length → menu A.length (PhysBT.body A.length T) = []) →
      Legal (A.length+1) (forest T) → (∀ e ∈ b, NoKeys (A ++ [b]) e.2.cols) →
      NoKeys (A ++ [b]) T → NoKeys A (b::T)

theorem NoKeys.pass (h : NoKeys A R) : Pre ReadGuard A R R ∧ Post PutGuard A R R := by
  induction h with
  | nil => exact ⟨.nil,.nil⟩
  | @cons A T b skip fit _ _ ih tail =>
    have pair : ReadGuard A b T T ∧ PutGuard A b T T := by
      by_cases p : Public (A ++ [b]) A.length
      · obtain ⟨_,F,⟨e,_⟩,_⟩ := split_body fit
        exact ⟨.inr ⟨p,_,F,⟨[],by rw [execute,skip p];rfl,rfl⟩,e,e⟩,
          .inr ⟨p,PhysBT.body A.length T,F,by dsimp only;rw [skip p];rfl,e,e⟩⟩
      exact ⟨.inl ⟨p,rfl⟩,.inl ⟨p,rfl⟩⟩
    exact ⟨.cons pair.1 (fun _ m => (ih _ m).1) tail.1,.cons (fun _ m => (ih _ m).2) tail.2 pair.2⟩

/-- 同层前缀只在真正访问处约束门，不要求预先列出成功轨迹。 -/
def GuardTests (A R : Stack) := ∀ B c T, ScanTo A R B (c::T) →
  (∀ e ∈ c, NoKeys (B ++ [c]) e.2.cols) ∧
    (Public (B ++ [c]) B.length → VisitCheck B c (PhysBT.body B.length T))

def Bounded (A R : Stack) := ∃ n : ℕ, ∀ B T, ScanTo A R B T → B.length ≤ n

theorem complete_guard (first : RowsOK A (forest R)) (tests : GuardTests A R) (fin : Bounded A R) :
    ∃! T, Pre ReadGuard A R T ∧ Post PutGuard A T R := by
  obtain ⟨n,f⟩ := fin
  suffices ∀ k B T, ScanTo A R B T → n < B.length+k → ∃ U, Pre ReadGuard B T U ∧ Post PutGuard B U T by
    obtain ⟨T,g,h⟩ := this (n+1) _ _ .start (by omega)
    exact ⟨_,⟨g,h⟩,fun _ v => pre_unique (r:=ReadGuard) read_single v.1 g⟩
  intro k
  induction k with
  | zero => intro B T tr lt;exact (lt.not_ge (f _ _ tr)).elim
  | succ k ih =>
    rintro B (_|⟨c,T⟩) tr lt
    · exact ⟨_,.nil,.nil⟩
    obtain ⟨slot,test⟩ := tests _ _ _ tr
    obtain ⟨V,⟨e,fwd,step⟩,_⟩ := next_guard first tr test
    obtain ⟨U,a,b⟩ := ih _ _ step (by simp;omega)
    exact ⟨_,.cons e (fun _ m => (slot _ m).pass.1) a,.cons (fun _ m => (slot _ m).pass.2) b fwd⟩

/-- 对任何实写日志的结果，在同一初表下检查新段长度。 -/
def Short (A R : Stack) := ∀ B c T, ScanTo A R B (c::T) → Public (B ++ [c]) B.length →
  ∀ L, execute B c (PhysBT.body B.length T) = some L → ∀ t ∈ L, t.new.cols.length ≤ (t.cut B.length c).length

theorem shrink (e : exec A b M D = some L) (h : ∀ t ∈ L, t.new.cols.length ≤ (t.cut A.length b).length) :
    (finalBody A.length D L).cols.length ≤ D.cols.length := by
  induction M generalizing D L with
  | nil => obtain rfl := Option.some.inj e;exact le_rfl
  | cons s M ih =>
    rcases exec_cons e with ⟨_,g⟩|⟨t,T,rfl,q,g⟩
    · exact ih g h
    obtain ⟨rfl,_,w⟩ := tick_write q
    refine (ih g (fun _ m => h _ (List.mem_cons_of_mem _ m))).trans ?_
    rw [w.tail,Patch.result,Tree.cols,List.length_append,List.length_append,
      PhysBT.shift_cols,PhysBT.shift_cols,List.length_map,List.length_map]
    exact Nat.add_le_add_right (h _ List.mem_cons_self) _

theorem short_finite (h : Short A R) : Bounded A R := by
  have len : ∀ B T, ScanTo A R B T → B.length + T.length ≤ A.length + R.length := by
    intro B T tr
    induction tr with
    | start => exact le_rfl
    | pass _ _ ih => simp only [List.length_append,List.length_nil,List.length_cons] at *;omega
    | @apply B T c L F tr pub e lay ih =>
      have k := shrink e (h _ _ _ tr pub _ e)
      have y := congrArg List.length lay
      simp only [List.length_append,PhysBT.shift_cols,List.length_map,List.length_nil,List.length_cons] at y ih ⊢
      omega
  exact ⟨A.length+R.length,fun _ _ tr => (Nat.le_add_right _ _).trans (len _ _ tr)⟩
end R5ZStableProtectBT

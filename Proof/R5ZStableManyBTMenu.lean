import R5ZStableManyBTRedo
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

/-- 正向剩余的静态清单可比实际写入多出任意多个不动作键。 -/
def Listed (A : Stack) (b : Column) (D : Forest) (L : List Patch) (M : Menu) : Prop :=
  (∀ t ∈ L, t.fee ∈ M) ∧ ∀ s ∈ M, (∀ t ∈ L, t.fee ≠ s) → Idle A b s (history D (log A.length L) s)

inductive Reversible (A : Stack) (b : Column) : Forest → List Patch → Prop where
  | nil {D : Forest} : Reversible A b D []
  | cons {t : Patch} {L : List Patch} : ApplyFee A b t.fee (t.result A.length) t.before →
      Reversible A b (t.result A.length) L → Reversible A b t.before (t::L)

theorem expand (rev : Reversible A b D L) (ord : L.Pairwise (fun t u => t.fee < u.fee))
    (asc : M.Pairwise (· < ·)) (all : Listed A b D L M) :
    Descend A b (finalBody A.length D L) M D := by
  induction M generalizing D L with
  | nil =>
    cases L with
    | nil => rfl
    | cons => exact (List.not_mem_nil (all.1 _ List.mem_cons_self)).elim
  | cons s M ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp asc
    by_cases off : ∀ t ∈ L, t.fee ≠ s
    · have sub : ∀ t ∈ L, t.fee ∈ M := fun _ m => (List.mem_cons.mp (all.1 _ m)).resolve_left (off _ m)
      have idle := all.2 _ List.mem_cons_self off
      rw [zero_after _ (by
        intro e m;obtain ⟨t,r,rfl⟩ := List.mem_map.mp m;exact first _ (sub t r))] at idle
      exact ⟨D,ih rev ord sorted ⟨sub,fun _ m => all.2 _ (List.mem_cons_of_mem _ m)⟩,.inl ⟨idle,rfl⟩⟩
    cases rev with
    | nil => exact (off (by simp)).elim
    | @cons t L a r =>
      obtain ⟨min,tail⟩ := List.pairwise_cons.mp ord
      have eq : t.fee = s := by
        rcases List.mem_cons.mp (all.1 t List.mem_cons_self) with e|m
        · exact e
        apply False.elim;apply off
        intro u k
        rcases List.mem_cons.mp k with rfl|k
        · exact (first _ m).ne'
        exact ((first _ m).trans (min _ k)).ne'
      subst s
      refine ⟨_,ih (L:=L) (D:=t.result A.length) r tail sorted ⟨?_,?_⟩,a⟩
      · intro u m
        exact (List.mem_cons.mp (all.1 _ (List.mem_cons_of_mem _ m))).resolve_left (min _ m).ne'
      intro s m off
      have idle := all.2 s (List.mem_cons_of_mem _ m) (by
        intro u k;rcases List.mem_cons.mp k with rfl|k
        · exact (first _ m).ne
        exact off u k)
      rw [log,List.map_cons,history_take _ _ _ (first _ m).le] at idle
      exact idle

theorem to_reversible (e : exec A b M D = some L)
    (all : ∀ t ∈ L, ApplyFee A b t.fee (t.result A.length) t.before) : Reversible A b D L := by
  induction M generalizing D L with
  | nil => obtain rfl := Option.some.inj e;exact .nil
  | cons s M ih =>
    rcases exec_cons e with ⟨_,y⟩|⟨t,V,rfl,k,y⟩
    · exact ih y all
    obtain ⟨rfl,_,_⟩ := tick_write k
    exact .cons (all _ List.mem_cons_self) (ih y (fun _ m => all _ (List.mem_cons_of_mem _ m)))

def Faces (A : Stack) (b : Column) (t : Patch) : Prop :=
  (rest (priceRow A.length b) t.fee = [] → pureTop A.length b t.new ≠ some t.fee) ∧
  ((shift (A.length+1) t.kept.length t.trial).cols ≠ t.child A.length →
    (∃ F, t.read = shift A.length 1 F) ∨ t.trial ≤ t.read) ∧ Tie A.length b t

theorem rebuild (h : Host A b) (p : HistLocal.Physical A b D L) (e : execute A b D = some L)
    (face : ∀ t ∈ L, Faces A b t) (all : Listed A b D L (menu A.length (finalBody A.length D L))) :
    ∀ E, Descend A b (finalBody A.length D L) (menu A.length (finalBody A.length D L)) E ↔ E = D := by
  have rev : Reversible A b D L := by
    apply to_reversible e
    intro t m
    obtain ⟨w,o,n,y⟩ := p.finished.trace.each t m
    obtain ⟨_,_,after,low,_⟩ := p.each t m
    obtain ⟨pure,le,tie⟩ := face t m
    exact .inr ⟨y.fit.1,restore_write h w o n after low pure (fun miss =>
      (le miss).elim (plain_trial h w o) id) tie⟩
  have r := expand rev (strict_log p.finished.trace) (menu_order _ _) all
  exact fun _ => ⟨fun v => descend_unique v r,by rintro rfl;exact r⟩
end R5ZStableManyBT

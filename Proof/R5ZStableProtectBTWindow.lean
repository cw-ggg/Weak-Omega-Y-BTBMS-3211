import R5ZStableProtectBTPure
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

/-- 只查原表及相邻两笔之间的空档。末表清单在整个降序过程中不重取。 -/
def Between (L : List Patch) (t : Patch) (s : List Key) :=
  t.fee < s ∧ ∀ u ∈ L, t.fee < u.fee → s < u.fee

theorem select_window (ord : L.Pairwise (fun t u => t.fee < u.fee))
    (off : ∀ t ∈ L, t.fee ≠ s) (x : ℕ) (D : Forest) :
    ((∀ t ∈ L, s < t.fee) ∧ history D (log x L) s = D) ∨
    ∃ t ∈ L, Between L t s ∧ history D (log x L) s = t.result x := by
  induction L generalizing D with
  | nil => exact .inl ⟨by simp,rfl⟩
  | cons t L ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp ord
    rcases lt_or_gt_of_ne (off _ List.mem_cons_self) with l|l
    · rw [log,List.map_cons,history_take _ _ _ l.le]
      rcases ih b (fun _ m => off _ (List.mem_cons_of_mem _ m)) (t.result x) with ⟨f,e⟩|⟨u,m,⟨v,y⟩,e⟩
      · right;refine ⟨_,List.mem_cons_self,⟨l,?_⟩,e⟩
        intro u m k;exact f _ ((List.mem_cons.mp m).resolve_left (fun g => k.ne (congrArg Patch.fee g.symm)))
      right;refine ⟨_,List.mem_cons_of_mem _ m,⟨v,?_⟩,e⟩
      intro w r k;exact y _ ((List.mem_cons.mp r).resolve_left (fun g => (a _ m).not_gt (g ▸ k))) k
    have all : ∀ u ∈ t::L, s < u.fee := by
      intro u m;rcases List.mem_cons.mp m with rfl|m
      · exact l
      exact l.trans (a _ m)
    exact .inl ⟨all,zero_after _ (by intro e m;obtain ⟨u,r,rfl⟩ := List.mem_map.mp m;exact all _ r)⟩

theorem top_more (lo : Low x t) (lt : t.fee < s) :
    top x s (t.result x).cols = top x s t.new.cols := by
  let P := top x s (t.result x).cols
  have sub : P <+: (t.result x).cols := (read_high _ _ _ _).1
  have in_new : P <+: t.new.cols := by
    rcases List.prefix_or_prefix_of_prefix sub (t.starts x) with y|⟨T,u⟩
    · exact y
    cases T with
    | nil => rw [List.append_nil] at u;rw [u]
    | cons c T =>
      obtain ⟨U,e⟩ := sub
      have sc : Scanned x s P := scanned _ _ _
      exact (lo c (T ++ U) (by rw [← e,← u,List.append_assoc,List.cons_append])
        ((sc _ _ _ u.symm).imp_right (lt.trans ·))).elim
  exact (high_part (scanned _ _ _) in_new).eq_of_length_le
    (high_part (scanned _ _ _) ((show top x s t.new.cols <+: t.new.cols from (read_high _ _ _ _).1).trans (t.starts x))).length_le

def FixedIfOpen (A : Stack) (b : Column) (F : Forest) (s : List Key) : Prop :=
  Allowed A.length b F s → top A.length s F.cols ≠ [] →
  ∀ g : Protect.Port, g.x = A.length → g.s = s →
    Protect.Protected g (A ++ [b]) (forest (top A.length s F.cols)) (forest (top A.length s F.cols))

theorem fixed_idle (k : KeyOK A.length s) (v : FixedIfOpen A b D s) : Idle A b s D := by
  by_cases gate : Allowed A.length b D s
  · obtain ⟨g,x,y⟩ := port_exists k
    right;refine ⟨g,x,y,?_⟩
    by_cases z : top A.length s D.cols = []
    · rw [z];exact HistGrowth.empty_fixed _ _
    exact v gate z g x y
  exact .inl gate

theorem idle_more (w : Write A b t) (lo : Low A.length t) (lt : t.fee < s)
    (k : KeyOK A.length s) (fixed : FixedIfOpen A b t.new s) : Idle A b s (t.result A.length) := by
  have q := fixed_idle k fixed
  have a : (t.result A.length).cols.head? = t.new.cols.head? := List.head?_append_of_ne_nil _ w.present
  unfold Idle Allowed pureTop at q ⊢
  rw [a,top_more lo lt];exact q
end R5ZStableProtectBT

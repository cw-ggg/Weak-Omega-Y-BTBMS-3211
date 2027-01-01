import R5ZHistGrowthSource
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

open R5Z.HistStart.Bare

/-- §5.3 根 0 所需两支，固定时不动，整个底体都高且截空时重造一枚冠。
    第二支没有低棵，故没有压住或同胞移位。 -/
inductive Forward : List Key → Forest → Forest → Prop where
  | keep {s : List Key} {D : Forest} {g : Protect.Port} :
      Allowed 0 [] D s → g.x = 0 → g.s = s →
      Protect.Protected g [[]] (forest (top 0 s D.cols)) (forest (top 0 s D.cols)) → Forward s D D
  | add {s : List Key} {D V : Forest} {g : Protect.Port} :
      Allowed 0 [] D s → g.x = 0 → g.s = s → top 0 s D.cols = D.cols → D ≠ Tree.empty →
      Protect.Protected g [[]] D Tree.empty → Introduce [] [] s D V →
      Forward s D (forest (History.crown 0 [] s [] :: V.cols))

/-- 接受原升序清单，先对尾部递归，故物理次序为降序。 -/
inductive Descend (D : Forest) : Menu → Forest → Prop where
  | nil : Descend D [] D
  | step {s : List Key} {M : Menu} {G F : Forest} : Descend D M G → Forward s G F → Descend D (s::M) F

theorem down_step (u : Ladder 1 (n+1) R) (v : Ladder 0 (n+1) T) (non : R ≠ [])
    (sh : shift 0 1 (forest T) = forest R) : Forward (fee (n+3)) (forest T) (forest (bar 0 (n+3)::R)) := by
  have ne : forest T ≠ Tree.empty := by
    intro e;rw [e] at sh;exact non (Tree.node.inj sh.symm)
  have a : Allowed 0 [] (forest T) (fee (n+3)) := by
    cases v with
    | nil => exact (ne rfl).elim
    | step => exact ⟨(bare_gate n []).1,by rw [no_pure];simp⟩
  obtain ⟨g,x,s⟩ := port_exists (key_fee 0 n)
  rw [← bare_crown]
  apply Forward.add a x s v.all_high ne _ (v.trial u sh)
  change Closes [[]] (Protect.beta g _) _
  rw [v.stops g x s];exact .empty

variable {m : ℕ}

theorem Ladder.down (u : Ladder 0 n R) (ne : R ≠ []) (l : n+R.length=m+1) (ord : M.Pairwise (· < ·))
    (spec : ∀ s, s ∈ M ↔ ∃ i, n ≤ i ∧ i ≤ m ∧ s = fee (i+3)) :
    Descend (forest [bar 0 (m+3)]) M (forest R) := by
  have p := List.length_pos_iff.mpr ne
  induction M generalizing n R with
  | nil => exact (List.not_mem_nil ((spec _).mpr ⟨n,le_rfl,by omega,rfl⟩)).elim
  | cons s M ih =>
    obtain ⟨less,sorted⟩ := List.pairwise_cons.mp ord
    have f := (spec _).mpr ⟨n,le_rfl,by omega,rfl⟩
    obtain ⟨i,lo,_,rfl⟩ := (spec _).mp List.mem_cons_self
    have mon := strictMono_nat_of_lt_succ gt
    have eq := (List.mem_cons.mp f).resolve_right (fun h => (less _ h).not_ge (mon.monotone (by omega)))
    obtain rfl : n = i := by have := mon.injective eq;omega
    have rest : ∀ s, s ∈ M ↔ ∃ j, n+1 ≤ j ∧ j ≤ m ∧ s = fee (j+3) := by
      intro q;constructor
      · intro mem
        obtain ⟨j,_,hi,rfl⟩ := (spec _).mp (List.mem_cons_of_mem _ mem)
        have y := mon.lt_iff_lt.mp (less _ mem)
        exact ⟨_,by omega,hi,rfl⟩
      rintro ⟨j,b,c,rfl⟩
      exact (List.mem_cons.mp ((spec _).mpr ⟨j,by omega,c,rfl⟩)).resolve_left (mon (show n+3<j+3 by omega)).ne'
    cases u with
    | nil => contradiction
    | @step _ _ T z =>
      rw [List.length_cons] at l
      by_cases y : T = []
      · subst T;rw [List.length_nil] at l
        obtain rfl : n = m := by omega
        obtain rfl : M = [] := by
          by_contra h
          obtain ⟨q,t⟩ := List.exists_mem_of_ne_nil _ h
          obtain ⟨_,a,b,_⟩ := (rest _).mp t;omega
        obtain ⟨g,x,r⟩ := port_exists (key_fee 0 n)
        apply Descend.step .nil
        apply Forward.keep (bare_gate n []) x r
        have d := (Ladder.nil (x := 1) (n := n+1)).read
        rw [← d.first];exact empty_fixed _ _
      obtain ⟨U,v,b⟩ := adjacent z
      have w : U.length = T.length := by rw [← Tree.node.inj ((Phys.shift_cols 0 1 U).symm.trans b),List.length_map]
      have pos := List.length_pos_iff.mpr y
      have nu : 0 < U.length := by omega
      exact .step (ih v (List.length_pos_iff.mp nu) (by omega) sorted rest nu) (down_step z v y b)

end R5Z.HistGrowth

import R5ZHistEntryRun
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare
variable {m : ℕ} {L : List Patch}

theorem singleEmpty (v : Place z (forest [bar x 1]) B c F) : F = Tree.empty := by
  rcases v.cases' with ⟨T,y,rfl⟩|⟨P,a,T,p,H,U,y,m,u,_⟩
  · cases B with
    | nil => obtain rfl := (List.cons.inj y).2;rfl
    | cons => simp at y
  cases P with
  | nil =>
    obtain rfl := (List.cons.inj y).1
    obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_replicate.mp m).2
    exact (empty_no_place u).elim
  | cons => simp at y

theorem Blocks.nonempty (h : Blocks 0 n (k+1) R) (v : Place 1 (forest R) B c F) (ne : F ≠ Tree.empty) :
    ∃ i T, i < k ∧ B.length=2*i+1 ∧ c = bar (2*i) (n+i+3) ∧ F = forest T ∧
      Blocks (2*i+2) (n+i+1) (k-i) T := by
  rcases v.cases' with ⟨T,y,rfl⟩|⟨P,a,T,p,H,U,y,m,u,_⟩
  · obtain ⟨i,l,⟨d,_,U,rfl,_⟩|⟨d,rfl,t⟩⟩ := h.slot y
    · exfalso;apply ne
      have low : PhysBT.below (1+B.length) (bar (0+2*i) (n+i+3)) = false := by
        exact decide_eq_false (by omega : ¬ 1+B.length ≤ 0+2*i)
      rw [PhysBT.body,List.takeWhile_cons,low];rfl
    rw [Nat.zero_add,show k+1-(i+1)=k-i by omega] at t
    rw [show 1+B.length=2*i+2 by omega,t.body] at ne ⊢
    have less : i < k := by
      by_contra! a
      rw [Nat.sub_eq_zero_of_le a,blocks_zero] at t;exact ne (by rw [t];rfl)
    exact ⟨i,T,less,d,by rw [Nat.zero_add],rfl,t⟩
  obtain ⟨i,_,⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩ := h.slot y
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    exact (ne (singleEmpty u)).elim
  obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_replicate.mp m).2
  exact (empty_no_place u).elim

/-- 有非空后体时得到等号。等号右边按该列实际末额查整本日志。 -/
theorem frozen (f : Full n k L) (tr : Trace [] [] D L) (h : Blocks 0 z (m+1) R)
    (lo : n ≤ z) (width : z+m = n+k) (v : Place 1 (forest R) B c F)
    (e : Exit ([[]] ++ B) c i 0) (ne : F ≠ Tree.empty) :
    F = shift 0 ([[]] ++ B).length (history D (log 0 L) (due (priceRow ([[]] ++ B).length c) i)) := by
  obtain ⟨j,T,l,d,rfl,rfl,u⟩ := h.nonempty v ne
  obtain ⟨t,m0,a,_,y,p⟩ := f.2.2 (z+j) (by omega) (by omega)
  have stamp : history D (log 0 L) t.fee = t.result 0 := tr.stamp m0
  rw [exit_fee e,← a,stamp,y,← HistRun.unpack t.new]
  rw [show n+k-(z+j)=m-j by omega] at p
  apply Eq.symm
  apply p.lift _ le_rfl
  rw [List.length_append,List.length_singleton,Nat.zero_add,show 1+B.length=2*j+2 by omega]
  exact u

theorem returns (f : Full n k L) (tr : Trace [] [] D L) (h : Blocks 0 z (m+1) R)
    (lo : n ≤ z) (width : z+m = n+k) : Returns [] [] D (log 0 L) (forest R) := by
  intro B c F i v e _ _
  by_cases ne : F = Tree.empty
  · rw [ne];exact empty_le_D3 _
  exact (frozen f tr h lo width v e ne).le

theorem eachReturn (f : Full n k L) (tr : Trace [] [] D L) :
    ∀ t ∈ L, Returns [] [] D (log 0 L) t.new := by
  intro t m
  obtain ⟨j,lo,hi,_,_,_,u⟩ := f.2.1 t m
  rw [show n+k-j=n+k-j-1+1 by omega] at u
  rw [← HistRun.unpack t.new]
  exact returns f tr u (by omega) (by omega)

theorem lastStamp (all : ∀ t ∈ L, t.fee ≤ s) : history D (log 0 L) s = finalBody 0 D L := by
  induction L generalizing D with
  | nil => rfl
  | cons t L ih =>
    rw [log,List.map_cons,history_take _ _ _ (all _ List.mem_cons_self)]
    exact ih (fun u m => all _ (List.mem_cons_of_mem _ m))

theorem lastBody (h : Blocks 0 n (k+1) R) (f : Full n k L) (tr : Trace [] [] (forest R) L) :
    finalBody 0 (forest R) L = forest [[(0,forest [bar 1 1])],bar 0 (n+k+3)] := by
  by_cases z : k=0
  · subst k
    rw [List.eq_nil_of_length_eq_zero f.1]
    exact congrArg forest (h.unique (blocks_step.mpr ⟨[],rfl,rfl⟩))
  obtain ⟨t,m,a,_,y,p⟩ := f.2.2 (n+k-1) (by omega) (by omega)
  have all : ∀ u ∈ L, u.fee ≤ t.fee := by
    intro u q
    obtain ⟨j,_,l,b,_⟩ := f.2.1 _ q
    rw [a,b];exact (strictMono_nat_of_lt_succ Bare.gt).monotone (by omega)
  have stamp : history (forest R) (log 0 L) t.fee = t.result 0 := tr.stamp m
  rw [← lastStamp all,stamp,y]
  rw [show n+k-(n+k-1)=1 by omega,show n+k-1+1=n+k by omega] at p
  exact cols_inj (p.unique (blocks_step.mpr ⟨[],rfl,rfl⟩))
end R5Z.HistEntry

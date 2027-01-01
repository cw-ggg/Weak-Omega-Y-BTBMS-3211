import R5ZHistGrowthMenu
set_option autoImplicit false
namespace R5Z.HistGrowth
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart
variable {w x z n k i p q : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {M : Menu}

open R5Z.HistStart.Bare

structure Complete (n m : ℕ) (L : List Patch) : Prop where
  count : L.length + n + 1 = m
  writes : ∀ t ∈ L, ∃ j, n ≤ j ∧ j+1 < m ∧ Record j m t
  covers : ∀ j, n ≤ j → j+1 < m → ∃ t ∈ L, Record j m t

theorem Ladder.tick (u : Ladder 0 n R) (more : 1 < R.length) :
    ∃ t, attempt [] [] (forest R) (fee (n+3)) = some (some t) ∧ Record n (n+R.length) t := by
  cases u with
  | nil => contradiction
  | @step _ _ T v =>
    have ne : T ≠ [] := by intro e;rw [e] at more;contradiction
    obtain ⟨U,g,z⟩ := adjacent v
    obtain ⟨t,w,c,f,r,e⟩ := v.write g ne z
    refine ⟨_,from_tick (.grow f c w) ?_,c,e.trans r.symm,by rw [r];exact g,?_⟩
    · rintro j h;obtain rfl := Option.some.inj h;rw [r];exact g.good.1
    rw [Phys.shift_cols] at z
    rw [r,Tree.cols,← Tree.node.inj z,List.length_cons,List.length_map];omega

theorem Ladder.run (u : Ladder 0 n R) (ne : R ≠ []) (ord : M.Pairwise (· < ·))
    (key : ∀ s ∈ M, KeyOK 0 s) (all : ∀ j, n ≤ j → j+1 < n+R.length → fee (j+3) ∈ M) :
    ∃ L, exec [] [] M (forest R) = some L ∧ Complete n (n+R.length) L := by
  have p := List.length_pos_iff.mpr ne
  induction M generalizing n R with
  | nil =>
    have k : R.length ≤ 1 := by by_contra! e;exact List.not_mem_nil (all n le_rfl (by omega))
    exact ⟨[],rfl,by constructor <;> simp <;> intros <;> omega⟩
  | cons s M ih =>
    obtain ⟨less,sorted⟩ := List.pairwise_cons.mp ord
    have kp := key s List.mem_cons_self
    have ks : ∀ q ∈ M, KeyOK 0 q := fun q m => key _ (List.mem_cons_of_mem _ m)
    by_cases act : s = fee (n+3) ∧ 1 < R.length
    · obtain ⟨rfl,more⟩ := act
      obtain ⟨t,eq,r⟩ := u.tick more
      have y := r.length
      have yt : 0 < t.new.cols.length := by omega
      have rest : ∀ j, n+1 ≤ j → j+1 < n+1+t.new.cols.length → fee (j+3) ∈ M := by
        intro j l b
        exact (List.mem_cons.mp (all j (by omega) (by omega))).resolve_left
          ((strictMono_nat_of_lt_succ gt) (show n+3 < j+3 by omega)).ne'
      obtain ⟨L,h,k⟩ := ih r.shape (List.length_pos_iff.mp yt) sorted ks rest yt
      rw [unpack] at h
      rw [y] at k
      refine ⟨t::L,by simp [exec_step,eq,r.next,h],?_⟩
      refine ⟨by rw [List.length_cons];have := k.count;omega,?_,?_⟩
      · intro a m;rcases List.mem_cons.mp m with rfl|m
        · exact ⟨n,le_rfl,by omega,r⟩
        obtain ⟨j,l,b,g⟩ := k.writes _ m
        exact ⟨_,by omega,b,g⟩
      intro j l b
      rcases l.eq_or_lt with rfl|l
      · exact ⟨_,List.mem_cons_self,r⟩
      obtain ⟨t,m,w⟩ := k.covers j l b
      exact ⟨_,List.mem_cons_of_mem _ m,w⟩
    have idle : attempt [] [] (forest R) s = some none := by
      rcases le_or_gt R.length 1 with y|y
      · exact u.idle y kp
      exact u.skip kp (fun f => act ⟨f,y⟩)
    have rest : ∀ j, n ≤ j → j+1 < n+R.length → fee (j+3) ∈ M := by
      intro j l b
      have lt : 1 < R.length := by omega
      have first := (List.mem_cons.mp (all n le_rfl (by omega))).resolve_left (fun y => act ⟨y.symm,lt⟩)
      rcases List.mem_cons.mp (all j l b) with v|v
      · have f := less _ first
        exact (f.not_ge (((strictMono_nat_of_lt_succ gt).monotone (by omega : n+3 ≤ j+3)).trans_eq v)).elim
      exact v
    obtain ⟨L,h,r⟩ := ih u ne sorted ks rest p
    exact ⟨L,by simpa [exec_step,idle] using h,r⟩

end R5Z.HistGrowth

import R5ZHistPrefixLadder
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}
variable {t : Patch}

theorem ladderState {M : Menu} (h : Ladder 0 n D.cols) (r : Reach [] [] D M F) : ∃ u, Ladder 0 u F.cols := by
  induction r with
  | start => exact ⟨_,h⟩
  | skip _ _ ih => exact ih
  | write _ w ih =>
    obtain ⟨j,v⟩ := ih
    exact ⟨_,(ladderStep v (HistRun.unpack _).symm w).1⟩

theorem ladderPending (h : Ladder 0 n R) : Pending [] [] (forest R) := by
  intro t M a w s m P U V G draw _ _
  obtain ⟨j,v⟩ := ladderState h a
  obtain ⟨g,r⟩ := ladderStep v (HistRun.unpack _).symm w
  have k := menu_ok (a.list.1 (List.mem_cons_of_mem _ m))
  have u := g.only k (by rw [HistRun.unpack];exact draw.matched)
  apply ordinaryHigher
  · have e := reply_earlier (by simp [Earlier] : Earlier 0 []) w.key.1
    have z := ladderRaw (A := [[]]) (s := s) e r ⟨k.1,k.2.1,earlyNext k.2.2⟩
    rw [HistRun.unpack] at z;exact z
  intro U a y test
  rw [u,Bare.fee,List.replicate_succ'] at y
  have z := (List.append_singleton_inj.mp y).2
  rw [← z] at test;contradiction

theorem ladderDomain (h : Ladder 0 n R) : Domain [] [] (Reach [] [] (forest R)) :=
  rawDomain h.entry.1 h.entry.2 h.ranked h.orderly (fun _ m => h.raw (menu_ok m)) (ladderPending h)
end R5Z.HistPrefix

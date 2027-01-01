import R5ZFrontProtectBlocks
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFrontProtect
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5Z.Guard R5Z.Phys.Protect
variable {x z i p n : ℕ} {A B P R T U S : Stack} {a b c : Column} {D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {g : Port} {m : Scope}
open R5Z.HistStart.Bare

theorem gap_idle (st : Start A b D) (surf : SurfaceRows A b D)
    (ph : HistLocal.Physical A b D L) (run : execute A b D = some L) (k : KeyOK A.length s)
    (new : s ∉ menu A.length D)
    (tail : ∀ t ∈ L, Between L t s → R5ZStableProtectBT.Seen A.length t.new s →
      top A.length s t.new.cols = t.new.cols → PlainUntil A.length L t) :
    Idle A b s (history D (log A.length L) s) := by
  have skip : ∀ t ∈ L, t.fee ≠ s := fun t m e => new (e ▸ (written run _ m).1)
  rcases select_window (strict_log ph.finished.trace) skip A.length D with ⟨_,e⟩|⟨t,m,bt,e⟩
  · rw [e];exact fixed_idle k (missing st.entry.fit st.entry.closed new)
  obtain ⟨w,o,f,_⟩ := ph.finished.trace.each _ m
  rw [e]
  apply idle_more w (ph.each _ m).2.2.2.1 bt.1 k
  by_cases v : R5ZStableProtectBT.Seen A.length t.new s
  · apply next_fixed st surf ph run k m bt.1
    by_cases z : top A.length s t.new.cols = t.new.cols
    · exact .inl (tail _ m bt v z)
    exact .inr z
  exact next_missing w o f (ph.each _ m).1 st.host v

/-- 任意正长度，实写后每一枚实写键确在末表菜单内。 -/
theorem nonstandard (k : ℕ) : ∃ R L, ¬ IsStd (forest ([]::R)) ∧ execute [] [] (forest R) = some L ∧
    L.length = k+1 ∧ Remaining [] [] (forest R) L ∧
    ∀ t ∈ L, t.kept = [[(0,forest [bar 1 1])]] ∧ t.fee ∈ menu 0 (finalBody 0 (forest R) L) := by
  obtain ⟨R,L,h,e,len,fin,r,all⟩ := blocks (k+1)
  refine ⟨R,L,?_,e,len,r,fun t m => ⟨(all _ m).1,seen_menu fin.trace m (all _ m).2.2⟩⟩
  intro std
  have st : StackAt (forest ([]::R)) ⟨[],0⟩ [] := ⟨rfl,by simp⟩
  have z := execute_native (b:=[]) std st rfl (h.actual.symm ▸ h.entry.1.entry.closed)
  rw [h.actual,e] at z
  obtain rfl := Option.some.inj z
  contradiction
end R5ZFrontProtect

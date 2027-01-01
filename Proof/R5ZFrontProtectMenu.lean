import R5ZFrontProtectTrial
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFrontProtect
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5Z.Guard R5Z.Phys.Protect
variable {x z i p n : ℕ} {A B P R T U S : Stack} {a b c : Column} {D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {g : Port} {m : Scope}

theorem seen_prefix (w : Write A b t) (o : Current A b t.before) (f : Fit (A.length+1) t.new)
    (sub : t.new.cols <+: F.cols) : R5ZStableProtectBT.Seen A.length F t.fee := by
  by_contra off
  have empty : Absent t.fee (A.length+1) F := fun B c H v m => off ⟨B,c,H,v,m⟩
  obtain ⟨g,gx,gs,keep⟩ := w.cover
  have a := empty.prefix sub
  rw [HistRun.unpack,← gs,← gx] at a
  have sc := high_result w.key.1 (w.read.formed o.fit.1) (w.read_band o.fit.2) w.close f.2
  have e := absent_beta a (by rw [gx,gs];exact rows_band f.2 sc)
  rw [Protected,e] at keep
  exact w.growth.not_ge keep.ext

theorem seen_last (tr : Trace A b D L) (m : t ∈ L) (last : L.getLast? = some t) :
    R5ZStableProtectBT.Seen A.length (finalBody A.length D L) t.fee := by
  obtain ⟨w,o,f,_⟩ := tr.each _ m
  apply seen_prefix w o f
  obtain ⟨T,rfl⟩ := List.getLast?_eq_some_iff.mp last
  rw [finalBody,List.foldl_append];exact t.starts _

theorem next_missing (w : Write A b t) (o : Current A b t.before) (f : Fit (A.length+1) t.new)
    (check : Check A b t) (h : Host A b) (off : ¬ R5ZStableProtectBT.Seen A.length t.new s) :
    FixedIfOpen A b t.new s := by
  apply missing f (new_closed h w o check)
  rw [menu];split
  · exact fun v => off (candidate_iff.mp v).1
  simp

/-- 剩下的比较和末路见证都对真实日志作条件检查。 -/
structure Remaining (A : Stack) (b : Column) (D : Forest) (L : List Patch) : Prop where
  debit : ∀ t ∈ L, (shift (A.length+1) t.kept.length t.trial).cols ≠ t.child A.length →
    (∃ J, Hit A.length t.read J) → Peels (A ++ [b]) t.new (project A.length t.read) →
    OldPayment A.length (receive A b t.fee).length t.read t.fee
  tie : ∀ t ∈ L, Tie A.length b t
  source : ∀ t ∈ L, ¬ t.new.cols <+: (finalBody A.length D L).cols →
    R5ZStableProtectBT.Seen A.length (finalBody A.length D L) t.fee
  endCase : ∀ s ∈ menu A.length (finalBody A.length D L), ∀ t ∈ L, Between L t s →
    ¬ PlainUntil A.length L t → top A.length s t.new.cols = t.new.cols →
    R5ZStableProtectBT.Seen A.length t.new s → FixedIfOpen A b t.new s

def LocalTests (A : Stack) (b : Column) (D : Forest) :=
  SurfaceRows A b D ∧ ∀ L, execute A b D = some L → Remaining A b D L

theorem checks (st : Start A b D) (en : Entrance A b D) (rank : Ranked (A.length+1) D.cols)
    (store : Store A b D) (local0 : LocalTests A b D) : VisitCheck A b D := by
  refine ⟨local0.1,?_⟩
  intro L run
  have ph := HistLocal.physical st en rank store run
  have r := local0.2 _ run
  refine ⟨?_,r.tie,?_,fun _ _ off _ => missing st.entry.fit st.entry.closed off,?_⟩
  · intro t m ne
    obtain ⟨w,o,_⟩ := ph.finished.trace.each _ m
    exact .inr (trial_le st.host w o (r.debit _ m ne))
  · intro t m
    by_cases sub : t.new.cols <+: (finalBody A.length D L).cols
    · obtain ⟨w,o,f,_⟩ := ph.finished.trace.each _ m
      exact seen_prefix w o f sub
    exact r.source _ m sub
  intro s k t m bt
  by_cases a : PlainUntil A.length L t ∨ top A.length s t.new.cols ≠ t.new.cols
  · exact next_fixed st local0.1 ph run (menu_ok k) m bt.1 a
  by_cases v : R5ZStableProtectBT.Seen A.length t.new s
  · exact r.endCase _ k _ m bt (fun y => a (.inl y)) (by_contra fun z => a (.inr z)) v
  obtain ⟨w,o,f,_⟩ := ph.finished.trace.each _ m
  exact next_missing w o f (ph.each _ m).1 st.host v
end R5ZFrontProtect

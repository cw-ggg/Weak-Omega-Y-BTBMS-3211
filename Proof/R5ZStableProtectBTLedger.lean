import R5ZStableProtectBTWindow
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

/-- 实写键的来源只要求在恢复后的表上找到实槽或虚拟纯界。 -/
def Seen (x : ℕ) (D : Forest) (s : List Key) :=
  ∃ B c F, Place (x+1) D B c F ∧ s ∈ rowFees (x+1+B.length) c

theorem paid_first (fit : Fit (x+1) D) (sc : Scanned x s D.cols) (ne : D.cols ≠ [])
    (fit' : Fit (x+1) E) (le : D ≤ E) :
    (E.cols.head?.bind fun a => PhysBT.parent (priceRow (x+1) a) 0) = some x := by
  obtain ⟨a,T,h⟩ := List.exists_cons_of_ne_nil ne
  have hd : D.cols.head? = some a := by rw [h];rfl
  obtain ⟨c,k,y⟩ := first_le le hd
  obtain ⟨U,rfl⟩ := first_of k
  have l := (fit_cons.mp fit').1.ear
  rw [k,Option.bind_some]
  have gt : s < firstBill x a := by
    rw [← unpack D,h] at fit
    have n := (fit_cons.mp fit).1
    rcases sc [] _ _ h with ⟨p,m,v⟩|v
    · exact (v.not_ge (Nat.le_of_lt_succ (first_lt n.ear ((first_parent _).mp m)))).elim
    change s < nu (firstBill x a) at v
    rwa [nu_of_noninc (first_sorted n.ord)] at v
  have t := gt.trans_le (first_mono l y)
  cases e : priceRow (x+1) c with
  | nil => simp [firstBill,e,keys] at t
  | cons v r =>
    by_cases f : v.1 = x
    · exact congrArg some f
    simp [firstBill,e,keys,f] at t

theorem seen_menu (tr : Trace A b D L) (m : t ∈ L)
    (v : Seen A.length (finalBody A.length D L) t.fee) : t.fee ∈ menu A.length (finalBody A.length D L) := by
  obtain ⟨w,o,f,_⟩ := tr.each t m
  have sc := high_result w.key.1 (w.read.formed o.fit.1) (w.read_band o.fit.2) w.close f.2
  rw [menu,if_pos (paid_first f sc w.present tr.stop.fit (tr.later m))]
  exact candidate_iff.mpr ⟨v,w.key.2.2,w.key.1⟩

/-- 非平手只查试放上界，平手只查同头后体。未实写的门只查它所在的相邻空档。 -/
structure Checks (A : Stack) (b : Column) (D : Forest) (L : List Patch) : Prop where
  trial : ∀ t ∈ L, (shift (A.length+1) t.kept.length t.trial).cols ≠ t.child A.length →
    (∃ F, t.read = shift A.length 1 F) ∨ t.trial ≤ t.read
  tie : ∀ t ∈ L, Tie A.length b t
  origin : ∀ t ∈ L, Seen A.length (finalBody A.length D L) t.fee
  before : ∀ s ∈ menu A.length (finalBody A.length D L), s ∉ menu A.length D →
    (∀ t ∈ L, s < t.fee) → FixedIfOpen A b D s
  after : ∀ s ∈ menu A.length (finalBody A.length D L), ∀ t ∈ L, Between L t s → FixedIfOpen A b t.new s

theorem check_menu (ph : HistLocal.Physical A b D L)
    (surface : ∀ s ∈ menu A.length D, GuardedAt (A ++ [b]) A.length b D s)
    (ck : Checks A b D L) : Listed A b D L (menu A.length (finalBody A.length D L)) := by
  have tr := ph.finished.trace
  refine ⟨fun _ m => seen_menu tr m (ck.origin _ m),?_⟩
  intro s m off
  rcases select_window (strict_log tr) off A.length D with ⟨l,e⟩|⟨t,u,r,e⟩
  · rw [e];apply fixed_idle (menu_ok m)
    by_cases f : s ∈ menu A.length D
    · exact fun gate _ => (surface _ f gate).1
    exact ck.before _ m f l
  rw [e]
  exact idle_more (tr.each t u).1 (ph.each t u).2.2.2.1 r.1 (menu_ok m) (ck.after _ m _ u r)

theorem local_rebuild (h : Host A b) (ph : HistLocal.Physical A b D L) (exec : execute A b D = some L)
    (surface : ∀ s ∈ menu A.length D, GuardedAt (A ++ [b]) A.length b D s)
    (ck : Checks A b D L) :
    ∀ E, Descend A b (finalBody A.length D L) (menu A.length (finalBody A.length D L)) E ↔ E = D := by
  apply R5ZStableManyBT.rebuild h ph exec _ (check_menu ph surface ck)
  intro t m
  obtain ⟨w,_,f,_⟩ := ph.finished.trace.each t m
  exact ⟨no_pure_write w f,ck.trial _ m,ck.tie _ m⟩
end R5ZStableProtectBT

import R5ZStableManyBTProject
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

/-- 高额的非保护门及截至本笔已实际增长的保护门。 -/
def Tracked (x : ℕ) (b : Column) (L : List Patch) (s Q : List Key) : Prop :=
  two < Q ∧ (Ordinary x b Q ∨ (Q ≤ s ∧ ∃ v ∈ L, v.fee = Q))

theorem tracked_move (h : x ≤ w) : Tracked x b L s (fees w d Q) ↔ Tracked x b L s Q := by
  by_cases e : Early x Q
  · rw [show fees w d Q = Q from early_fixed _ h e]
  have l : ¬Early x (fees w d Q) := by
    rcases h.eq_or_lt with rfl|lt
    · intro m
      apply e
      intro a r
      exact (early_represented _ _).mp (by
        have u := m (kappa x d 1 a) (List.mem_map_of_mem r)
        obtain ⟨f,t⟩ := u
        have y : ∃ F, kappa x d 1 a = relKey (x+d) F := ⟨_,(t.trans (key_remount (Nat.le_add_right x d) f).symm)⟩
        rw [← early_represented,← show shiftVal x d x = x+d by rw [shiftVal,if_pos le_rfl],moved_early] at y
        exact y)
    have k := early_move w d x Q
    rw [shiftVal,if_neg lt.not_ge] at k;exact mt k.mp e
  have k : Ordinary x b Q := fun er => (e er).elim
  have u : Ordinary x b (fees w d Q) := fun er => (l er).elim
  simp only [Tracked,u,k,true_or,and_true]
  rw [← fees_two w d,fees_lt,fees_two]

def Settled (A : Stack) (b : Column) (D : Forest) (L : List Patch) (t : Patch) : Prop :=
  ∀ B c F i, Place (A ++ [b]).length t.new B c F → Exit (A ++ [b] ++ B) c i A.length →
    Needed (A ++ [b] ++ B) c i A.length → Eligible A.length (A ++ [b] ++ B) c i →
    Tracked A.length b L t.fee (due (priceRow (A ++ [b] ++ B).length c) i) →
    PhysBT.Bound A.length D (log A.length L) (A ++ [b] ++ B) c i F

theorem reduce_at (h : Account X a D (log X.length L) H) (pre : X ++ [a] <+: A)
    (checks : Checks X.length H A G) (v : Place A.length G B c F) (r : Origin w A V B c F)
    (e : Exit (A ++ B) c i X.length) (t : Needed (A ++ B) c i X.length)
    (k : Eligible X.length (A ++ B) c i)
    (tr : Tracked X.length a L s (due (priceRow (A ++ B).length c) i))
    (old : ∀ B U c F J, Place A.length G B c F → F ≠ Tree.empty → Aligned w B U → Tied w A.length B U c F →
      Place (A.length+1) V U (move w 1 c) J → Exit (A ++ B) c i X.length →
      Needed (A ++ B) c i X.length → Eligible X.length (A ++ B) c i →
      Tracked X.length a L s (due (priceRow (A ++ B).length c) i) →
      J ≤ shift w 1 (Window X.length D (log X.length L) (A ++ B) c i)) :
    PhysBT.Bound X.length D (log X.length L) (A ++ B) c i F := by
  induction r with
  | @terminal B c F l =>
    by_cases off : F = Tree.empty
    · rw [off];exact empty_le_D3 _
    have p := pre.trans (List.prefix_append A B)
    have y := checks.sound _ _ _ v
    have well := y (A ++ B).length (by simp)
    rw [read_prefix (List.prefix_refl _)] at well
    obtain ⟨n,m⟩ := checks.terminal _ _ _ _ v off l e t
    have ok := History.terminal h.steps (read_prefix p) well n e t m
      (fun _ _ _ => ⟨h.cap,h.earlier,h.low⟩)
    exact l.trans (ok.resolve_right ((eligible_iff n e).mp k))
  | @retained B U c F J r y z u =>
    by_cases off : F = Tree.empty
    · rw [off];exact empty_le_D3 _
    have p := (List.prefix_append X [a]).trans (pre.trans (List.prefix_append A B))
    exact u _ (sealed_upper h.active (sealed_history h.begin h.states _) p c) (old B U c F J v off r y z e t k tr)
  | @copied P U a' c b F j made link _ ih =>
    have p : A ++ P ++ [a'] <+: A ++ (P ++ [a'] ++ U) ++ [c] := by
      exact ⟨U ++ [c], by simp⟩
    have z := revisit_copy P A _ link v
    have sum := sound_prefix (checks.sound _ _ _ z) p
    have len := (List.getElem?_eq_some_iff.mp made).1
    have u := filled_copies U sum len
    have gt : X.length < (A ++ P).length := by have := pre.length_le;simp only [List.length_append,List.length_singleton] at this ⊢;omega
    rw [← List.append_assoc A,← List.append_assoc A,← List.append_assoc A] at e t k tr ⊢
    apply copy_bound u gt.le h.steps.early
    have prior := ih z
    rw [← List.append_assoc A,← List.append_assoc A] at prior
    have mv := moved_inner (j+1) u.size.le c
    unfold PhysBT.row at mv
    change Tracked X.length a L s (due (priceRow (filled (A ++ P) a' (j+1) U).length (move (A ++ P).length (j+1) c)) i) at tr
    rw [u.len,mv,moved_due,tracked_move gt.le] at tr
    exact prior (u.exit gt.le e) (u.needed (consecutive U len) gt t) (pull_eligibility u gt k) tr

end R5ZStableManyBT

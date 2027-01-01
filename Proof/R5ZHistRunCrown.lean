import R5ZHistRunPrior
/-! 高额或等额只在入场实冠下用一次普通同出口比较。右方允许保留冠下的低段。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x i : ℕ} {A B P U : Stack} {a b c : Column} {D G V F H J : Forest} {s Q : List Key}
    {t : Patch} {L : Log}

/-- 核验原实际位置 y 下的整棵比较。只需 Q ≥ s。 -/
def AtCrown (A : Stack) (b : Column) (t : Patch) :=
  ∀ U c J i, Place (aboard A b t).length (area A.length t) U c J →
    Exit (aboard A b t ++ U) c i (anchor A.length t) →
    t.fee ≤ due (priceRow (aboard A b t ++ U).length c) i →
    J ≤ shift (anchor A.length t) ((aboard A b t ++ U).length-anchor A.length t)
      (PhysBT.body (anchor A.length t) t.rest)

theorem read_prefix_body (w : Write A b t) : (area A.length t).cols <+:
    (PhysBT.body (anchor A.length t) t.rest).cols := by
  have u := divide (anchor A.length t) t.fee t.rest
  have r : (area A.length t).cols = top (anchor A.length t) t.fee t.rest := w.read.high
  rw [← r] at u
  rw [PhysBT.body,Tree.cols,← u,anchor,area,List.takeWhile_append_of_pos (high_below w.read.selection.run)]
  exact List.prefix_append _ _

theorem push_high (er : Early A.length s) (P : Stack) (l : s ≤ due (priceRow (receive A b s ++ U).length c) i) :
    s ≤ due (priceRow (installed A b s P ++ U.map (move (A.length+1) P.length)).length
      (move (A.length+1) P.length c)) i := by
  have a : A.length+1 ≤ (receive A b s ++ U).length := by simp [receive]
  have k := moved_inner P.length a c
  unfold PhysBT.row at k
  rw [List.length_append,space_size,List.length_map,Nat.add_right_comm,← List.length_append,k,moved_due]
  apply le_of_not_gt
  intro bad
  exact l.not_gt ((fees_lt _ _ _ _).mp (bad.trans_eq (early_fixed _ (Nat.le_succ _) er).symm))

def Own (A : Stack) (b : Column) (t : Patch) :=
    ∀ U c J i, Place (receive A b t.fee).length t.read U c J →
      Exit (receive A b t.fee ++ U) c i (A.length+1) →
      t.fee ≤ due (priceRow (receive A b t.fee ++ U).length c) i →
      ∃ W, J ≤ shift (A.length+1) ((receive A b t.fee ++ U).length-(A.length+1)) (forest (t.read.cols ++ W))

theorem from_crown (h : Host A b) (w : Write A b t) (o : AtCrown A b t) : Own A b t := by
  intro U c J i v e l
  have p := place_space v t.kept
  have u := push_exit h.sound w.key.1 t.kept e
  rw [shiftVal,if_pos le_rfl] at u
  have g := o _ _ _ _ p u (push_high w.key.1 t.kept l)
  exact ⟨[],by rw [List.append_nil,unpack];exact strip_own p (read_prefix_body w) g⟩

theorem window (h : Account A b D L H) (w : Write A b t) (g : Action A b t.fee t.read t.new)
    (book : Booked A.length A.length t.fee t.new L) (old : Before A b D L t) (own : Own A b t)
    (shield : Masks A b t.fee t.read t.new)
    (new : Place (A ++ [b]).length t.new B c F) (ne : F ≠ Tree.empty) (r : Aligned A.length B U)
    (y : Tied A.length (A ++ [b]).length B U c F)
    (v : Place (A ++ [b]).length.succ t.read U (move A.length 1 c) J)
    (e : Exit (A ++ [b] ++ B) c i A.length) :
    J ≤ shift A.length 1 (Window A.length D L (A ++ [b] ++ B) c i) := by
  rw [show (A ++ [b]).length.succ = (receive A b t.fee).length by simp [receive]] at v
  have u := pull_exit (root_stack _ g.base g.early g.noninc g.high) le_rfl e r (shield _ _ _ _ _ _ new ne r y v)
  have k := moved_inner 1 (by simp : A.length ≤ (A ++ [b] ++ B).length) c
  unfold PhysBT.row at k
  have eq : due (priceRow (receive A b t.fee ++ U).length (move A.length 1 c)) i < t.fee ↔
      due (priceRow (A ++ [b] ++ B).length c) i < t.fee := by
    rw [outgoing A B U b t.fee r,k,moved_due]
    exact (show _ ↔ _ from by
      have f := fees_lt A.length 1 (due (priceRow (A ++ [b] ++ B).length c) i) t.fee
      rw [show fees A.length 1 t.fee = t.fee from early_fixed _ le_rfl w.key.1] at f
      exact f)
  rw [dest] at u
  split at u
  · rename_i z
    exact own_window r b t.fee g.close (stored h.steps book z.1 z.2) v
      (own _ _ _ _ v u (le_of_not_gt fun r => z.2.not_gt (eq.mp r)))
  rename_i bad
  exact early_window le_rfl h.steps.early r b t.fee (old _ _ _ _ v u
    (eq.mpr (lt_of_not_ge fun a => bad ⟨rfl,a⟩)))

end R5Z.HistRun

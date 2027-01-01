import R5ZHistEntryLast
import R5ZStableCrownBTSuffix
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

/-- 第四项中的高额非保护门。首欠另由 ReturnAt 排除。 -/
def Ordinary (x : ℕ) (b : Column) (Q : List Key) : Prop :=
  Early x Q → port (priceRow x b) Q ≠ true

theorem early_move (w d x : ℕ) (Q : List Key) : Early (shiftVal w d x) (fees w d Q) ↔ Early x Q := by
  simp only [Early,fees,List.forall_mem_map,← early_represented,moved_early]

theorem move_ordinary (le : w ≤ x) (d : ℕ) (b : Column) (Q : List Key) :
    Ordinary (x+d) (move w d b) (fees w d Q) ↔ Ordinary x b Q := by
  have e := early_move w d x Q
  rw [shiftVal,if_pos le] at e
  have y := moved_inner d le b
  unfold PhysBT.row at y
  rw [Ordinary,Ordinary,e,y,movedPort]

theorem crown_ordinary (er : Early x s) (n : Noninc s) (m : Noninc Q) (l : s ≤ Q)
    (h : Q = s ∨ Ordinary x b Q) :
    Ordinary (x+1) (headColumn x (x+1) b s) (fees x 1 Q) := by
  intro e
  have k := early_move x 1 x Q
  rw [shiftVal,if_pos le_rfl] at k
  have f := k.mp e
  rw [show fees x 1 Q = Q from early_fixed _ le_rfl f,head_relative (by omega) _ er]
  rcases l.eq_or_lt with eq|lt
  · rw [← eq,no_port_reply _ _ n];decide
  rw [← head_relative (Nat.le_succ _) b er,(higherRest er n m lt b).1]
  exact (h.resolve_left lt.ne') f

def Fourth (A : Stack) (a : Column) (G : Forest) :=
  ∀ B c H i, Place (A ++ [a]).length G B c H → ReturnAt A.length a (A ++ [a] ++ B) c i →
    Ordinary A.length a (due (priceRow (A ++ [a] ++ B).length c) i) →
    H ≤ shift A.length ((A ++ [a] ++ B).length-A.length) G

def FourthRows (A R : Stack) := ∀ P a T, R = P ++ a::T → Public (A ++ P ++ [a]) (A ++ P).length →
    Fourth (A ++ P) a (forest T)

theorem fourth_prefix (h : Fourth A a G) (e : F.cols <+: G.cols) : Fourth A a F := by
  intro B c H i v t k
  obtain ⟨W,g⟩ := (show F.cols <+: G.cols from e)
  obtain ⟨K,q,l⟩ := in_segment (P := []) (z := (A ++ [a]).length) (D := G) (show F.cols <+: G.cols from ⟨W,g⟩) v
  obtain ⟨_,_,y⟩ := v
  apply trim_low W y.short.le
  rw [g,show Tree.node G.cols = G by cases G;rfl];exact l.trans (h _ _ _ i q t k)

theorem fourths_prefix (h : FourthRows A R) (e : P <+: R) : FourthRows A P := by
  obtain ⟨W,rfl⟩ := e
  intro U c T u p
  exact fourth_prefix (h U c (T ++ W) (by rw [u,List.append_assoc,List.cons_append]) p) (List.prefix_append _ _)

theorem fourths_drop (h : FourthRows A (P ++ R)) : FourthRows (A ++ P) R := by
  intro U c T u
  simpa only [List.append_assoc] using h (P ++ U) c T (by rw [u,List.append_assoc])

theorem fourths_cons : FourthRows A (c::T) ↔
    (Public (A ++ [c]) A.length → Fourth A c (forest T)) ∧ FourthRows (A ++ [c]) T := by
  constructor
  · intro h
    refine ⟨by simpa using h [] c T rfl,fun P a R e => ?_⟩
    simpa using h (c::P) a R (by rw [e];rfl)
  rintro ⟨u,h⟩ P a R e
  cases P with
  | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj e;simpa using u
  | cons d P =>
    obtain ⟨rfl,k⟩ := List.cons.inj e
    simpa using h P a R k

theorem fourth_drop_gap (g : Gap w d A R) (h : Fourth R (move w d a) (shift w d F)) : Fourth A a F := by
  intro B c H i v t k
  have l := g.start
  have f := v.moveMany (show w ≤ (A ++ [a]).length by simp;omega) d
  rw [show (A ++ [a]).length+d=(R ++ [move w d a]).length by simp [g.len];omega] at f
  have y := h _ _ _ i f (stack_return l g.len t)
  have z := moved_inner d (show w ≤ (A ++ [a] ++ B).length by simp;omega) c
  unfold PhysBT.row at z
  have m : Ordinary R.length (move w d a) (due (priceRow (R ++ [move w d a] ++ B.map (move w d)).length (move w d c)) i) := by
    rw [show (R ++ [move w d a] ++ B.map (move w d)).length = (A ++ [a] ++ B).length+d by simp [g.len];omega,
      z,moved_due,g.len,move_ordinary l];exact k
  specialize y m
  rw [show (R ++ [move w d a] ++ B.map (move w d)).length - R.length =
    (A ++ [a] ++ B).length-A.length by simp,g.len,shift_square l] at y
  exact le_of_not_gt (fun m => y.not_gt ((shift_lt_shift _ _).mpr m))

theorem fourths_drop_gap (g : Gap w d A B) (h : FourthRows B (R.map (move w d))) : FourthRows A R := by
  intro P c T e p
  have u := g.append P
  have pub : Public (B ++ P.map (move w d) ++ [move w d c]) (B ++ P.map (move w d)).length := by
    simpa [Active] using (u.active [] c).mp (by simpa [Active] using p)
  have y := h _ _ _ (by rw [e,List.map_append,List.map_cons]) pub
  rw [← Phys.shift_cols] at y
  exact fourth_drop_gap u y

theorem read_fourths (h : Host A b) (sel : Selection A b s P V D) (er : Early A.length s)
    (old : FourthRows (A ++ [b]) D.cols) :
    FourthRows (A ++ [b]) (headColumn A.length (A.length+1) b s :: V.cols) := by
  have y := gap_insert h.sound (by simp) P
  rw [List.length_append,List.length_singleton] at y
  apply fourths_drop_gap y
  rw [List.map_cons,crown_shift h.ear er,← PhysBT.shift_cols]
  apply fourths_drop
  have m := sel.tree
  rw [List.append_assoc,List.singleton_append] at m
  exact fourths_prefix old m

end R5ZStableManyBT

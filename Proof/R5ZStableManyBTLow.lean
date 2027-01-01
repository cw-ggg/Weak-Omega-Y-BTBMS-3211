import R5ZStableManyBTTraverse
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

/-- 低段在退回到相邻坐标以后，按同一整棵的严格次序决定是否压制。 -/
def Suppress (x : ℕ) (b : Column) (s : List Key) (V F : Forest) : Prop :=
  ∃ c R, F.cols = c::R ∧ paysFirst c x ∧
    forest (headColumn x (x+1) b s :: V.cols) < forest (c::(PhysBT.body (x+1) R).cols)

def Restore (A : Stack) (b : Column) (s : List Key) (D E : Forest) : Prop :=
  Allowed A.length b D s ∧ ∃ g : Protect.Port, g.x = A.length ∧ g.s = s ∧
  let H := top A.length s D.cols
  ∃ P V F, D.cols = H ++ (shift (A.length+1) H.length F).cols ∧
    forest P < forest H ∧ Protect.Protected g (A ++ [b]) (forest H) (forest P) ∧
    Introduce A b s (forest H) V ∧
    ((Suppress A.length b s V F ∧ E.cols = P ++ (shift (A.length+1) P.length F).cols) ∨
      (¬ Suppress A.length b s V F ∧
        let C := P ++ crown A.length b s P :: (shift (A.length+1) P.length V).cols
        E.cols = C ++ (shift (A.length+1) C.length F).cols))

theorem new_top (w : Write A b t) (o : Current A b t.before) (f : Fit (A.length+1) t.new)
    (low : Low A.length t) : top A.length t.fee (t.result A.length).cols = t.new.cols := by
  have sc := high_result w.key.1 (w.read.formed o.fit.1) (w.read_band o.fit.2) w.close f.2
  obtain ⟨R,h⟩ := highMono (t.starts _) sc
  cases R with
  | nil => exact h.symm.trans (List.append_nil _)
  | cons c R =>
    unfold top at h
    obtain ⟨T,v⟩ := (read_high A.length (A.length+1) t.fee (t.result A.length).cols).1
    rw [← h,List.append_assoc,List.cons_append] at v
    exact (low c _ v.symm (scanned _ _ _ _ _ _ h.symm)).elim

theorem child_body (t : Patch) (x : ℕ) :
    (PhysBT.body (x+1+t.kept.length) t.rest).cols = t.child x := by
  let y := x+1+t.kept.length
  change t.rest.takeWhile (PhysBT.below y) = top y t.fee t.rest ++
    (bottom y t.fee t.rest).takeWhile (PhysBT.below y)
  conv_lhs => rw [← divide y t.fee t.rest]
  rw [List.takeWhile_append_of_pos (high_below (scanned _ _ _))]

theorem retained_strict (h : Host A b) (w : Write A b t) (le : t.trial ≤ t.read)
    (miss : (shift (A.length+1) t.kept.length t.trial).cols ≠ t.child A.length) :
    Suppress A.length b t.fee t.trial t.suffix := by
  have e := w.tail
  rw [Patch.cut,if_neg miss,w.read.layout,PhysBT.shift_cols] at e
  have m := List.append_cancel_left e
  cases a : t.suffix.cols with
  | nil => rw [a,List.map_nil] at m;contradiction
  | cons c R =>
    rw [a,List.map_cons,← crown_shift h.ear w.key.1] at m
    obtain ⟨u,v⟩ := List.cons.inj m
    have eq : headColumn A.length (A.length+1) b t.fee = c := by
      apply (List.cons.inj (congrArg Tree.cols (shift_inj (A.length+1) t.kept.length
        (show shift _ _ (forest [headColumn A.length (A.length+1) b t.fee]) = shift _ _ (forest [c]) by
          rw [Phys.shift_cols,Phys.shift_cols,List.map_singleton,List.map_singleton,u])))).1
    subst c
    refine ⟨_,_,a,first_crown w.key.1 w.key.2.2 b [],(compare_rows 0 _ _ _ _).mpr (.inr ⟨rfl,?_⟩)⟩
    change forest t.trial.cols < forest _
    rw [unpack,unpack,← shift_lt_shift (A.length+1) t.kept.length,← body_move _ le_rfl,← v]
    have y : (shift (A.length+1) t.kept.length t.read).cols <+:
        (PhysBT.body (A.length+1+t.kept.length) t.rest).cols := by
      rw [child_body,Patch.child,w.read.high];exact List.prefix_append _ _
    exact lt_of_le_of_ne ((shift_le_shift_D3 _ _ le).trans (forest_prefix y))
      (fun f => miss ((congrArg Tree.cols f).trans (child_body _ _)))

/-- 删冠时同胞首列不增由实际排序给出。只有同头还须比较整棵。 -/
def Tie (x : ℕ) (b : Column) (t : Patch) :=
  (shift (x+1) t.kept.length t.trial).cols = t.child x → ∀ R,
    t.suffix.cols = headColumn x (x+1) b t.fee :: R → PhysBT.body (x+1) R ≤ t.trial

theorem replaced (after : SiblingAfter A.length b t)
    (same : (shift (A.length+1) t.kept.length t.trial).cols = t.child A.length)
    (tie : Tie A.length b t) : ¬ Suppress A.length b t.fee t.trial t.suffix := by
  rintro ⟨c,R,e,_,lt⟩
  have cut : t.cut A.length b ≠ t.kept := by
    rw [Patch.cut,if_pos same];intro bad;have := congrArg List.length bad;simp at this
  obtain ⟨u,v⟩ := ((compare_rows 0 _ _ _ _).mp lt).resolve_left
    ((price_le 0 _ _).mp (after cut _ (by rw [e];rfl))).not_gt
  rw [← (price_eq _ _ _).mp u] at e
  change forest t.trial.cols < forest _ at v
  rw [unpack,unpack] at v
  exact v.not_ge (tie same R e)

theorem restore_write (h : Host A b) (w : Write A b t) (o : Current A b t.before)
    (f : Fit (A.length+1) t.new) (after : SiblingAfter A.length b t) (low : Low A.length t)
    (pure : rest (priceRow A.length b) t.fee = [] → pureTop A.length b t.new ≠ some t.fee)
    (le : (shift (A.length+1) t.kept.length t.trial).cols ≠ t.child A.length → t.trial ≤ t.read)
    (tie : Tie A.length b t) : Restore A b t.fee (t.result A.length) t.before := by
  obtain ⟨g,x,e,k⟩ := w.cover
  refine ⟨⟨w.read.openGate.1,?_⟩,g,x,e,?_⟩
  · have a : (t.result A.length).cols.head? = t.new.cols.head? :=
      List.head?_append_of_ne_nil _ w.present
    unfold pureTop;rw [a];exact pure
  dsimp only
  rw [new_top w o f low,unpack]
  refine ⟨_,_,t.suffix,rfl,w.growth,k,w.introduce,?_⟩
  have y := w.tail
  rw [Patch.cut] at y
  split at y
  · rename_i hit
    right;refine ⟨replaced after hit tie,?_⟩
    rw [hit];exact y
  rename_i miss
  exact .inl ⟨retained_strict h w (le miss) miss,y⟩
end R5ZStableManyBT

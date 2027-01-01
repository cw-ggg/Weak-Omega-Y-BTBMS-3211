import R5ZStableManyBTRun
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

/-- 在含保留低段的完整正文上取原始第四项的询问。 -/
def Balance (A : Stack) (b : Column) (D : Forest) (L : List Patch) (V : Forest) : Prop :=
  ∀ B c H i, Place (A ++ [b]).length V B c H → ReturnAt A.length b (A ++ [b] ++ B) c i →
    Ordinary A.length b (due (priceRow (A ++ [b] ++ B).length c) i) →
    PhysBT.Bound A.length D (log A.length L) (A ++ [b] ++ B) c i H

theorem billed_terminal (h : Host A b) (p : HistLocal.Physical A b D L) (m : t ∈ L)
    (v : Place (A ++ [b]).length t.new B c F) (e : ReturnAt A.length b (A ++ [b] ++ B) c i)
    (small : F ≤ forest (closeLevel (A ++ [b] ++ B).length c)) :
    PhysBT.Bound A.length D (log A.length L) (A ++ [b] ++ B) c i F := by
  have acc := p.finished.account
  have len : A.length < (A ++ [b] ++ B).length := by simp
  apply small.trans
  obtain ⟨r,hi,k⟩ := e
  by_cases clear : Cleared (priceRow (A ++ [b] ++ B).length c) (due (priceRow (A ++ [b] ++ B).length c) i)
  · have eq := exit_rest r
    rw [PhysBT.read,read_prefix (List.prefix_append _ B)] at eq
    exact same_minimum_le len.le h.ear (cutQuery_noninc _ _) eq.symm k clear
      (acc.low.trans (acc.steps.undo.bound _))
  have well := (charge_checks h p.finished m (p.each _ m).2.1).sound _ _ _ v
    (A ++ [b] ++ B).length (by simp)
  rw [read_prefix (List.prefix_refl _)] at well
  have cost := actual_costs h p.finished m (p.each _ m).2.1
  have cov : Covers A.length (finalBody A.length D L) (A ++ [b] ++ B) c := by
    intro q lo upper j g
    obtain ⟨P,a,K,u,y,z⟩ := slot_place v (by simp;omega) upper
    rw [PhysBT.read,z,Option.getD_some,y,List.length_append,List.length_singleton] at g ⊢
    rw [List.length_append,List.length_singleton] at u
    obtain ⟨_,f,l⟩ := cost _ _ _ u _ g
    exact first_actual f l
  obtain ⟨_,T,eq,pay⟩ := acc.steps.freeze (cov.exit r)
  obtain ⟨_,a,_,walk,_⟩ := r
  rw [PhysBT.row,eq]
  exact min_at len well pay a (walk_le walk) clear T

theorem new_balance (h : Host A b) (p : HistLocal.Physical A b D L) (m : t ∈ L)
    (old : PriorAt A b D L t)
    (own : Fourth (A ++ [b]) (headColumn A.length (A.length+1) b t.fee) t.read) :
    Balance A b D L t.new := by
  obtain ⟨w,o,_,_⟩ := p.finished.trace.each _ m
  have g : Action A b t.fee t.read t.new :=
    ⟨h.sound,w.key.1,w.key.2.1,w.key.2.2,w.read.formed o.fit.1,w.close⟩
  have book : Booked A.length A.length t.fee t.new (log A.length L) :=
    fun _ => ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,t.starts _⟩
  intro B c F i v e ord
  have y := survey (by simp : A.length < (A ++ [b]).length) g.form (.inr g.close) _ _ _ v
  induction y with
  | terminal r => exact billed_terminal h p m v e r
  | @retained B U c F J r y z u =>
    by_cases off : F = Tree.empty
    · rw [off];exact empty_le_D3 _
    have acc := p.finished.account
    have pre := (List.prefix_append A [b]).trans (List.prefix_append _ B)
    exact u _ (sealed_upper acc.active (sealed_history acc.begin acc.states _) pre c)
      (clock_window acc w g book old own (masks_of_limits _ _ (by simpa using p.finished.limits _ m))
        v off r y z e.1 ⟨e.2.1,.inl ord⟩ e.2.2)
  | @copied P U a c b' F j made link _ ih =>
    have pre : A ++ [b] ++ P ++ [a] <+: A ++ [b] ++ (P ++ [a] ++ U) ++ [c] := ⟨U ++ [c],by simp⟩
    have src := revisit_copy P (A ++ [b]) _ link v
    have sum := sound_prefix ((charge_checks h p.finished m (p.each _ m).2.1).sound _ _ _ src) pre
    have u := filled_copies U sum (List.getElem?_eq_some_iff.mp made).1
    have l : A.length ≤ (A ++ [b] ++ P).length := by simp
    rw [← List.append_assoc (A ++ [b]),← List.append_assoc (A ++ [b]),← List.append_assoc (A ++ [b])] at e ord ⊢
    have back := ih src
    rw [← List.append_assoc (A ++ [b]),← List.append_assoc (A ++ [b])] at back
    apply copy_bound u l p.finished.trace.moves.early
    apply back (return_copy u l e)
    have mv := moved_inner (j+1) u.size.le c
    unfold PhysBT.row at mv
    change Ordinary A.length b (due (priceRow (filled (A ++ [b] ++ P) a (j+1) U).length _ ) i) at ord
    rw [u.len,mv,moved_due] at ord
    intro er;rw [show fees _ _ (due _ i) = _ from early_fixed (j+1) l er] at ord;exact ord er

theorem each_balance (h : Host A b) (p : HistLocal.Physical A b D L) (run : execute A b D = some L)
    (old : FourthRows A (b::D.cols)) : ∀ t ∈ L, Balance A b D L t.new := by
  intro t m
  exact new_balance h p m (prepared h p run old _ m).1
    (all_fourths h p run (fourths_cons.mp old).2 _ m).1
end R5ZStableManyBT

import R5ZStableManyBTCarry
import R5ZStableManyBTVisits
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

/-- 所有可查询的版本都包含本次保留的低段。每个目标各自的右界仍冻结在其真实前额。 -/
structure Versions (A : Stack) (b : Column) (D : Forest) (L : List Patch) : Prop where
  final : Balance A b D L (finalBody A.length D L)
  atFee : ∀ Q, Balance A b D L (history D (log A.length L) Q)
  each : ∀ t ∈ L, Balance A b D L t.before ∧ Balance A b D L t.new ∧
    Balance A b D L (t.result A.length) ∧ Settled A b D L t

theorem fold_balance {K : List Patch} (e : exec A b M F = some K) (old : Balance A b D L F)
    (step : ∀ t ∈ K, Balance A b D L t.before → Balance A b D L (t.result A.length)) :
    Balance A b D L (finalBody A.length F K) ∧
      ∀ t ∈ K, Balance A b D L t.before ∧ Balance A b D L (t.result A.length) := by
  induction M generalizing F K with
  | nil => obtain rfl := Option.some.inj e;exact ⟨old,by simp⟩
  | cons s M ih =>
    rcases exec_cons e with ⟨_,y⟩|⟨t,V,rfl,k,y⟩
    · exact ih y old step
    obtain ⟨rfl,_,_⟩ := tick_write k
    have n := step _ List.mem_cons_self old
    obtain ⟨last,inside⟩ := ih y n (fun _ m => step _ (List.mem_cons_of_mem _ m))
    refine ⟨last,?_⟩
    intro v r
    rcases List.mem_cons.mp r with rfl|r
    · exact ⟨old,n⟩
    exact inside _ r

theorem history_cases {K : Log} (h : Schedule A b D K F) (Q : List Key) :
    history D K Q = D ∨ ∃ e ∈ K, history D K Q = e.2 := by
  induction h with
  | nil => exact .inl rfl
  | @more s D Y H K _ next _ ih =>
    rcases lt_or_ge Q s with l|l
    · exact .inl (history_skip D Y K l next)
    right;rw [history_take D Y K l]
    rcases ih with y|⟨e,m,r⟩
    · exact ⟨_,List.mem_cons_self,y⟩
    exact ⟨e,List.mem_cons_of_mem _ m,r⟩

theorem versions (h : Host A b) (p : HistLocal.Physical A b D L) (run : execute A b D = some L)
    (old : FourthRows A (b::D.cols)) : Versions A b D L := by
  have new := each_balance h p run old
  have r := (fourths_cons.mp old).1 h.active
  rw [unpack] at r
  have start : Balance A b D L D := fun _ _ _ _ v e k =>
    (r _ _ _ _ v e k).trans (shift_le_shift_D3 _ _ (p.finished.trace.moves.undo.bound _))
  obtain ⟨fin,all⟩ := fold_balance run start (fun _ m a => update_balance h p m a (new _ m))
  refine ⟨fin,?_,fun _ m => ⟨(all _ m).1,new _ m,(all _ m).2,fourth_run h p run old _ m⟩⟩
  intro Q
  rcases history_cases p.finished.trace.moves Q with e|⟨e,m,y⟩
  · rw [e];exact start
  obtain ⟨t,k,rfl⟩ := List.mem_map.mp m
  rw [y];exact (all _ k).2

theorem versions_at (path : Roads E) (sib : SameFather E) (last : LastB E)
    (top : TopTwo E) (ends : Ends E) (old : ActualFourth E) (st : StackAt E o A) (get : E.colAt o = some b)
    (pub : Public (A ++ [b]) A.length) (surface : ∀ s ∈ menu A.length (Phys.body E o), Surface E o s) :
    let D := Phys.body E o
    ∃! L, execute A b D = some L ∧ Finished A b D L ∧ Versions A b D L ∧
      ∀ B T, ScanTo (A ++ [b]) (finalBody A.length D L).cols B T → RowsOK B (forest T) := by
  obtain ⟨L,⟨e,f,_,y⟩,_⟩ := real_visits path sib last top ends old st get pub surface
  have init := (entrance path sib last top ends st get pub surface).1
  have p := HistLocal.physical init.1 init.2.1 init.2.2.1 (store_at path sib last st get) e
  exact ⟨L,⟨e,f,versions init.1.host p e (fourth_at old st get),y⟩,
    fun _ r => Option.some.inj (r.1.symm.trans e)⟩

theorem visit_versions (h : RowsOK A (forest (b::R))) (pub : Public (A ++ [b]) A.length)
    (tab : MenuTest A b (PhysBT.body A.length R)) :
    let D := PhysBT.body A.length R
    ∃! L, execute A b D = some L ∧ Finished A b D L ∧ Versions A b D L ∧
      ∃! F, Rejoined A b R F (finalBody A.length D L) := by
  obtain ⟨L,⟨e,f,_,y⟩,_⟩ := visit h pub tab
  obtain ⟨st,en,s,r⟩ := h.enter pub
  have rank := h.inside.legal.2.2
  rw [List.length_append,List.length_singleton] at rank
  have p := HistLocal.physical st en rank s e
  exact ⟨L,⟨e,f,versions st.host p e r,y⟩,fun _ v => Option.some.inj (v.1.symm.trans e)⟩

/-- 先证每个槽自己的冻结界，再推同一版本中右端的完整正文界。 -/
theorem versions_fourth (p : Finished A b D L) (v : Versions A b D L) :
    Fourth A b (finalBody A.length D L) := by
  intro B c F i loc e k
  exact (v.final B c F i loc e k).trans
    (shift_le_shift_D3 _ _ (p.trace.moves.between _).2)

/-- 有更高的实写记录时，不能把冻结界偷换成末态界。 -/
theorem strict_time {K : Log} (h : Schedule A b D K F) (m : (s,G) ∈ K) (l : Q < s) :
    history D K Q < F := by
  induction h with
  | nil => contradiction
  | @more t D Y H K k next r ih =>
    rcases lt_or_ge Q t with lt|ge
    · rw [history_skip D Y K lt next]
      exact k.undo.grow.trans_le ((r.undo.bound Q).trans (r.between Q).2)
    rw [history_take D Y K ge]
    apply ih
    rcases List.mem_cons.mp m with e|a
    · exact (ge.not_gt (l.trans_eq (Prod.mk.inj e).1)).elim
    exact a

theorem strict_slot (p : Finished A b D L) (v : Versions A b D L)
    (loc : Place (A ++ [b]).length (finalBody A.length D L) B c F)
    (e : ReturnAt A.length b (A ++ [b] ++ B) c i)
    (k : Ordinary A.length b (due (priceRow (A ++ [b] ++ B).length c) i))
    (m : t ∈ L) (l : due (priceRow (A ++ [b] ++ B).length c) i < t.fee) :
    F < shift A.length ((A ++ [b] ++ B).length-A.length) (finalBody A.length D L) := by
  have later := strict_time p.trace.moves (G:=t.result A.length) (List.mem_map.mpr ⟨t,m,rfl⟩) l
  exact (v.final _ _ _ _ loc e k).trans_lt ((shift_lt_shift _ _).mpr later)
end R5ZStableManyBT

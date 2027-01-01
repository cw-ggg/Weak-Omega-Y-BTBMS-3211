import R5ZFanWord

/-! 无须计算支撑，直接复得被省略的整段高前缀及首字母的最小许可。 -/
set_option maxHeartbeats 1500000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Ordinary (Clean)
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys
variable {x a b t : Cut} {d : Forest} {ds : List Forest} {i : ℕ}

theorem DoubleBlock.start (p : DoubleBlock d) : ∃ cs, d.cols = doubleRoot :: cs :=
  List.head?_eq_some_iff.mp (of_decide_eq_true p.1)

theorem DoubleBlock.trim_self (p : DoubleBlock d) : trim d = d := by
  have k := trim_emit (d:=d) (xs:=[]) (List.forall_mem_cons.mpr ⟨p,by simp⟩) 1
  have e : shift 1 (1-1) d = d := by
    rw [shift,show shiftVal 1 (1-1) = id by funext n;simp [shiftVal],treeMap_id]
  rw [emit_cons,e,show ∀ j, emit j [] = [] from fun _ => rfl,List.append_nil] at k
  cases d;exact k

theorem admitted_front (p : DoubleBlock d) (h : Admission a b d) :
    b.val.val.cols[a.val.val.cols.length]? = some doubleRoot ∧
    block b.val.val a.val.val.cols.length = d := by
  obtain ⟨cs,g⟩ := (p.shifted (a.val.val.cols.length-1)).start
  have e : b.val.val.cols.drop a.val.val.cols.length = doubleRoot :: cs := by
    rw [h.2.2,adjoin,Tree.cols,List.drop_left,g]
  have k : b.val.val.cols[a.val.val.cols.length]? = some doubleRoot := by rw [← List.head?_drop,e];rfl
  refine ⟨k,?_⟩
  have m := (double_at k).restore
  rw [tailAt,h.2.2,adjoin,Tree.cols,List.drop_left] at m
  have v (f : Forest) : Tree.node f.cols = f := by cases f;rfl
  rw [v] at m
  have inj : Function.Injective (shift 1 (a.val.val.cols.length-1)) :=
    StrictMono.injective (fun _ _ q => (shift_lt_shift _ _).mpr q)
  rw [block,h.2.2,adjoin,inj m,p.trim_self]

theorem admitted_high (p : DoubleBlock d) (h : Admission a b d) : high b.val.val = high a.val.val := by
  obtain ⟨cs,g⟩ := (p.shifted (a.val.val.cols.length-1)).start
  rw [high,cut,high,cut,h.2.2,adjoin,Tree.cols,g]
  by_cases n : doubleRoot ∈ a.val.val.cols
  · rw [List.idxOf_append_of_mem n,List.take_append_of_le_length List.idxOf_le_length]
  rw [List.idxOf_append_of_notMem n,List.idxOf_cons_self,Nat.add_zero,List.take_left,
    List.idxOf_eq_length_iff.mpr n,List.take_length]

theorem support_lower (p : DoubleBlock d) (h : Admission a b d) (s : Strong t.val.val)
    (u : doubleRoot ∉ t.val.val.cols) (l : lift t.val.val ≤ d) : R t ≤ R a := by
  by_contra! w
  have k : b.val.val < t.val.val := by
    by_contra! v
    have y := high_mono s h.2.1.1 v
    rw [admitted_high p h,high_self u] at y
    obtain ⟨a',e,_,r,_⟩ := high_spec h.1
    rw [e] at y
    exact y.not_gt ((R5TriProbe.compare _ _).mp (r.trans_lt w))
  obtain ⟨m,q⟩ := admitted_front p h
  have r := lift_guard ((strong_raw _).mp h.2.1.1).1 m ((strong_raw _).mp s).1 k
  rw [q] at r;exact l.not_gt r

theorem first_admission (s : Strong x.val.val) (e : doubles x.val.val = d :: ds) :
    ∃ a b : Cut, high x.val.val = a.val.val ∧ Admission a b d ∧ R b ≤ R x := by
  have u := cut_emit s
  rw [e] at u
  have p := doubles_block ((strong_raw _).mp s).1 (show d ∈ doubles x.val.val by rw [e];exact .head _)
  obtain ⟨cs,f⟩ := emit_start p (cut x.val.val) ds
  have g : x.val.val.cols[cut x.val.val]? = some doubleRoot := by
    rw [← List.head?_drop,← u,f];rfl
  obtain ⟨a,b,k,j,_,r⟩ := permit_at s g
  have y : d = block x.val.val (cut x.val.val) := by
    rw [cut_doubles s,← u,f,sites_cons,if_neg (by decide),List.map_cons] at e
    exact (List.cons.inj e).1.symm
  exact ⟨_,_,k.symm,by rw [y];exact j,r⟩

theorem skipped (s : Strong x.val.val) (e : doubles x.val.val = d :: ds)
    (g : lift (high x.val.val) ≤ d) : ∃ a : Cut, high x.val.val = a.val.val ∧ Least d a := by
  obtain ⟨a,b,k,j,_⟩ := first_admission s e
  have p := doubles_block ((strong_raw _).mp s).1 (show d ∈ doubles x.val.val by rw [e];exact .head _)
  rw [k] at g
  exact ⟨a,k,⟨_,j⟩,fun _ _ h => support_lower p h j.1 (by rw [← k];exact (cut_spec _).1) g⟩
end R5ZFan

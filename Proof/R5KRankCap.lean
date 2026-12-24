import R5KRankBarrier

/-! The upward cap from an actual sender path, with the actual unmodified cursor. -/
set_option autoImplicit false
namespace R5KRank
open BTBMS BTBMS.Scan BTBMS.Closure R4Forest

namespace Cap
variable (F : Exit) {x : Nat}

def close (x : Nat) := litCap F.E F.c (F.k+1) x

def data (x : Nat) : StopData :=
  ⟨colDepth F.c,F.c,F.c.num 0,x,((F.E.colAt F.c).getD []).take (F.k+1)⟩

theorem len : F.k + 1 ≤ (parents F.E F.c).length := (List.getElem?_eq_some_iff.mp F.before).1

theorem start : cutStart F.E F.c (F.k+1) = F.m := by simp [cutStart,F.before]

theorem bound {e : EntryAddr} (inside : e.Contains F.c)
    (path : F.reaches F.m (e.col.num 0)) : cursor (actualKeys F.E e.col) F.query ≤ e.idx := by
  have mem := mem_entryAddrs_of_contains F.col inside
  have h := (barrier_joint F.src.1 F.src.2.2.2.1 F.src.2.2.2.2 mem F.col inside (len F)).1
    (by rw [start]; exact path)
  exact cursor_le_of_lt_cutQuery (cutQuery_noninc _ _)
    (by rw [length_actualKeys]; exact idx_lt_of_mem_entryAddrs mem) h

theorem construction (std : IsStd F.E) (path : F.reaches F.m x)
    (low : ∀ q, F.target = some q → q < x) :
    IsUpward F.E F.c (F.k+1) x ∧ CondV (close F x) ∧
    Success (close F x) (localSuffix F.E F.c) ∧ Covers (close F x) F.E := by
  have up := isUpward_iff_parents_D7.mpr ⟨F.col,len F,low⟩
  have v := condV_litCap_D7 F.src.1 F.col (len F)
    ((path_le F.src.1 path).trans_lt (parent_lt_num F.src.1 F.before))
  have legal := condI_litCap_D7 (p := x) F.src.2.1 F.col (len F) (by simp)
  have final := active_path_of_actual_G3 F.col (k := F.k+1)
    (fun _ he hc => (barrier_joint F.src.1 F.src.2.2.2.1 F.src.2.2.2.2 he F.col hc (len F)).1)
    (y := x) (by rw [start]; exact path)
  have success := cap_completion F.src (std_condP std) (cof_of_KS F.src (KS_std std))
    _ _ _ up v legal (condAK_litCap_D7 F.src up final)
  refine ⟨up,v,success,(covers_iff_success F.src.2.1 up v legal ?_).mpr success⟩
  intro r hr
  obtain ⟨_,_,_,hr',defined,_⟩ := success
  rw [hr] at hr'; cases hr'; exact defined

theorem cursor_eq (path : F.reaches F.m x) (up : IsUpward F.E F.c (F.k+1) x)
    {rd : RootData} (hr : rootData (close F x) = some rd) (defined : KernelDefined (close F x) rd) :
    rd.cursor = cursor (actualKeys F.E rd.col) F.query ∧
      ∀ e, rd.col.container F.c = some e → rd.cursor ≤ e.idx := by
  obtain ⟨res,num,_,_,_,own,last⟩ := rootData_path (stopData_litCap up) hr
  have vis := ((ColAddr.resolve_spec ..).mp res).1
  have before (e : EntryAddr) (h : rd.col.container F.c = some e) : rd.cursor ≤ e.idx := by
    have nonempty := defined (own.mpr (by rw [h];rfl))
    have eq := last e h
    unfold unconsumed rootCol at nonempty
    rw [ne_eq,List.drop_eq_nil_iff] at nonempty
    unfold close at nonempty
    unfold Packet.rootLenOf at eq
    omega
  refine ⟨?_,before⟩
  have capOn := colAt_litCap_onStack (k := F.k+1) (p := x) F.col vis
  have cur := rootCursor_litCap_G4 up hr
  rw [cur]
  cases h : rd.col.container F.c with
  | none => simp only [Exit.query,actualKeys,capOn.2 h]
  | some e =>
    obtain ⟨ec,inside⟩ := (ColAddr.container_spec ..).mp h
    refine cursor_eq_take_G3 (capOn.1 e h).2 (cur ▸ before e h) ?_
    rw [← ec]; exact bound F inside (by rw [ec,num]; exact path)

end Cap
end R5KRank

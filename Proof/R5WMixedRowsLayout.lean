import R5WMixedRowsSites
import R5WBodiesSlices

/-! Compare the shifted columns in two bodies, starting just after the cleared root. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WMixedRows
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies R5WMixed R5WBranches
open R5WHistory R5WPool R5WCode R5WInternal Denumerable TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open scoped R5WBlocks.Standard R5WCode
noncomputable section
abbrev C := TBMS.Native.Column

def lead (c : C) := (c.entries.head?.map Prod.fst).getD 0

theorem lead_mono (a b : C) (l : a < b) : lead a ≤ lead b := by
  change TBMS.Native.columnCmp a b = .lt at l
  rw [TBMS.Native.columnCmp,TBMS.Native.column_comparators] at l
  unfold lead
  cases h : a.entries with
  | nil => simp
  | cons x xs =>
    rw [h] at l
    cases f : b.entries with
    | nil => simp [f,TBMS.Native.lexRun] at l
    | cons y ys =>
      by_contra! ne
      change y.1 < x.1 at ne
      simp [f,TBMS.Native.lexRun,TBMS.Native.entryCmp,Nat.compare_eq_gt.mpr ne] at l

namespace Mother
variable (X : Mother) {i j k : Nat}
abbrev m := X.p.length + X.r
abbrev start (i : Nat) := X.place i - (X.r+1)
abbrev size := X.last - (X.r+1)
def paint (d k : Nat) := raiseColumn 0 d (ofNat C (get StdM (code X.F) (X.r+1+k)))
def row (d : Nat) : Row Nat C := ⟨X.n,X.size,X.start,fun i => X.start (i+1),X.paint d⟩

theorem start_eq (hi : i < X.n) : X.r+1+X.start i = X.atI i := by
  rw [start,place,if_pos hi,Nat.add_sub_of_le (X.after hi)]

theorem stop_eq (hi : i < X.n) : X.r+1+X.start (i+1) = X.endAt (X.atI i) := by
  rw [start,X.consecutive hi,Nat.add_sub_of_le (show X.r+1 ≤ _ from (X.after hi).trans_le (X.bounds hi).1.le)]

theorem tone (d : Nat) {p : Nat} (h : (parents X.E (X.u (X.r+1+k)))[0]? = some p) :
    lead (X.paint d k) = p+1+d := by
  have l := X.valid (mem_colAddrs_of_parents h)
  rw [parents,u,X.ctx.current (List.getElem?_eq_getElem l),Option.getD_some] at h
  rw [lead,paint,cellAt l,ofNat_encode,raised_entries,R4Validity.entries]
  generalize X.F.cols[X.r+1+k] = c at h ⊢
  cases c with
  | nil => contradiction
  | cons x xs =>
    have a : x.1 = p := Option.some.inj h
    simp only [List.map_cons,List.head?_cons,Option.map_some,Option.getD_some,R4Validity.cell,
      raised,bump,Nat.not_lt_zero,if_false,a]

theorem first_par (hi : i < X.n) : (parents X.E (X.t i))[0]? = some X.m := by
  obtain ⟨p,h,res⟩ := Option.bind_eq_some_iff.mp (X.edge hi)
  exact h.trans (congrArg some ((ColAddr.resolve_num res).symm.trans (X.ctx.number _)))

theorem nonempty (hi : i < X.n) : X.F.cols[X.atI i]'(X.lim hi) ≠ [] := by
  have h := X.first_par hi
  rw [parents,t,u,X.ctx.current (List.getElem?_eq_getElem (X.lim hi)),Option.getD_some] at h
  intro e; rw [e] at h;contradiction

theorem interval (hi : i < X.n) : X.start i < X.start (i+1) ∧ X.start (i+1) ≤ X.size := by
  have := X.start_eq hi
  have := X.stop_eq hi
  have := X.bounds hi
  unfold size;omega

theorem layout (d b : Nat) (hb : X.m + d = b) :
    Layout 0 Nat.succ (fun c => lead c - (b+1)) (X.row d) := by
  refine ⟨?_,fun _ => rfl,?_,fun _ h => X.interval h,?_,?_⟩
  · change X.start 0 = 0
    rw [start,X.initial,Nat.sub_self]
  · change X.start X.n = X.size
    rw [start,place,if_neg (lt_irrefl _)]
  · intro i h
    change i < X.n at h
    change lead (X.paint d (X.start i)) - (b+1) = 0
    rw [X.tone d (p := X.m) (by rw [X.start_eq h]; exact X.first_par h)];omega
  intro i h k a z
  change i < X.n at h
  change X.start i < k at a
  change k < X.start (i+1) at z
  have t := X.start_eq h
  have u := X.stop_eq h
  have e : X.u (X.r+1+k) ∈ blockCols X.E (X.t i) := (row_iff X.src).mpr (by
    change X.atI i ≤ _ ∧ _ < X.endAt (X.atI i);omega)
  rcases Relation.ReflTransGen.cases_head (block_mem.mp e).2 with g|⟨_,edge,path⟩
  · have f : X.r+1+k = X.atI i := congrArg ColAddr.col g;omega
  obtain ⟨p,par,res⟩ := Option.bind_eq_some_iff.mp edge
  have l := (up_lt (X.edge h)).trans_le (Under.le path)
  rw [ColAddr.resolve_num res,Mother.a,X.ctx.number] at l
  change X.m < p at l
  change 0 < lead (X.paint d k) - (b+1)
  rw [X.tone d par];omega
end Mother
end
end R5WMixedRows

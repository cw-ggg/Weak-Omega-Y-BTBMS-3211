import R5WRebaseProgram

/-! The actual scan, including its last interval and the empty body. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WRebase
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies R5WMixed R5WBranches
open R5WHistory R5WPool R5WCode R5WInternal
noncomputable section

structure Frame where
  z : Nat
  E : Forest
  F : Forest
  π : Route
  p : Line
  std : IsStd E
  ctx : Context E π p F
  y : word StdM z = code F
  b : base StdM z = p.length
  validCol : col StdM z < F.cols.length

open R5WMixedRows (C lead)
open Denumerable
open scoped R5WCode R5WBlocks.Standard
namespace Frame
variable (X : Frame) {i j k : Nat}
abbrev r := col StdM X.z
abbrev n := count StdM X.z
abbrev a : ColAddr := ⟨X.π,X.r⟩
abbrev u (k : Nat) : ColAddr := ⟨X.π,k⟩
abbrev atI (i : Nat) := pos StdM X.z i
abbrev t (i : Nat) := X.u (X.atI i)
abbrev endAt (k : Nat) := stop X.E (X.u k)
abbrev last := X.endAt X.r
abbrev src : InL X.E := std_inL X.std

theorem here : X.r < X.F.cols.length := X.validCol
theorem live : X.r < X.last := row_stop X.src (mem X.ctx X.here)
theorem valid (h : X.u k ∈ X.E.colAddrs) : k < X.F.cols.length := by
  have t := (Tree.mem_colAddrs_iff ..).mp h
  simpa [Tree.colAt,u,X.ctx.atF] using t

theorem in_block (l : X.r ≤ k) (h : k < X.last) : X.u k ∈ blockCols X.E X.a :=
  (row_iff X.src).mpr ⟨l,h⟩

theorem seen : scan.sees StdM X.z k ↔ up X.E (X.u k) = some X.a := by
  simp only [R5WBlocks.Scan.sees,R5WBranches.scan,StdM.left_pair,StdM.right_pair,Direct,X.y,X.b,
    length,add_std,show StdM.zero = 0 from rfl]
  constructor
  · rintro ⟨l,h,v⟩
    rw [cellAt h,parent_std (X.ctx.current (List.getElem?_eq_getElem h))] at v
    rw [u,up,v,Option.bind_some]
    exact (ColAddr.resolve_spec ..).mpr ⟨.inr ⟨rfl,l⟩,X.ctx.number X.r⟩
  intro edge
  have s := up_lt edge
  obtain ⟨p,first,res⟩ := Option.bind_eq_some_iff.mp edge
  have h := X.valid (mem_colAddrs_of_parents first)
  have eq := ColAddr.resolve_num res
  simp only [u,a,X.ctx.number] at eq s
  refine ⟨Nat.lt_of_add_lt_add_left s,h,?_⟩
  rw [cellAt h,parent_std (X.ctx.current (List.getElem?_eq_getElem h)),show X.p.length+X.r = p from eq]
  exact first

theorem edge (hi : i < X.n) : up X.E (X.t i) = some X.a :=
  X.seen.mp (scan.pos_spec StdM width hi).2.1

theorem lim (hi : i < X.n) : X.atI i < X.F.cols.length := by
  have f := (direct StdM (z := X.z) hi).2.1
  rw [X.y,length] at f;exact f

theorem after (hi : i < X.n) : X.r < X.atI i := (direct StdM (z := X.z) hi).1

theorem root_mem (hi : i < X.n) : X.t i ∈ X.E.colAddrs := mem X.ctx (X.lim hi)

theorem bounds (hi : i < X.n) : X.atI i < X.endAt (X.atI i) ∧ X.endAt (X.atI i) ≤ X.last := by
  have l : X.atI i < X.endAt (X.atI i) := row_stop X.src (X.root_mem hi)
  let k := X.endAt (X.atI i) - 1
  have a : X.u k ∈ blockCols X.E (X.t i) := (row_iff X.src).mpr (by change X.atI i ≤ k ∧ k < X.endAt (X.atI i);unfold k; omega)
  obtain ⟨m,h⟩ := block_mem.mp a
  have b : X.u k ∈ blockCols X.E X.a := block_mem.mpr ⟨m,h.tail (X.edge hi)⟩
  have t : k < X.last := ((row_iff X.src).mp b).2
  exact ⟨l,by unfold k at t; omega⟩

theorem rising (hi : i < X.n) (hj : j < X.n) (h : i < j) : X.atI i < X.atI j := by
  have a := (scan.pos_spec StdM width (x := X.z) hi).2.2
  have b := (scan.pos_spec StdM width (x := X.z) hj).2.2
  exact lt_of_not_ge fun e => h.not_ge (b.symm.le.trans ((scan.mono StdM X.z e).trans_eq a))

theorem enumerated (s : up X.E (X.u k) = some X.a) : ∃ j < X.n, X.atI j = k := by
  have h := X.seen.mpr s
  have l : k < width StdM X.z := by
    obtain ⟨_,f,_⟩ := Option.bind_eq_some_iff.mp s
    rw [R5WBranches.width,X.y,length];exact X.valid (mem_colAddrs_of_parents f)
  exact ⟨_,scan.strict StdM h l,scan.invert StdM width l h⟩

def place (i : Nat) := if i < X.n then X.atI i else X.last

theorem initial : X.place 0 = X.r+1 := by
  have h := X.live
  by_cases l : X.r+1 < X.last
  · have m := X.in_block (Nat.le_succ _) l
    rcases Relation.ReflTransGen.cases_head (block_mem.mp m).2 with e|⟨u,v,w⟩
    · have f : X.r+1 = X.r := congrArg ColAddr.col e;omega
    have low := up_lt v
    have eq : u = X.a := by
      rcases Relation.ReflTransGen.cases_head w with e|⟨_,t,g⟩
      · exact e
      have z := (Under.le g).trans_lt (up_lt t)
      change X.a.num 0 < u.num 0 at z
      rw [a,X.ctx.number] at z
      change u.num 0 < (X.u (X.r+1)).num 0 at low
      rw [Frame.u,X.ctx.number] at low;omega
    obtain ⟨j,hj,s⟩ := X.enumerated (eq ▸ v)
    have z : 0 < X.n := by omega
    rw [place,if_pos z]
    rcases Nat.eq_zero_or_pos j with rfl|p
    · exact s
    have := X.rising z hj p
    have := X.after z;omega
  rw [place]; split
  · rename_i hi; have := X.after hi; have := X.bounds hi;omega
  omega

theorem before_next (hi : i < X.n) (hj : j < X.n) (ij : i < j) :
    X.endAt (X.atI i) ≤ X.atI j := by
  have f := X.rising hi hj ij
  by_contra! bad
  have g : X.t j ∈ blockCols X.E (X.t i) := (row_iff X.src).mpr ⟨f.le,bad⟩
  have u := above (block_mem.mp g).2 (fun e => f.ne' (congrArg ColAddr.col e)) (X.edge hj)
  exact (up_lt (X.edge hi)).not_ge (Under.le u)

theorem consecutive (hi : i < X.n) : X.place (i+1) = X.endAt (X.atI i) := by
  have h := X.bounds hi
  have a := X.after hi
  have small : X.endAt (X.atI i) ≤ X.place (i+1) := by
    rw [place];split
    · rename_i hj;exact X.before_next hi hj (Nat.lt_succ_self i)
    exact h.2
  refine le_antisymm (le_of_not_gt ?_) small
  intro bad
  have q : X.place (i+1) ≤ X.last := by
    rw [place];split
    · rename_i hj;have := X.bounds hj;omega
    exact le_rfl
  have b := X.in_block (a.trans h.1).le (bad.trans_le q)
  obtain ⟨j,hj,e⟩ := X.enumerated (R5WBodies.boundary X.src (X.root_mem hi) (X.edge hi) b)
  change X.atI j = X.endAt (X.atI i) at e
  have l : i < j := by
    rcases lt_trichotomy i j with m|rfl|m
    · exact m
    · omega
    have := X.rising hj hi m;omega
  have u : i+1 < X.n := by omega
  rw [place,if_pos u] at bad
  rcases (show i+1 ≤ j by omega).eq_or_lt with g|g
  · rw [g] at bad;omega
  have := X.rising u hj g;omega

abbrev m := X.p.length + X.r
abbrev start (i : Nat) := X.place i - (X.r+1)
abbrev size := X.last - (X.r+1)
def paint (d k : Nat) := normC d (ofNat C (get StdM (code X.F) (X.r+1+k)))
def row (d : Nat) : Row Nat C := ⟨X.n,X.size,X.start,fun i => X.start (i+1),X.paint d⟩

theorem start_eq (hi : i < X.n) : X.r+1+X.start i = X.atI i := by
  rw [start,place,if_pos hi,Nat.add_sub_of_le (X.after hi)]

theorem stop_eq (hi : i < X.n) : X.r+1+X.start (i+1) = X.endAt (X.atI i) := by
  rw [start,X.consecutive hi,Nat.add_sub_of_le (show X.r+1 ≤ _ from (X.after hi).trans_le (X.bounds hi).1.le)]

theorem tone (d : Nat) {p : Nat} (h : (parents X.E (X.u (X.r+1+k)))[0]? = some p) :
    lead (X.paint d k) = freeze d p+1 := by
  have l := X.valid (mem_colAddrs_of_parents h)
  rw [parents,u,X.ctx.current (List.getElem?_eq_getElem l),Option.getD_some] at h
  rw [lead,paint,cellAt l,ofNat_encode,entries_norm,R4Validity.entries]
  generalize X.F.cols[X.r+1+k] = c at h ⊢
  cases c with
  | nil => contradiction
  | cons x xs =>
    have a : x.1 = p := Option.some.inj h
    simp only [List.map_cons,List.head?_cons,Option.map_some,Option.getD_some,R4Validity.cell,
      a,Nat.add_sub_cancel]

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

theorem layout (f b : Nat) :
    Layout 0 Nat.succ (fun c => lead c - (b+1)) (X.row (spec f b X.m)) := by
  refine ⟨?_,fun _ => rfl,?_,fun _ h => X.interval h,?_,?_⟩
  · change X.start 0 = 0
    rw [start,X.initial,Nat.sub_self]
  · change X.start X.n = X.size
    rw [start,place,if_neg (lt_irrefl _)]
  · intro i h
    change i < X.n at h
    change lead (X.paint (spec f b X.m) (X.start i)) - (b+1) = 0
    rw [X.tone (spec f b X.m) (p := X.m) (by rw [X.start_eq h]; exact X.first_par h),freeze_spec];simp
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
  rw [ColAddr.resolve_num res,Frame.a,X.ctx.number] at l
  change X.m < p at l
  change 0 < lead (X.paint (spec f b X.m) k) - (b+1)
  rw [X.tone (spec f b X.m) par,freeze_spec,if_neg l.not_gt];omega
end Frame
end
end R5WRebase

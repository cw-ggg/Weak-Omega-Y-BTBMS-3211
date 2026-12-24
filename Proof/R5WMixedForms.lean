import R5WMixedText

/-! At a real nonempty root the first cell is either a single bare head,
a bare head followed by more cells, or a head with nonempty height. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WMixed
open R5WCode R5WInternal R5WPool R5WBranches R5WHistory Encodable Denumerable Classical
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WBodies
open R5WSiblings (pad pad_lt_iff)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {E F : Forest} {π : Route} {p : Line} {i : Nat} {a : ColAddr}

theorem on_entries {A : Type} (f g : Nat → A) (X : Forest)
    (h : ∀ e x, X.entryAt e = some x → f x.1 = g x.1) : X.map f = X.map g := by
  match X with
  | .node cs =>
    rw [Tree.map,Tree.map,treeMapCols_eq_map,treeMapCols_eq_map]
    refine congrArg Tree.node (List.map_congr_left fun c hc => ?_)
    rw [treeMapCol_eq_map,treeMapCol_eq_map]
    refine List.map_congr_left fun ⟨r,Y⟩ hy => ?_
    obtain ⟨u,hu⟩ := List.mem_iff_getElem?.mp hc
    obtain ⟨v,hv⟩ := List.mem_iff_getElem?.mp hy
    have e : f r = g r := h ⟨⟨[],u⟩,v⟩ (r,Y) (by rw [entryAt_nil_D3,hu,Option.bind_some,hv])
    refine Prod.ext e (on_entries f g Y ?_)
    rintro ⟨⟨ρ,j⟩,k⟩ x t
    exact h ⟨⟨(u,v)::ρ,j⟩,k⟩ x (by rw [entryAt_cons_D3,hu,Option.bind_some,hv,Option.bind_some];exact t)
termination_by sizeOf X
decreasing_by
  have b := List.sizeOf_lt_of_mem hc
  have d := List.sizeOf_lt_of_mem hy
  simp at d ⊢;omega

theorem cleared_key (src : InL E) (ma : a ∈ E.colAddrs) (h : out E a = none) :
    paid E a = relKey 1 ((cleared E a).map (freeze (a.num 0))) := by
  rw [clean_eq src ma h,relKey_eq_map,relKey_eq_map,map_map_D7]
  apply on_entries
  intro e x hx
  have l := R5WBranches.pure src h e x hx
  simp only [Function.comp_apply,relLabel,if_neg l.not_gt]
  rw [if_neg (show ¬freeze (a.num 0) x.1 < 1 by unfold freeze; omega)]
  unfold freeze
  congr 1;omega

abbrev small (c : Column) (r : List Column) : Forest := .node (c::r)
abbrev withBare (c : Column) (r : List Column) := small ((0,Tree.empty)::c) r
abbrev tall (h : Column) (s : List Column) (c : Column) (r : List Column) :=
  small ((0,small h s)::c) r

inductive Form (z : Nat) (t : Forest) (k : Key) : Prop where
  | closed (r : List Column) (cl : Shut StdM z) (e : t = withBare [] r)
      (g : k = relKey 1 (small [] r))
  | next (x : Nat) (h : Forest) (c : Column) (r : List Column) (op : ¬Shut StdM z)
      (b : Bare StdM z) (e : t = withBare ((x,h)::c) r)
      (g : text z = pad (enc (small ((x,h)::c) r)).columns)
  | high (h : Column) (s : List Column) (c : Column) (r : List Column) (op : ¬Shut StdM z)
      (b : ¬Bare StdM z) (e : t = tall h s c r)
      (g : text z = pad (enc (tall h s c r)).columns)

theorem shut_iff (p : Line) (_hi : i < F.cols.length) :
    Shut StdM (here F p i) ↔ R5WBlocks.Closed StdM (code F) i := by
  simp only [Shut,here,layer,site,StdM.left_pair,StdM.right_pair]

theorem kinds (p : Line) (hi : i < F.cols.length) {x : Nat} {Y : Forest} {c : Column}
    (e : F.cols[i] = (x,Y)::c) :
    (Bare StdM (here F p i) ↔ Y.cols = []) ∧
    (Shut StdM (here F p i) ↔ c = [] ∧ Y.cols = []) := by
  have g : StdM.right (get StdM (encode (R4Validity.col ((x,Y)::c))) StdM.zero) = code Y := by
    rw [get_col _ _ (by simp [entries,show StdM.zero = 0 from rfl])]
    simp only [entries,List.map_cons,show StdM.zero = 0 from rfl,List.getElem_cons_zero,R4Validity.cell]
    exact StdM.right_pair (x+1) (code Y)
  rw [shut_iff p hi]
  simp only [Bare,here,layer,site,StdM.left_pair,StdM.right_pair,R5WBlocks.Closed,
    hi,true_and,cellAt hi,e,g,length,len_col,entries,List.length_map,List.length_cons]
  have z : code Y = StdM.zero ↔ Y.cols = [] := by
    change encode (enc Y) = encode TBMS.Native.Expr.nil ↔ _
    rw [encode_injective.eq_iff,enc_nil]
  rw [z]
  simp [show StdM.one = 1 from rfl,show StdM.zero = 0 from rfl]

theorem form (src : InL E) (v : Context E π p F) (hi : i < F.cols.length) (ci : F.cols[i] ≠ []) :
    Form (here F p i) (full E ⟨π,i⟩) (paid E ⟨π,i⟩) := by
  obtain ⟨⟨x,Y⟩,c,e⟩ := List.exists_cons_of_ne_nil ci
  obtain ⟨b,s⟩ := kinds p hi e
  have low : x < p.length+i := by
    rw [← v.number]
    exact parent_lt_num src.1 (k := 0) (by rw [parents,v.current (List.getElem?_eq_getElem hi),e];rfl)
  have z : freeze (p.length+i) x = 0 := by unfold freeze;omega
  let a := freeze (p.length+i)
  let r := Tree.mapCols a (rest E ⟨π,i⟩)
  have f : full E ⟨π,i⟩ = small ((0,Y.map a)::Tree.mapCol a c) r := by
    rw [full,slice_head src v hi,e,v.number,Tree.map,Tree.mapCols,Tree.mapCol,z]
  have g := text_eq src v hi
  rw [e] at g
  cases Y with
  | node ys =>
    cases ys with
    | nil =>
      have be := b.mpr rfl
      rw [cut,if_pos be,List.tail_cons,Tree.map,Tree.mapCols] at g
      cases c with
      | nil =>
        have cl := s.mpr ⟨rfl,rfl⟩
        refine .closed r cl f ?_
        rw [cleared_key src (mem v hi) (closed_out v ((shut_iff p hi).mp cl)),v.number];rfl
      | cons u c =>
        obtain ⟨y,G⟩ := u
        exact .next (a y) (G.map a) (Tree.mapCol a c) r (fun h => List.cons_ne_nil _ _ (s.mp h).1) be f g
    | cons h t =>
      have no : ¬Bare StdM (here F p i) := fun l => List.cons_ne_nil _ _ (b.mp l)
      rw [cut,if_neg no,Tree.map,Tree.mapCols,Tree.mapCol,z] at g
      exact .high (Tree.mapCol a h) (Tree.mapCols a t) (Tree.mapCol a c) r
        (fun l => no (b.mpr (s.mp l).2)) no f g
end
end R5WMixed

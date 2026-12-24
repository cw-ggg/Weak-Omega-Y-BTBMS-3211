import R5WCodeCofinal

/-! The same snoc array stores column codes for an expression and paired
parent/height codes for a column. Certification uses the model's own pairing. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WInternal
open R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open scoped R5WCode
noncomputable section

abbrev StdM := RawModel.standardModel

def cells (x : Nat) := (ofNat Expr x).columns.map encode

theorem cells_expr (x : Expr) : cells (encode x) = x.columns.map encode := by
  rw [cells, ofNat_encode]

theorem cells_col (c : Column) : cells (encode c) = c.entries.map encode := by
  match c with
  | .nil => exact cells_expr .nil
  | .snoc p v h =>
    let a := ofNat Expr (encode p)
    let b := ofNat Column (encode (v,h))
    have e : encode (p.snoc v h) = encode (a.snoc b) := by
      change Nat.pair (encode p) (encode (v,h)) + 1 = Nat.pair (encode a) (encode b) + 1
      simp only [a,b,encode_ofNat]
    rw [e,cells_expr,Expr.columns,Column.entries,List.map_append,List.map_append,
      ← cells_expr,show encode a = encode p from encode_ofNat _,cells_col p]
    simp only [List.map_singleton,b,encode_ofNat]

theorem cells_snoc (p t : Nat) : cells (Nat.pair p t + 1) = cells p ++ [t] := by
  have e : Nat.pair p t + 1 = encode ((ofNat Expr p).snoc (ofNat Column t)) := by
    change _ = Nat.pair (encode (ofNat Expr p)) (encode (ofNat Column t)) + 1
    rw [encode_ofNat,encode_ofNat]
  rw [e,cells_expr,Expr.columns,List.map_append,List.map_singleton,encode_ofNat]; rfl

theorem cells_bounds (x : Nat) : (cells x).length ≤ x ∧ ∀ t ∈ cells x, t < x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    cases x with
    | zero => rw [show cells 0 = [] from cells_expr .nil]; simp
    | succ x =>
      obtain ⟨p,t,rfl⟩ : ∃ p t, Nat.pair p t = x := ⟨_,_,Nat.pair_unpair x⟩
      have lp := Nat.left_le_pair p t
      have lt := Nat.right_le_pair p t
      obtain ⟨l,a⟩ := ih p (Nat.lt_succ_of_le lp)
      rw [cells_snoc]
      simp only [List.length_append,List.length_singleton,List.mem_append,List.mem_singleton]
      exact ⟨Nat.succ_le_succ (l.trans lp),fun i hi => hi.elim
        (fun v => (a i v).trans (Nat.lt_succ_of_le lp)) (fun e => e.symm ▸ Nat.lt_succ_of_le lt)⟩

theorem cells_pr : Primrec cells := Primrec.list_map (pr_columns.comp (Primrec.ofNat Expr))
  (.mk (Primrec.encode.comp Primrec.snd))

def compute (f : Nat → Nat) (h : Primrec f) : Raw.Func :=
  let b := R5KProgram.build (Primrec.nat_iff.mp h)
  fun R x => (R.total b.choose b.choose_spec.bounded x).choose

theorem compute_pr (f : Nat → Nat) (h : Primrec f) : Raw.PR (compute f h) := by
  let b := R5KProgram.build (Primrec.nat_iff.mp h)
  exact ⟨b.choose,b.choose_spec.bounded,fun R x => (R.total _ b.choose_spec.bounded x).choose_spec⟩

theorem compute_std (f : Nat → Nat) (h : Primrec f) (x : Nat) : compute f h StdM x = f x := by
  let b := R5KProgram.build (Primrec.nat_iff.mp h)
  have e : compute f h StdM x ∈ b.choose.eval x := (StdM.total _ b.choose_spec.bounded x).choose_spec
  rw [b.choose_spec.eval] at e
  exact Part.mem_some_iff.mp e

def len : Raw.Func := compute (fun x => (cells x).length) (Primrec.list_length.comp cells_pr)

def readCell : Raw.Func := compute (fun z => (cells z.unpair.1).getD z.unpair.2 0)
  ((Primrec.list_getD 0).comp (cells_pr.comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.snd.comp Primrec.unpair))

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)

def get (x i : N) := readCell R (R.pair x i)

theorem len_std (x : Nat) : len StdM x = (cells x).length := compute_std _ _ x

theorem get_std (x i : Nat) : get StdM x i = (cells x).getD i 0 := by
  unfold get readCell
  rw [compute_std]; change (cells (Nat.pair x i).unpair.1).getD (Nat.pair x i).unpair.2 0 = _
  rw [Nat.unpair_pair]

variable {f g : Raw.Func}

theorem len_pr (a : Raw.PR f) : Raw.PR (fun R z => len R (f R z)) :=
  (show Raw.PR len from compute_pr _ _).comp a

theorem get_pr (a : Raw.PR f) (b : Raw.PR g) : Raw.PR (fun R z => get R (f R z) (g R z)) :=
  (show Raw.PR readCell from compute_pr _ _).comp (a.pair b)

def Agree (x y i : N) := ∀ j < i, get R x j = get R y j

theorem agree_pr {t : Raw.Func} (a : Raw.PR f) (b : Raw.PR g) (c : Raw.PR t) :
    Raw.PRPred (fun R z => Agree R (f R z) (g R z) (t R z)) := by
  refine (((get_pr (a.comp Raw.PR.id.left) Raw.PR.id.right).eq
    (get_pr (b.comp Raw.PR.id.left) Raw.PR.id.right)).allBound c).of_iff ?_
  intro N _ _ W A z
  simp only [Agree,A.left_pair,A.right_pair]

def ArrayOK (x : N) := len R x ≤ x ∧ (∀ i < len R x, get R x i < x) ∧
  (x = R.zero ∨ ∃ p < x, ∃ t < x, x = R.S (R.pair p t) ∧ len R x = R.S (len R p) ∧
    get R x (len R p) = t ∧ Agree R x p (len R p))

theorem array_pr : Raw.PRPred (fun R x => ArrayOK R x) := by
  have x := Raw.PR.id.left.left
  have p := Raw.PR.id.left.right
  have t := Raw.PR.id.right
  have sn := (x.eq (p.pair t).succ).and (((len_pr x).eq (len_pr p).succ).and
    (((get_pr x (len_pr p)).eq t).and (agree_pr x p (len_pr p))))
  have de := (sn.exBound Raw.PR.id.left).exBound Raw.PR.id
  have bound := ((get_pr Raw.PR.id.left t).lt Raw.PR.id.left).allBound (len_pr Raw.PR.id)
  refine ((Raw.PR.id.lt (len_pr Raw.PR.id)).neg.and
    (bound.and ((Raw.PR.id.eq Raw.PR.zero).or de))).of_iff ?_
  intro N _ _ W A z
  simp only [ArrayOK,A.left_pair,A.right_pair,not_lt]

theorem array_std (x : Nat) : ArrayOK StdM x := by
  obtain ⟨l,t⟩ := cells_bounds x
  simp only [ArrayOK,Agree,len_std,get_std]
  refine ⟨l,fun i hi => t _ ?_,?_⟩
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem _
  cases x with
  | zero => exact .inl rfl
  | succ x =>
    obtain ⟨p,u,rfl⟩ : ∃ p u, Nat.pair p u = x := ⟨_,_,Nat.pair_unpair x⟩
    refine .inr ⟨p,Nat.lt_succ_of_le (Nat.left_le_pair _ _),u,
      Nat.lt_succ_of_le (Nat.right_le_pair _ _),rfl,?_⟩
    rw [cells_snoc,List.length_append,List.length_singleton]
    refine ⟨rfl,?_,fun j hj => ?_⟩
    · simp [List.getD_eq_getElem?_getD]
    · simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hj]
end
end R5WInternal

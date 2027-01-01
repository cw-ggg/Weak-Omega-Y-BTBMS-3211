import R5ZFeeJointHigh
/-! §7.1 从每一副列去根后的一份完整低片，按首棵是否存在划分重片与普通指数。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee.Pieces
open OY Failure.FeeStar
noncomputable section
abbrev Bundle (γ β ν : Type) := Lex (List (Tree γ β) × ν)
variable {γ β ν : Type} {x y : Bundle γ β ν} {V W : List (Bundle γ β ν)}

def asCell (x : Bundle γ β ν) : Cell γ β ν :=
  match (ofLex x).1 with
  | [] => plain (ofLex x).2
  | t :: U => tree (toLex (t,toLex (U,(ofLex x).2)))

def unpackCell (x : Cell γ β ν) : Bundle γ β ν :=
  match ofLex x with
  | .inl v => toLex ([],v)
  | .inr a => toLex (head a :: rest a,ordinary a)

theorem unpack_asCell (x : Bundle γ β ν) : unpackCell (asCell x) = x := by
  obtain ⟨⟨L,v⟩,rfl⟩ := toLex.surjective x
  cases L <;> rfl

theorem asCell_unpack (x : Cell γ β ν) : asCell (unpackCell x) = x := by
  obtain ⟨u,rfl⟩ := toLex.surjective x
  cases u <;> rfl

def gather : List (Bundle γ β ν) → Material γ β ν :=
  List.rec (motive:=fun _ => Material γ β ν) (toLex ([],[])) (fun x W tail => match (ofLex x).1 with
    | [] => toLex ([],(ofLex x).2 :: W.map (fun y => (ofLex y).2))
    | t :: U => toLex (toLex (t,toLex (U,(ofLex x).2)) :: (ofLex tail).1,(ofLex tail).2))

theorem gather_first (V : List (Bundle γ β ν)) :
    (ofLex (gather V)).1.head?.map label = (V.head?.bind fun x => (ofLex x).1.head?).map tagNumber := by
  cases V with
  | nil => rfl
  | cons x W =>
    obtain ⟨⟨L,v⟩,rfl⟩ := toLex.surjective x
    cases L <;> rfl

variable [LinearOrder γ] [LinearOrder β] [LinearOrder ν]

theorem asCell_strict : StrictMono (asCell (γ:=γ) (β:=β) (ν:=ν)) := by
  intro x y h
  obtain ⟨⟨L,v⟩,rfl⟩ := toLex.surjective x
  obtain ⟨⟨R,w⟩,rfl⟩ := toLex.surjective y
  simp only [Prod.Lex.lt_iff,ofLex_toLex] at h
  cases L with
  | nil =>
    cases R with
    | nil => exact Sum.Lex.inl_lt_inl_iff.mpr (h.resolve_left (lt_irrefl _)).2
    | cons z R => exact Sum.Lex.inl_lt_inr _ _
  | cons t L =>
    cases R with
    | nil => simp at h
    | cons z R =>
      apply Sum.Lex.inr_lt_inr_iff.mpr
      simp only [List.cons_lt_cons_iff,List.cons.injEq] at h
      apply Prod.Lex.lt_iff.mpr
      change t < z ∨ t = z ∧ toLex (L,v) < toLex (R,w)
      suffices t < z ∨ t = z ∧ (L < R ∨ L = R ∧ v < w) from this.imp_right (fun p => ⟨p.1,Prod.Lex.lt_iff.mpr p.2⟩)
      tauto

theorem gather_cells (p : Desc V) : cells (gather V) = V.map asCell := by
  induction V with
  | nil => rfl
  | cons x V ih =>
    obtain ⟨⟨L,v⟩,rfl⟩ := toLex.surjective x
    cases L with
    | nil =>
      change plain v :: ((V.map (fun y => (ofLex y).2)).map plain) = plain v :: V.map asCell
      rw [List.map_map]
      apply congrArg (List.cons _)
      apply List.map_congr_left
      intro u a
      have f : (ofLex u).1 = [] := (Prod.Lex.le_iff.mp (p.le a)).resolve_left (List.not_lt_nil _) |>.1
      rw [asCell,f];rfl
    | cons t L =>
      exact congrArg (List.cons (asCell (toLex (t::L,v)))) (ih (Desc.tail p))

omit [LinearOrder ν] in
theorem gather_legal (p : ∀ x ∈ V, Desc (ofLex x).1) : Legal (gather V) := by
  induction V with
  | nil => intro a v;contradiction
  | cons x V ih =>
    obtain ⟨⟨L,v⟩,rfl⟩ := toLex.surjective x
    intro a z
    cases L with
    | nil => contradiction
    | cons t L =>
      rcases List.mem_cons.mp z with rfl|z
      · exact p _ List.mem_cons_self
      exact ih (fun _ h => p _ (List.mem_cons_of_mem _ h)) a z
end
end R5Z.Fee.Pieces

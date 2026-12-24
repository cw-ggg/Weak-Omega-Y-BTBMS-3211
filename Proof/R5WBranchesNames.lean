import R5WBodiesClosed

/-! Arbitrary common names on the used early positions. No extension to
an order embedding on all physical numbers is needed. -/
set_option autoImplicit false
namespace R5WBranches
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies R4Forest
abbrev Letter := Bool × Nat
abbrev Cells := List (Letter × Key)

noncomputable def Reads (S : Set Nat) : Key → Prop :=
  Tree.rec (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop)
    (motive_3 := fun _ => Prop) (motive_4 := fun _ => Prop)
    (fun _ h => h) True (fun _ _ a b => a ∧ b) True (fun _ _ a b => a ∧ b)
    (fun p _ h => (p.1 = false → p.2 ∈ S) ∧ h)

noncomputable def Rows (S : Set Nat) : List Cells → Prop :=
  Tree.rec_1 (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop)
    (motive_3 := fun _ => Prop) (motive_4 := fun _ => Prop)
    (fun _ h => h) True (fun _ _ a b => a ∧ b) True (fun _ _ a b => a ∧ b)
    (fun p _ h => (p.1 = false → p.2 ∈ S) ∧ h)

noncomputable def Heads (S : Set Nat) : Cells → Prop :=
  Tree.rec_2 (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop)
    (motive_3 := fun _ => Prop) (motive_4 := fun _ => Prop)
    (fun _ h => h) True (fun _ _ a b => a ∧ b) True (fun _ _ a b => a ∧ b)
    (fun p _ h => (p.1 = false → p.2 ∈ S) ∧ h)

variable {O : Type} [LinearOrder O] {S : Set Nat} {name : Nat → O} {move : Nat → Nat}

def rename (name : Nat → O) (move : Nat → Nat) (p : Letter) : Lex (O ⊕ Nat) :=
  toLex (if p.1 then Sum.inr (move p.2) else Sum.inl (name p.2))

theorem letter (f : StrictMonoOn name S) (g : StrictMono move) (p q : Letter)
    (a : p.1 = false → p.2 ∈ S) (b : q.1 = false → q.2 ∈ S) :
    compare (rename name move p) (rename name move q) = keyLabelCmp p q := by
  obtain ⟨_|_,i⟩ := p <;> obtain ⟨_|_,j⟩ := q <;>
    simp only [rename,Bool.false_eq_true,if_false,if_true,keyLabelCmp]
  all_goals
    first
    | exact compare_lt_iff_lt.mpr (by simp)
    | exact compare_gt_iff_gt.mpr (by simp)
    | rw [show (compare false false) = .eq by rfl,Ordering.eq_then]
    | rw [show (compare true true) = .eq by rfl,Ordering.eq_then]
  all_goals
    rcases lt_trichotomy i j with l|rfl|l
    · rw [compare_lt_iff_lt.mpr l];apply compare_lt_iff_lt.mpr;simp;first | exact f (a rfl) (b rfl) l | exact g l
    · simp
    rw [compare_gt_iff_gt.mpr l];apply compare_gt_iff_gt.mpr;simp;first | exact f (b rfl) (a rfl) l | exact g l

mutual
  theorem named (f : StrictMonoOn name S) (g : StrictMono move) (a b : Key)
      (ha : Reads S a) (hb : Reads S b) :
      Tree.cmp compare (a.map (rename name move)) (b.map (rename name move)) = keyCmp a b :=
    match a,b with
    | .node x,.node y => by
      change Rows S x at ha
      change Rows S y at hb
      rw [Tree.map,Tree.map,Tree.cmp,keyCmp,Tree.cmp]; exact namedRows f g x y ha hb
  theorem namedRows (f : StrictMonoOn name S) (g : StrictMono move) (a b : List Cells)
      (ha : Rows S a) (hb : Rows S b) :
      Tree.cmpCols compare (Tree.mapCols (rename name move) a) (Tree.mapCols (rename name move) b) =
        Tree.cmpCols keyLabelCmp a b :=
    match a,b with
    | [],[] | [],_::_ | _::_,[] => rfl
    | x::xs,y::ys => by
      change Heads S x ∧ Rows S xs at ha
      change Heads S y ∧ Rows S ys at hb
      rw [Tree.mapCols,Tree.mapCols,Tree.cmpCols,Tree.cmpCols,namedHeads f g _ _ ha.1 hb.1,
        namedRows f g xs ys ha.2 hb.2]
  theorem namedHeads (f : StrictMonoOn name S) (g : StrictMono move) (a b : Cells)
      (ha : Heads S a) (hb : Heads S b) :
      Tree.cmpCol compare (Tree.mapCol (rename name move) a) (Tree.mapCol (rename name move) b) =
        Tree.cmpCol keyLabelCmp a b :=
    match a,b with
    | [],[] | [],_::_ | _::_,[] => rfl
    | (p,x)::xs,(q,y)::ys => by
      change ((p.1 = false → p.2 ∈ S) ∧ Reads S x) ∧ Heads S xs at ha
      change ((q.1 = false → q.2 ∈ S) ∧ Reads S y) ∧ Heads S ys at hb
      rw [Tree.mapCol,Tree.mapCol,Tree.cmpCol,Tree.cmpCol,letter f g p q ha.1.1 hb.1.1,
        named f g x y ha.1.2 hb.1.2,namedHeads f g xs ys ha.2 hb.2,keyCmp]
end

/-- Equal exits, including two absent exits. The exact comparison of
relabelled whole residuals and the strict support-size bound coexist. -/
theorem same_exit_named (F : Exit) (std : IsStd F.E) {x : Nat} (path : F.reaches F.m x)
    (out : F.reply x = F.target) {a : ColAddr} (res : F.c.resolve 0 x = some a)
    (f : StrictMonoOn name S) (g : StrictMono move) :
    let t := blockKey F.E F.c (F.k+1)
    let u := blockKey F.E a (cursor (actualKeys F.E a) F.query)
    Reads S t → Reads S u →
    Tree.cmp compare (t.map (rename name move)) (u.map (rename name move)) = .lt ∧
      weight F.E F.c < weight F.E a := by
  intro t u ht hu
  obtain ⟨z,eq,_,_,l⟩ := actual_sender F (F.nest path)
  obtain rfl := Option.some.inj (eq.symm.trans res)
  exact ⟨(named f g t u ht hu).trans ((Key.lt_iff_keyCmp _ _).mp (same_exit F std path out eq)),l⟩

theorem closed_named {E : Forest} {a t : ColAddr} (std : IsStd E) (ma : a ∈ E.colAddrs)
    (ca : out E a = none) (ct : out E t = none) (d : Under E a t) (ne : t ≠ a)
    (f : StrictMonoOn name S) (g : StrictMono move) (ht : Reads S (paid E t)) (ha : Reads S (paid E a)) :
    Tree.cmp compare ((paid E t).map (rename name move)) ((paid E a).map (rename name move)) = .lt ∧
      weight E t < weight E a := by
  obtain ⟨l,w⟩ := closed_descendant std ma ca ct d ne
  exact ⟨(named f g _ _ ht ha).trans ((Key.lt_iff_keyCmp _ _).mp l),w⟩
end R5WBranches

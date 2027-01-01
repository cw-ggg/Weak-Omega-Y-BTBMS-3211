import R5ZFeeSupport
import R5ZFeeOuterRun
/-! 按同一枚副列根拆真实严格记录。副列内部列严格高于根，退出列严格低于根。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Fee
open OmegaY.Normalization.Scale Table Failure Outer
noncomputable section
abbrev Symbol := List Item
abbrev Word := List Symbol
variable {A : Table} {q r d j : ℕ} {s : Symbol} {U V X Y : Word} {S T : List Word}

def predicted (A : Table) (q d r : ℕ) := (after A (r+1)).map (List.map (moved q d))

theorem at_failure (v : First A q d j) (o : A.Ordered) (l : q ≤ r) (b : r+1 < j) :
    predicted A q d r < after A (r+d+1) := by
  obtain ⟨_,z,c,w⟩ := (over_iff o (over_root v.over).1 v.over.width).mp v.over
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le b
  have n : j = r+1+1+i := e
  rw [List.lt_iff_exists]
  unfold predicted
  have f (k : ℕ) : r+d+1+1+k = r+1+1+k+d := by omega
  refine .inr ⟨i,by simp only [List.length_map,after_len];omega,by rw [after_len];omega,?_,?_⟩
  · intro k t
    rw [List.getElem_map,real,real,f]
    exact (c _ (by omega) (by omega)).symm
  rw [List.getElem_map,real,real,f,← n];exact w

def splice (s : Symbol) (V : List Word) (X : Word) := (V.flatMap (s :: ·)) ++ X

structure Spread (s : Symbol) (V : List Word) (X : Word) : Prop where
  body : ∀ L ∈ V, ∀ a ∈ L, s < a
  exit : ∀ a W, X = a::W → a < s

theorem Spread.drop (u : Spread s (U::S) X) : Spread s S X :=
  ⟨fun _ h => u.body _ (List.mem_cons_of_mem _ h),u.exit⟩

theorem splice_nil (s : Symbol) (X : Word) : splice s [] X = X := rfl

theorem splice_cons (s : Symbol) (U : Word) (S : List Word) (X : Word) :
    splice s (U::S) X = s :: (U ++ splice s S X) := by
  simp [splice]

theorem Spread.start (u : Spread s S X) (a : Symbol) (W : Word) (e : splice s S X = a :: W) :
    a ≤ s := by
  cases S with
  | nil => exact (u.exit _ _ e).le
  | cons b B => rw [splice_cons,List.cons.injEq] at e;exact e.1.ge

theorem Spread.cut (u : Spread s S X) (v : Spread s T Y) (a : ∀ i ∈ U, s < i)
    (b : ∀ i ∈ V, s < i) :
    U ++ splice s S X < V ++ splice s T Y ↔ U < V ∨ (U = V ∧ splice s S X < splice s T Y) := by
  induction U generalizing V with
  | nil =>
    cases V with
    | nil => simp
    | cons y L =>
      suffices splice s S X < y :: (L ++ splice s T Y) by simpa using this
      have t := b y (.head _)
      cases e : splice s S X with
      | nil => exact List.nil_lt_cons _ _
      | cons i W => exact List.cons_lt_cons_iff.mpr (.inl ((u.start i W e).trans_lt t))
  | cons i W ih =>
    cases V with
    | nil =>
      have f : ¬ i :: (W ++ splice s S X) < splice s T Y := by
        have t := a i (.head _)
        cases e : splice s T Y with
        | nil => simp
        | cons y L => exact (List.cons_lt_cons_iff.mpr (.inl ((v.start y L e).trans_lt t))).not_gt
      simpa using f
    | cons y L =>
      have k := ih (fun _ h => a _ (List.mem_cons_of_mem _ h)) (fun _ h => b _ (List.mem_cons_of_mem _ h))
      rw [List.cons_append,List.cons_append,List.cons_lt_cons_iff,List.cons_lt_cons_iff,k,List.cons.injEq]
      tauto

theorem Spread.unpack (u : Spread s S X) (v : Spread s T Y) :
    splice s S X < splice s T Y ↔ S < T ∨ (S = T ∧ X < Y) := by
  induction S generalizing T with
  | nil =>
    cases T with
    | nil => simp [splice_nil]
    | cons y T =>
      rw [splice_nil,splice_cons]
      cases X with
      | nil => simp
      | cons i W => simp [List.cons_lt_cons_iff,u.exit _ _ rfl]
  | cons i W ih =>
    cases T with
    | nil =>
      rw [splice_nil,splice_cons]
      cases Y with
      | nil => simp
      | cons y L =>
        have f := v.exit _ _ rfl
        simp [List.cons_lt_cons_iff,f.ne',f.not_gt]
    | cons y T =>
      rw [splice_cons,splice_cons,List.cons_lt_cons_iff,List.cons_lt_cons_iff,
        Spread.cut u.drop v.drop (u.body i (.head _)) (v.body y (.head _)),ih u.drop v.drop,List.cons.injEq]
      simp only [lt_self_iff_false,true_and,false_or]
      tauto
end
end R5Z.Fee

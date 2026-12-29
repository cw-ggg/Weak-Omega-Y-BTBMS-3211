import R5HighEmbedDef

/-! 用一个新对象槽存储改写后的末位，再以实际表原子查左右切。 -/
set_option autoImplicit false
namespace R5HighEmbed
open OmegaY.PTO.Gap Thin Reduct HeadClock.OldDef Function
open Aux (Keys)
open R5HighAux.Old
variable {K r : ℕ} {B : Base}

def shifted (u : Keys K ℕ) : Keys K ℕ := fun j => if j = Fin.last K then 0 else (u j).succ

theorem read_exists (i : Fin r) (u : Keys K ℕ) (b : Bool) (x : ℕ) :
    ∃ q : Code K r, ∀ {B : Base} (T : Oracle K r B) (s : Env B),
      q.eval T s ↔ ∃ t, digits B t = s ∘ u ∧ T i (encode B K (toLex (t,b))) (s x) := by
  have a (j) : Term (Set.range slot) (slot j) := ⟨_,rfl⟩
  obtain ⟨p,h⟩ := pureCode K r (graph_def (Γ:=Set.range slot) b
    (u:=fun _ s => s ∘ Nat.succ ∘ u) (w:=fun _ s => s ∘ shifted u)
    (fun j => a _) (fun j => a _))
  refine ⟨.ex (.both p (.read i (shifted u) x.succ)),?_⟩
  intro B T s
  change (∃ y, p.eval T (Hist.cons y s) ∧ ∃ v,
    digits B v = Hist.cons y s ∘ shifted u ∧ T i v (s x)) ↔ _
  simp only [h,Graph]
  constructor
  · rintro ⟨y,⟨t,l,e⟩,v,d,m⟩
    have g := digits_inj (d.trans e.symm)
    exact ⟨t,l,g ▸ m⟩
  rintro ⟨t,l,m⟩
  let v := encode B K (toLex (t,b))
  have d : digits B v = Hist.cons (digits B v (Fin.last K)) s ∘ shifted u := by
    funext j
    by_cases e : j = Fin.last K
    · subst j
      simp only [shifted,comp_apply,if_true]
      rfl
    simp only [shifted,comp_apply,if_neg e]
    change ordObj B (ofLex (encode B K (toLex (t,b))) j) = s (u j)
    rw [beforeLast t b j e]
    exact congrFun l j
  exact ⟨_,⟨t,l,d⟩,v,d,m⟩

noncomputable def read (i : Fin r) (u : Keys K ℕ) (b : Bool) (x : ℕ) : Code K r :=
  (read_exists i u b x).choose

theorem read_eval (i : Fin r) {u : Keys K ℕ} (b : Bool) (x : ℕ) (T : Oracle K r B)
    {s : Env B} {t : Time K B} (l : digits B t = s ∘ u) :
    (read i u b x).eval T s ↔ T i (encode B K (toLex (t,b))) (s x) := by
  rw [read,(read_exists i u b x).choose_spec,← l]
  simp only [digits_inj.eq_iff,exists_eq_left]

theorem read_earlier (i : Fin r) (j : Fin (i.val+1)) {u : Keys K ℕ} (b c : Bool) (x : ℕ)
    (T : Oracle K r B) {s : Env B} {t : Time K B} (l : digits B t = s ∘ u) (v : Time K B) :
    (read j u b x).eval (earlier T i (encode B K (toLex (v,c)))) s ↔
      (R5HighAux.index i j = i → t < v ∨ t = v ∧ b < c) ∧
      T (R5HighAux.index i j) (encode B K (toLex (t,b))) (s x) := by
  rw [read_eval _ b _ _ l]
  exact and_congr (imp_congr Iff.rfl (((strict B K).lt_iff_lt (a:=toLex (t,b))
    (b:=toLex (v,c))).trans Prod.Lex.lt_iff)) Iff.rfl

theorem read_bound {X : Type} {Γ : Set (X → B.U)} {T : Obj B → Oracle K r B}
    (h : Stored B T) (i : Fin r) (b : Bool) {t : X → Time K B} {x z : X → Obj B}
    (a : ∀ j, BoundedDef.Term Γ (fun y => (digits B (t y) j).val))
    (p : BoundedDef.Term Γ (fun y => (x y).val))
    (q : BoundedDef.Term Γ (fun y => (z y).val)) :
    BoundedDef.Def B.V Γ (fun y => T (z y) i (encode B K (toLex (t y,b))) (x y)) := by
  let v := fun y => inputs (digits B (t y)) (x y) (z y)
  have l (j) : BoundedDef.Term Γ (fun y => (v y j).val) := by
    unfold v inputs
    split_ifs
    · exact a _
    · exact p
    exact q
  refine ((read i Fin.val b (K+1)).bounded h (v:=v) (z:=z) l q).congr ?_
  intro y
  have e : digits B (t y) = v y ∘ Fin.val := by
    funext j
    simp only [v,inputs,comp_apply,dif_pos j.isLt]
  rw [read_eval _ b _ _ e,show v y (K+1) = x y by simp [v,inputs]]

end R5HighEmbed

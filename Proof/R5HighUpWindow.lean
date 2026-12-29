import R5HighUpStage
import R5HighRootTrace

/-! 极限前逐点稳定的贪心图由一条有限公式给出。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5HighUp.Window
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open R5HighAux.Old R5HighBody
open R5HighEvents (Grid History Plan)
open R5HighFuse (Vec Pairs)
noncomputable section
variable {B : Base} {K n r : ℕ} {T : Oracle K r B} {v : Env B} {z : Obj B}
  {G : Grid K n B} {A : History G} {p : Plan K n}
local infixr:67 " ::: " => Hist.cons

def env (t : Time K B) (x a z : Obj B) := x ::: a ::: R5HighBody.base t z

theorem param (t : Time K B) (x a z : Obj B) : env t x a z (K+1+2) = z := by
  simp [env,Hist.cons,R5HighBody.base,inputs]

theorem coords (t : Time K B) (x a z : Obj B) : digits B t = env t x a z ∘ off K 2 := by
  funext j
  simp only [comp_apply,off,env,Hist.cons,R5HighBody.base,inputs,dif_pos j.isLt]

/-- 栈顶依次是待测键、所选起点、待测序偶、附参、极限键和共同降列。 -/
def slots (K : ℕ) := (0+(K+1)+(K+1)) ::: (1+(K+1)+(K+1)) ::: putBase K (K+1+2+(K+1))

theorem slots_eval (t u w : Time K B) (x a z : Obj B) :
    push w (push u (env t x a z)) ∘ slots K = env w x a z := by
  funext j
  rcases j with _|_|j
  · simp only [comp_apply,slots,Hist.cons,tail]; rfl
  · simp only [comp_apply,slots,Hist.cons,tail]; rfl
  exact congrFun (putBase_eval w ((tail u _ _).trans (param t x a z))) j

def atPair (q : Tables K r) (j : Fin r) :=
  reindex (removeMask j (q j) (off K 2)).choose (slots K)

theorem pair_eval (q : Tables K r) (j : Fin r) (t u w : Time K B) (x a z : Obj B) :
    (atPair q j).eval T (push w (push u (env t x a z))) ↔
      (q j).eval (earlier T j w) (env w x a z) := by
  rw [atPair,reindex_eval,slots_eval]
  exact (removeMask j (q j) (off K 2)).choose_spec _ _ _ (coords _ _ _ _)

def stable (active q : Tables K r) (i : Fin r) : Code K r :=
  someEvent active (K+1+2) fun j => .both (less j i (2+(K+1)))
    (every active (K+1+2+(K+1)) fun l => implies (less l i (2+(K+1)+(K+1)))
      (alt (less l j (0+(K+1))) (atPair q l)))

def row (q : Tables K (n+6)) (S : Oracle K (n+6) B) (a z : Obj B) (u : G.E) (x : Obj B) :=
  (q (ofLex u.val).1).eval (earlier S (ofLex u.val).1 (ofLex u.val).2) (env (ofLex u.val).2 x a z)

theorem stable_eval (m : p.Matches A z) (q : Tables K (n+6)) (t : G.E) (x a : Obj B) :
    (stable p.active q (ofLex t.val).1).eval A.table (env (ofLex t.val).2 x a z) ↔
      ∃ u : Set.Iio t, ∀ w : Set.Iio t, u ≤ w → row q A.table a z w.val x := by
  let τ := (ofLex t.val).2
  rw [stable,some_eval m (param _ _ _ _)]
  have test (u : G.E) :
      (less (ofLex u.val).1 (ofLex t.val).1 (2+(K+1))).eval A.table
        (push (ofLex u.val).2 (env τ x a z)) ↔ u < t := by
    rw [less_eval _ _ _ _ _ (lift _ _ (coords _ _ _ _)),Prod.mk.eta,toLex_ofLex]
    exact Iff.rfl
  have window (u : G.E) :
      (every p.active (K+1+2+(K+1)) fun l => implies (less l (ofLex t.val).1 (2+(K+1)+(K+1)))
        (alt (less l (ofLex u.val).1 (0+(K+1))) (atPair q l))).eval A.table
        (push (ofLex u.val).2 (env τ x a z)) ↔
        ∀ w : G.E, w < t → w < u ∨ row q A.table a z w x := by
    rw [every_eval m ((tail _ _ _).trans (param _ _ _ _))]
    refine forall_congr' fun w => ?_
    rw [implies_eval,alt_eval,pair_eval,less_eval _ _ _ _ _ (lift _ _ (lift _ _ (coords _ _ _ _))),
      less_eval _ _ _ _ _ (lift _ _ (head _ _))]
    simp only [Prod.mk.eta,toLex_ofLex]
    rfl
  simp only [R5HighBody.both_eval,← show τ = (ofLex t.val).2 from rfl,test,window]
  constructor
  · rintro ⟨u,h,l⟩
    exact ⟨⟨u,h⟩,fun w b => (l _ w.property).resolve_left (not_lt_of_ge b)⟩
  rintro ⟨u,h⟩
  exact ⟨u,u.property,fun w l => (lt_or_ge w u.val).imp_right (fun b => h ⟨w,l⟩ b)⟩

theorem express (q : Code K r) (t : Time K B) (a z : Obj B) {Q : Obj B → Prop}
    (h : ∀ x, q.eval T (env t x a z) ↔ Q x) : Expressed T Q := by
  let s : Obj B → Vec B.V (K+5) := fun x => Fin.cons x (Fin.cons a (assign (digits B t) z z))
  let c : ℕ → Fin (K+5) := 0 ::: (Fin.succ 0) ::: (fun j => ((clip K j).succ).succ)
  refine Expressed.ofCode q s c ?_ ?_
  · exact R5HighFuse.args_cons (x:=id) (.inl rfl)
      (s:=fun _ => Fin.cons a (assign (digits B t) z z)) (fun _ => BoundedDef.Term.const _)
  intro x
  have l : s x ∘ c = env t x a z := by
    funext j
    rcases j with _|_|j
    · simp [s,c,Hist.cons,env]
    · simp [s,c,Hist.cons,env]
    simp only [s,c,Hist.cons,comp_apply,Fin.cons_succ,env]
    exact congrFun (assign_eq (digits B t) z z) j
  rw [l,h]

theorem pairs {I : Type} [Preorder I] (P : I → Num B.V → Obj B → Prop) (x : Obj B) :
    (∃ u, ∀ w, u ≤ w → Pairs B.H (P w) x) ↔
      Pairs B.H (fun i y => ∃ u, ∀ w, u ≤ w → P w i y) x := by
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨i,y,e,_⟩ := h u le_rfl
    refine ⟨i,y,e,u,?_⟩
    intro w l
    obtain ⟨j,z,g,r⟩ := h w l
    obtain ⟨a,rfl⟩ := e.injective g
    obtain rfl := OldInduction.old_inj B.H a
    exact r
  rintro ⟨i,y,e,u,h⟩
  exact ⟨u,fun w l => ⟨i,y,e,h w l⟩⟩

theorem expressed (m : p.Matches A z) (q : Tables K (n+6)) (t : G.E) (a : Obj B)
    (P : Set.Iio t → Num B.V → Obj B → Prop)
    (h : ∀ u : Set.Iio t, ∀ x, row q A.table a z u.val x ↔ Pairs B.H (P u) x) :
    Expressed A.table (Pairs B.H (fun i y => ∃ u, ∀ w, u ≤ w → P w i y)) := by
  refine express _ _ _ _ fun x => (stable_eval m q t x a).trans (Iff.trans ?_ (pairs P x))
  exact exists_congr fun u => forall_congr' fun w => imp_congr Iff.rfl (h w x)

open R5HighRoot (Search)
open R5HighCuts R5WDescent R5WChoose R5HighPay
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {L S : Type} [LinearOrder L] {I : Inputs B.H} {F : G.E → Fibre B.H L S}
  {β : G.E → Label B.H} {S₀ : Obj B → Oracle K (n+6) B}

abbrev Searches (K n : ℕ) := ∀ i : Fin (n+6), Search K (i.val+1)

def Valid (T : Oracle K (n+6) B) (I : Inputs B.H) (F : G.E → Fibre B.H L S)
    (z a : Obj B) (q : Searches K n) (u : G.E) (l : Label B.H) :=
  (q (ofLex u.val).1).Valid (earlier T (ofLex u.val).1 (ofLex u.val).2)
    (a ::: R5HighBody.base (ofLex u.val).2 z) I (F u) l

/-- 可以为每个极限单独选择一份有限公式，但在该极限之前需统一读各格。 -/
def Before (T : Oracle K (n+6) B) (I : Inputs B.H) (F : G.E → Fibre B.H L S)
    (z : Obj B) (β : G.E → Label B.H) :=
  letI := numOrder B.H
  letI := numBot (H:=B.H) I.h
  ∀ t, Nonempty (Set.Iio t) → (∀ g, g < t → ∃ u, g < u ∧ u < t) →
    (∀ g, g < t → ∃ v, (F g).candidate I.D (β g) v) →
    ∃ a q, ∀ u, u < t → Valid T I F z a q u (β u)

theorem windows (m : p.Matches A z) (b : Ready B) (st : R5HighAux.Old.Stored B S₀)
    (eq : A.table = S₀ z) (h : Before A.table I F z β) : WindowTrace I F β := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) I.h
  intro t ne many good x
  obtain ⟨a,q,w⟩ := h t ne many good
  have l := expressed m (fun i => (q i).pairs) t a
    (fun u => (greedy I.D I.p (F u.val) (β u.val)).Reach B.H I.A)
    (fun u => R5HighRoot.Search.pairs_eval (w _ u.property))
  have s := m.sol
  rw [eq] at s l
  exact trace b st s l x

def Each (T : Oracle K (n+6) B) (I : Inputs B.H) (F : G.E → Fibre B.H L S) (z : Obj B) :=
  letI := numOrder B.H
  letI := numBot (H:=B.H) I.h
  ∀ u l, (∃ v, (F u).candidate I.D l v) → ∃ a q, Valid T I F z a q u l

theorem choices (m : p.Matches A z) (b : Ready B) (st : R5HighAux.Old.Stored B S₀)
    (eq : A.table = S₀ z) (h : Each A.table I F z) : ChoiceTrace I F := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) I.h
  intro u l good x
  obtain ⟨a,q,w⟩ := h u l good
  have d := R5HighRoot.Search.expressed (c:=q (ofLex u.val).1) (i:=(ofLex u.val).1) w
  have s := m.sol
  rw [eq] at s d
  exact trace b st s d x

end
end R5HighUp.Window

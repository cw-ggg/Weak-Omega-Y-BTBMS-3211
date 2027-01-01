import R5ZFrontBoundNative

namespace R5ZFrontBound
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun R5ZHeadWF
open R5ZTipDepth (top Crown crownY crownB)
open R5ZTipDescent (Keeps change_on changed all_calls)
open Named (Books)
open Weak (Word)
open BTBMS (Forest)
set_option maxHeartbeats 2200000
variable {X : Type} [LinearOrder X] {F : Face X} {N : Names X} {A : LiftRun X} {S : X → Prop}
  {b : Books X X} {w : List X} {f : ℕ → ℕ} {x y k d z : X} {n : ℕ}

/-- 所有字母树中的各层头。高叶表本身的头由 Calls 的左支处理。 -/
def Occurs (A : LiftRun X) (w : List X) (z : X) :=
  ∃ d ∈ w, z ∈ (A.site.tree d).heads

def Inside (A : LiftRun X) (F : Face X) (b : Books X X) (w : List X) (f : ℕ → ℕ) (k : X) :=
  (∀ z, A.Calls b w z → z < k) ∧
  ∀ z, Occurs A w z → ∃ y, F.rename (restore F b f) z = some y ∧ F.Fin y ∧ y < k

omit [LinearOrder X] in
theorem occurs (p : z ∈ top A w) : Occurs A w z := by
  cases w with
  | nil => contradiction
  | cons d w =>
    refine ⟨d,List.mem_cons_self,?_⟩
    rw [R5ZTipDepth.top] at p
    cases e : A.site.tree d <;> rw [e] at p
    · contradiction
    obtain rfl := List.mem_singleton.mp p
    exact .head _

variable (a : Rules A F N S)
include a

theorem cap (v : A.Cover N S F.real b w) (m : Occurs A w z) : ∃ y ∈ top A w, z ≤ y := by
  by_contra no
  have l : ∀ y ∈ top A w, y < z := fun y i => lt_of_not_ge fun g => no ⟨_,i,g⟩
  have t := R5ZTipDepth.crown_of (c:=z) (b:=⟨[],[]⟩) a.src v.desc v.supply
    (fun _ j => False.elim (List.not_mem_nil j))
  exact lt_irrefl _ (t.mpr l _ (.inr m))

theorem restored (p : Piece A F N S (A.Level F n) b w) (r : Fresh F b.old f)
    (m : Occurs A w z) : ∃ y, F.rename (restore F b f) z = some y ∧ A.Level F n y := by
  have t := p.prior z (.inr m)
  have g := spread_mono a.model p.cover.old.order p.low r
  have c := change_on a.model g t.fin.2
  obtain ⟨y,e,_⟩ := a.model.law.run _ t.fin.1 _ c
  exact ⟨_,e,a.inv _ _ t _ c _ e (changed a.model g t.fin e)⟩

theorem below (p : Piece A F N S (A.Level F n) b w) (r : Fresh F b.old f)
    (v : Root A F b w f k) (m : Occurs A w z) (e : F.rename (restore F b f) z = some y) : y < k := by
  obtain ⟨h,i,l⟩ := cap a p.cover m
  obtain ⟨u,g,t⟩ := v h i
  rcases l.eq_or_lt with rfl|j
  · exact Option.some.inj (g.symm.trans e) ▸ t
  exact lt_trans ((change_iff a (spread_mono a.model p.cover.old.order p.low r)
    (p.prior _ (.inr m)).fin (p.prior _ (.inr (occurs i))).fin e g).mp j) t

theorem inside (tree : RenameTree A F N S) (bottom : ∀ z, ¬ z < A.site.empty)
    (keep : Keeps A F) (crown : Crown A F.Fin)
    (v : F.Fin x) (j : F.Fin k) (s : A.stable k = true)
    (e : A.raise x = some (b,w)) (r : Fresh F (b.old ++ F.q.support k) f) :
    x < k ↔ Inside A F b w f k := by
  have t := bound a tree bottom v j s e r
  constructor
  · intro l
    refine ⟨all_calls keep crown j s v l e,?_⟩
    intro z m
    have p := a.piece (a.declines.level v (Nat.lt_succ_self _)) e
    have h := r.sub (t:=b.old) (by intro _ i;exact List.mem_append_left _ i)
    obtain ⟨y,u,g⟩ := restored a p h m
    exact ⟨_,u,g.fin,below a p h (t.mp l) m u⟩
  intro i
  apply t.mpr
  intro z m
  obtain ⟨y,u,_,l⟩ := i.2 _ (occurs m)
  exact ⟨_,u,l⟩

omit a in
theorem callsY {x k : Word} {b : Books Word Word} {w : List Word} {f : ℕ → ℕ}
    (v : yFace.Fin x) (j : yFace.Fin k) (s : yRun.stable k = true)
    (e : yRun.raise x = some (b,w)) (r : Fresh yFace (b.old ++ yFace.q.support k) f) :
    x < k ↔ Inside yRun yFace b w f k :=
  inside rulesY R5ZLiftJointY.renameTree (fun _ => List.not_lt_nil _)
    R5ZTipDescent.weak crownY v j s e r

omit a in
theorem callsB {x k : Forest} {b : Books Forest Forest} {w : List Forest} {f : ℕ → ℕ}
    (v : bFace.Fin x) (j : bFace.Fin k) (s : bRun.stable k = true)
    (e : bRun.raise x = some (b,w)) (r : Fresh bFace (b.old ++ bFace.q.support k) f) :
    x < k ↔ Inside bRun bFace b w f k :=
  inside rulesB R5ZLiftJointBT.renameTree (fun _ => BTBMS.Closure.not_lt_empty_E5 _)
    R5ZTipDescent.ordinary crownB v j s e r
end R5ZFrontBound

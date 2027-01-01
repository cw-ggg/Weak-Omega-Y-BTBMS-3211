import R5ZHZYCoreGraph
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace R5ZHZYCore
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle BoundedDef
open OneY.PairPTO.ACA Second R5ZHZYTrace R5WLogic R5WDescent R5ZHZYScan
noncomputable section
variable {U E : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k b : ℕ}
  [LinearOrder E] {C : Events V E} {L : E → Prop}

/-- 只合并第一对块。原第 0 块所有实切在 `a` 之下。 -/
def col : Fin (k+2) → Fin (k+1) := Fin.cases 0 id
def move (a : O H) : Fin (k+2) → O H → O H := Fin.cases id (fun _ => HeadClock.add H a)

theorem move_lt {a x y : O H} {i j : Fin (k+2)} (u : i = 0 → x < a)
    (l : atTime i x < atTime j y) :
    atTime (col i) (move a i x) < atTime (col j) (move a j y) := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [atTime,Prod.Lex.lt_iff,ofLex_toLex,col,move,Fin.cases_zero,Fin.cases_succ,id_eq] at *
  · exact l
  · rename_i j
    rcases (Fin.zero_le j).eq_or_lt with h|h
    · exact .inr ⟨h,(u trivial).trans_le (HeadClock.grows H a y)⟩
    exact .inl h
  · simp at l
  exact l.imp Fin.succ_lt_succ_iff.mp fun h => ⟨Fin.succ_injective _ h.1,HeadClock.strict H a h.2⟩

theorem move_def (a : O H) (i : Fin (k+2)) {Y : Type} {Δ : Set (Y → U)} {x y : Y → O H}
    (p : Term Δ (mark ∘ x)) (q : Term Δ (mark ∘ y)) :
    Def V Δ (fun t => move a i (x t) = y t) := by
  cases i using Fin.cases with
  | zero => exact eq_mark p q
  | succ j => exact HeadClock.add_def (x:=fun _ => a) (y:=x) (z:=y) (Term.const _) p q

def compress (D : Schedule H C L (k+2)) (a : O H)
    (early : ∀ e, L e → D.block e = 0 → D.tick e < a) : Schedule H C L (k+1) where
  block e := col (D.block e)
  tick e := move a (D.block e) (D.tick e)
  lt t e l g h := move_lt (early t l) (D.lt t e l g h)
  read := by
    intro Y Δ i e q w t
    let P := fun (j : Fin (k+2)) (y : Y) => col j = i ∧ ∃ x,
      (L (e y) ∧ D.block (e y) = j ∧ D.tick (e y) = x) ∧ move a j x = q y
    have p (j) : Def V Δ (P j) := by
      refine (Def.constProp (V:=V) H.height (col j = i)).and (exOrd ?_)
      intro Z Θ π m x h
      exact (D.read j (e ∘ π) x (m.term w) h).and
        (move_def (x:=x) (y:=q ∘ π) a j h (m.term t))
    apply (Def.any H.height p).congr
    intro y
    constructor
    · rintro ⟨_,l,_,⟨p,rfl,rfl⟩,g⟩
      exact ⟨p,l,g⟩
    exact fun h => ⟨_,h.2.1,_,⟨h.1,rfl,rfl⟩,h.2.2⟩

/-- 只要求物理戳与积图在实切上一致，尾戳在积外。 -/
structure Grid (H : HeadData V) (C : Events V E) (L : E → Prop) (k : ℕ) where
  point : Fin (k+2) → O H → U
  inside : ∀ e, L e ↔ ∃ j q, point j q = C.code e
  order : ∀ i j x y, Mem V (point i x) (point j y) ↔ atTime i x < atTime j y
  test : ∀ {Y : Type} {Δ : Set (Y → U)} (i : Fin (k+2)) (x : Y → O H) (y : Y → U),
    Term Δ (mark ∘ x) → Term Δ y → Def V Δ (fun t => point i (x t) = y t)

namespace Grid
variable (G : Grid H C L k)

theorem inj {i j x y} (h : G.point i x = G.point j y) : i = j ∧ x = y := by
  have eq : atTime i x = atTime j y := by
    rcases lt_trichotomy (atTime i x) (atTime j y) with l|l|l
    · have z := (G.order ..).mpr l
      rw [h] at z
      exact ((G.order ..).mp z).false.elim
    · exact l
    have z := (G.order ..).mpr l
    rw [h] at z
    exact ((G.order ..).mp z).false.elim
  exact Prod.ext_iff.mp (congrArg ofLex eq)

include G in
theorem schedule (stamp : Stamped C) (a : O H)
    (bounded : ∀ e q, G.point 0 q = C.code e → q < a) : Nonempty (Schedule H C L (k+1)) := by
  classical
  have all (e) : ∃ j q, L e → G.point j q = C.code e := by
    by_cases l : L e
    · obtain ⟨j,q,h⟩ := (G.inside e).mp l
      exact ⟨j,q,fun _ => h⟩
    exact ⟨0,a,fun h => (l h).elim⟩
  choose j q eq using all
  have r (e i x) : G.point i x = C.code e ↔ L e ∧ j e = i ∧ q e = x := by
    constructor
    · intro h
      have l := (G.inside e).mpr ⟨_,_,h⟩
      exact ⟨l,G.inj ((eq e l).trans h.symm)⟩
    rintro ⟨l,rfl,rfl⟩
    exact eq e l
  let D : Schedule H C L (k+2) := {
    block := j, tick := q
    lt := fun t e l m h => (G.order ..).mp (by rw [eq t l,eq e m];exact (stamp _ _).mpr h)
    read := fun i e x u v => (G.test i x _ v u).congr fun y => r (e y) _ _ }
  exact ⟨compress D a (fun e h l => bounded _ _ ((r e 0 (q e)).mpr ⟨h,l,rfl⟩))⟩
end Grid

open R5ZHZYScan.Times R5WClock
variable [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} {X : Input H R d u (k+1) b}

/-- 首块的前段只要有旧界就可压入。`i` 遍及模型内的全部自然数。 -/
theorem front_bound (G : Grid H X.layout.events (before X.code 0) k)
    (firstAt : X.layout.events.code X.startCut = G.point 0 (zero H))
    (bareAt : ∀ i h s, X.layout.events.code (bare X.code i h s) =
      G.point 0 (HeadClock.next H (side (HeadClock.cast H i) s)))
    (midAt : X.layout.events.code (middle X.code) = G.point (Fin.succ 0) (zero H)) :
    Nonempty (Clock X) := by
  let a := HeadClock.next H (side (HeadClock.omega H) false)
  apply G.schedule X.layout.stamp a
  intro e q w
  have l : e < middle X.code := by
    apply (X.layout.stamp _ _).mp
    rw [← w,midAt]
    exact (G.order ..).mpr (Prod.Lex.left _ _ (Fin.succ_pos _))
  rcases cases_cut X.code e with rfl|⟨i,h,s,rfl⟩|rfl|⟨x,s,rfl⟩|rfl
  · rw [(G.inj (w.trans firstAt)).2]
    exact (zero_le H _).trans_lt (lt_next H _)
  · rw [(G.inj (w.trans (bareAt i h s))).2]
    exact next_strict H (side_lt (.inl (num_lt_omega H i)))
  · exact l.false.elim
  · exact (l.asymm (low_paid ..)).elim
  exact (l.asymm (ml _)).elim
end
end R5ZHZYCore

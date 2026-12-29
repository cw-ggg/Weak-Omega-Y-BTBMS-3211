import R5HighFuseRec

/-! 有限多行逐一变成旧集，非法阶段强制定假。 -/
set_option autoImplicit false
namespace R5HighFuse
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second Function
open BoundedDef HeadClock
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → Old V)} {k r m : ℕ} {a : Old V} {T : Tables V k r}

abbrev Inner (Γ : Set (X → Old V)) (S : X → Tables V k r) :=
  ∀ {Y : Type} {Δ : Set (Y → Old V)} (π : Y → X), BoundedDef.Map Δ Γ π →
    ∀ i {s : Y → Vec V k} {x : Y → Old V}, Args Δ s → Term Δ x →
      PureDef (part V) Δ (fun y => S (π y) i (s y) (x y))

theorem Form.inner (a : Old V) {S : X → Tables V k r} (f : Form k r m) {s : X → Vec V m}
    (h : Inner Γ S) (p : Args Γ s) : PureDef (part V) Γ (fun z => f.holds (Dom a) (S z) (s z)) := by
  induction f generalizing X with
  | eq i j => exact PureDef.eq (p i) (p j)
  | mem i j => exact PureDef.mem (p i) (p j)
  | row i u x =>
    exact h id (fun _ v => .inl v) i (s := fun z => s z ∘ u)
      (fun j => p (u j)) (p x)
  | neg _ ih => exact (ih h p).neg
  | and _ _ ih jh => exact (ih h p).and (jh h p)
  | ex f ih =>
    refine PureDef.ex a ?_
    intro Y Δ π w y b
    refine (PureDef.mem b (Term.const a)).and (ih (S := S ∘ π) ?_
      (args_cons (s := s ∘ π) b (fun i => w.term (p i))))
    intro Z Θ ρ l
    exact h _ (w.trans l)

def input (s : Vec V k) (x z : Old V) : Vec V (k+2) := fun i =>
  if h : i.val < k then s ⟨i.val,h⟩ else if i.val = k then x else z

def idx (i : Fin r) (j : Fin (i.val+1)) : Fin r := ⟨j.val,by omega⟩

def mask (T : Tables V k r) (i : Fin r) (v : Vec V k) : Tables V k (i.val+1) :=
  fun j w x => (idx i j = i → Prev w v) ∧ T (idx i j) w x

def Clean (a : Old V) (T : Tables V k r) :=
  ∀ j t y, Within a t → Dom a y → T j t y → Legal a t

abbrev Program (k r : ℕ) := ∀ i : Fin r, Form k (i.val+1) (k+2)

def Solution (a z : Old V) (T : Tables V k r) (f : Program k r) :=
  ∀ i s x, Legal a s → Dom a x →
    (T i s x ↔ (f i).holds (Dom a) (mask T i s) (input s x z))

theorem input_in {s : Vec V k} {x z : Old V} (p : Within a s) (l : Dom a x) (w : Dom a z) :
    Within a (input s x z) := by
  intro i
  simp only [input]
  split
  · apply p
  split <;> assumption

namespace Box
variable (B : Box a (k+1))

def Codes (B : Box a (k+1)) (g : Fin r → Old V) (T : Tables V k r) :=
  ∀ i s x, Within a s → Dom a x → (B.read (g i) s x ↔ T i s x)

def stage (a z : Old V) (i : Fin r) (f : Program k r)
    (g : Fin r → Old V) (B : Box a (k+1)) (R : Row V k) (s : Vec V k) (x : Old V) :=
  (f i).holds (Dom a) (mask (fun j t y => if j = i then Legal a t ∧ R t y else B.read (g j) t y)
    i s) (input s x z)

theorem step (z : Old V) (i : Fin r) (f : Program k r) (g : Fin r → Old V) :
    B.Step (stage a z i f g B) := by
  intro X Γ s x b p u v
  unfold stage
  refine Form.inner a (f i) ?_ ?_
  · intro Y Δ π w j t y d e
    refine ((constPure a (idx i j = i)).imp
      (prev_def a (t := s ∘ π) d (fun l => w.term (u l)))).and ?_
    by_cases q : idx i j = i
    · simp only [if_pos q]
      exact (legal_def a d).and (B.read_def (w.term p) d e)
    simp only [if_neg q]
    exact B.read_def (Term.const _) d e
  intro j
  simp only [input]
  split
  · apply u
  split
  · exact v
  exact Term.const _

theorem stage_local {z : Old V} {f : Program k r} (w : Dom a z) (c : Clean a T)
    (eq : Solution a z T f) {i : Fin r} {g : Fin r → Old V}
    (earlier : ∀ j, j < i → ∀ t y, Within a t → Dom a y → (B.read (g j) t y ↔ T j t y)) :
    Local a (stage a z i f g B) (T i) := by
  intro s l R p x m
  refine Iff.trans ?_ (eq i s x l m).symm
  unfold stage
  refine Form.congr _ ?_ (input_in l.1 m w)
  intro j t y d e
  refine and_congr_right ?_
  intro q
  dsimp only
  by_cases n : idx i j = i
  · rw [if_pos n,n]
    exact ⟨fun ⟨u,b⟩ => (p _ u (q n) y e).mp b,fun h =>
      ⟨c _ _ _ d e h,(p _ (c _ _ _ d e h) (q n) y e).mpr h⟩⟩
  rw [if_neg n]
  exact earlier _ (lt_of_le_of_ne (show idx i j ≤ i from Nat.le_of_lt_succ j.isLt) n) _ _ d e

/-- 真位图只需在给定旧集的积上正确。非法键统一排除。 -/
theorem solvePrior (H : HeadData V) {z : Old V} {f : Program k r} (w : Dom a z)
    (t : External T) (c : Clean a T) (eq : Solution a z T f) : ∃ g, B.Codes g T := by
  classical
  have each (i : Fin r) : ∃ b, ∀ s x, Within a s → Dom a x → (B.read b s x ↔ T i s x) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      let g := fun j => if h : j < i then (ih j h).choose else a
      have l : Local a (stage a z i f g B) (T i) := by
        apply B.stage_local w c eq
        intro j h
        simpa only [g,dif_pos h] using (ih j h).choose_spec
      obtain ⟨b,e⟩ := recursion H (t i) l (B.step z i f g)
      have p : PureRow (fun s x => Legal a s ∧ B.read b s x) := fun {_ _ _ _} u v =>
        (legal_def a u).and (B.read_def (Term.const b) u v)
      obtain ⟨d,q⟩ := B.store H (P := fun s x => Legal a s ∧ B.read b s x) p
      refine ⟨d,fun s x m n => (q s x m n).trans ?_⟩
      exact ⟨fun ⟨a,b⟩ => (e s a x n).mp b,fun y => ⟨c _ _ _ m n y,(e s (c _ _ _ m n y) x n).mpr y⟩⟩
  exact ⟨fun i => (each i).choose,fun i => (each i).choose_spec⟩
end Box

theorem solvePrior (H : HeadData V) {z : Old V} {f : Program k r} (w : Dom a z)
    (t : External T) (c : Clean a T) (eq : Solution a z T f) :
    ∃ B : Box a (k+1), ∃ g, B.Codes g T := by
  obtain ⟨B⟩ := Box.existsBox H a (k+1)
  exact ⟨B,B.solvePrior H w t c eq⟩

theorem Box.Codes.trace {B : Box a (k+1)} {g : Fin r → Old V} (p : B.Codes g T)
    (H : HeadData V) (q : Form k r (m+1)) (s : Vec V m) (v : Within a s) (b : Old V)
    (l : ∀ x, Dom b x → Dom a x) :
    Trace b (fun x => q.holds (Dom a) T (Fin.cons x s)) := by
  let S := fun i => B.read (g i)
  have e : PureDef (part V) {id} (fun x => q.holds (Dom a) S (Fin.cons x s)) := by
    refine q.inner a (S := fun _ => S) ?_ (args_cons (x := id) (s := fun _ => s)
      (.inl rfl) (fun _ => Term.const _))
    intro Y Δ π w i t x u d
    exact B.read_def (Term.const _) u d
  obtain ⟨y,h⟩ := e.trace H b
  refine ⟨y,fun x => (h x).trans (and_congr_right fun mx => ?_)⟩
  exact q.congr p (Form.cons_in (l x mx) v)

/-- 两份外层可读的小方程解在旧域内一致，旧编码允许域外有无关位。 -/
theorem uniquePrior (H : HeadData V) {z : Old V} {f : Program k r} (w : Dom a z)
    {S : Tables V k r} (t : External T) (c : Clean a T) (eq : Solution a z T f)
    (p : External S) (d : Clean a S) (rul : Solution a z S f) :
    ∀ i s x, Within a s → Dom a x → (T i s x ↔ S i s x) := by
  obtain ⟨B,g,h⟩ := solvePrior H w t c eq
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have good : OnStages a (B.read (g i)) (S i) := by
      have b : Pred V (fun s => Legal a s ∧ True ∧ ¬ Agrees a (B.read (g i)) (S i) s) :=
        disagreement (u := fun _ => True) H (p i) (fun {_ _ _ _} u v =>
          B.read_def (Term.const (g i)) u v) a (fun {_ _ _} _ => constPure a True)
      by_contra e
      have ne : ∃ s, Legal a s ∧ True ∧ ¬ Agrees a (B.read (g i)) (S i) s := by
        by_contra n
        exact e fun s m => Classical.byContradiction fun v => n ⟨s,m,trivial,v⟩
      obtain ⟨s,⟨l,_,bad⟩,min⟩ := minVec (H := H) b (fun _ v => v.1.2) ne
      apply bad
      intro x m
      refine (h i s x l.1 m).trans ((eq i s x l m).trans (Iff.trans ?_ (rul i s x l m).symm))
      refine Form.congr _ ?_ (input_in l.1 m w)
      intro j u y v q
      refine and_congr_right ?_
      intro e
      by_cases n : idx i j = i
      · rw [n]
        by_cases legal : Legal a u
        · have same : Agrees a (B.read (g i)) (S i) u := Classical.byContradiction fun b =>
            min u (e n) ⟨legal,trivial,b⟩
          exact (h i u y v q).symm.trans (same y q)
        exact iff_of_false (fun z => legal (c _ _ _ v q z)) (fun z => legal (d _ _ _ v q z))
      exact ih _ (lt_of_le_of_ne (show idx i j ≤ i from Nat.le_of_lt_succ j.isLt) n) _ _ v q
    intro s x v q
    by_cases legal : Legal a s
    · exact (h i _ _ v q).symm.trans (good s legal x q)
    exact iff_of_false (fun z => legal (c _ _ _ v q z)) (fun z => legal (d _ _ _ v q z))

end R5HighFuse

import R5ZFrontYReturn

/-! A copied row can carry an outer second-row bit only via the block root. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZFrontYEntries
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.Outer R5Z.Fee R5ZFrontYReturn
open OneY.Normalization (push push_right)
variable {A : Table} {x z n d k : ℕ} {s t : Expr}

/-- An exit or a low child attached by a single L. -/
def Edge (z : ℕ) (u : List Item) := ∀ a ∈ u, a ≤ entry z ground

theorem edge (v : Edge z (records A x)) : Written.LowEnd A z x := by
  intro j g h
  obtain ⟨a,b,c⟩ := record_above h
  have e : j < z ∨ j = z ∧ g ≤ ground := Prod.Lex.le_iff.mp (c.trans (v a b))
  rcases e with l|⟨rfl,l⟩
  · exact ⟨l.le,fun m => (l.ne m).elim⟩
  exact ⟨le_rfl,fun _ => l⟩

theorem Edge.child {u : List Item} (p : ∀ a ∈ u, (ofLex a).1 < z) : Edge z (entry z ground :: u) := by
  intro a i
  rcases List.mem_cons.mp i with rfl|i
  · exact le_rfl
  exact Prod.Lex.le_iff.mpr (.inl (p _ i))

theorem Edge.exit {u : List Item} (p : ∀ a ∈ u, (ofLex a).1 < z) : Edge z u :=
  fun a i => Prod.Lex.le_iff.mpr (.inl (p a i))

def Other (u : List Item) := (∃ a ∈ u, secondRow < (ofLex a).2) ∨ ∀ a ∈ u, (ofLex a).2 < secondRow

theorem paid (b : A secondRow 2 x) :
    ∃ i g, RecAt (col A x) g i ∧ secondRow ≤ g := by
  obtain ⟨a,_,h,m⟩ := last_on (P:=fun i => A secondRow i x) ⟨2,Table.lt b,b⟩
  obtain ⟨g,q,v⟩ := record_of_paid (A.fits x) (show Pays (col A x) secondRow a from
    ⟨h,fun ⦃_⦄ w => m _ (Table.lt w) w⟩)
  exact ⟨a,g,q,v⟩

theorem other (e : Other (records A x)) (b : A secondRow 2 x) (c : Ceiling A x secondRow) : False := by
  rcases e with ⟨a,y,v⟩|u
  · exact v.not_ge (c ((has _).mp y).bit)
  obtain ⟨i,g,q,v⟩ := paid b
  exact v.not_gt (u (entry i g) ((has _).mpr q))

/-- Only records at B or higher are relevant. -/
def Inside (A : Table) (z n : ℕ) := ∀ x, z < x → x < n → ∀ a ∈ records A x,
  secondRow ≤ (ofLex a).2 → z ≤ (ofLex a).1

theorem Inside.chain (u : Inside A z n) (v : 2 < z) (l : z < x) (r : x < n)
    (b : A secondRow 2 x) : A secondRow z x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    obtain ⟨i,g,q,p⟩ := paid b
    have h : z ≤ i := u x l r (entry i g) ((has _).mpr q) p
    rcases h.eq_or_lt with rfl|h
    · have a := (Table.branch q.bit v p).mp b
      exact Table.lower q.bit (Loc.of_bit ((Table.branch a (by decide : secondRow.q < 2) le_rfl).mpr
        ((Table.loc a).source (by decide)))) p
    have y := Table.lt q.bit
    exact (Table.branch q.bit h p).mpr (ih i y h (y.trans r) ((Table.branch q.bit (v.trans h) p).mp b))

theorem Inside.excludes (u : Inside A z n) (o : A.Ordered) (v : 2 < z) (l : z < x) (r : x < n)
    (c : Ceiling A z secondRow) (a : LastReturn A 2 x) (b : A secondRow 2 x) : False := by
  have p := u.chain v l r b
  obtain ⟨_,_,_,h,w,e⟩ := a.diff o v l
  exact e ((Table.branch p h (c w)).mpr w)

def Copied (s t : Expr) (d k : ℕ) :=
  ∀ i, i < k → records (code s) (2+d+1+i) = (records (code t) (3+i)).map (moved 2 d)

theorem Copied.rehang (p : Copied s t d k) : Rehang s t d k := by
  intro x l r
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ x)
  rw [show 3+i+d = 2+d+1+i by omega];exact p i (by omega)

theorem Copied.inside {H : Letter.Word} (p : Copied s t d k) (w : Written s H) :
    Inside (code s) (2+d) (2+d+1+k) := by
  intro x l r a m _
  have y := w.later (show 2 < x by omega) ((has _).mp m)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2+d+1 ≤ x by omega)
  rw [p i (by omega)] at m
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
  change 2 ≤ push 2 d (ofLex b).1 at y
  change 2+d ≤ push 2 d (ofLex b).1
  by_cases h : 2 ≤ (ofLex b).1
  · rw [push_right _ h];omega
  rw [OneY.Normalization.push_left _ (by omega : (ofLex b).1 < 2)] at y
  omega
end R5ZFrontYEntries

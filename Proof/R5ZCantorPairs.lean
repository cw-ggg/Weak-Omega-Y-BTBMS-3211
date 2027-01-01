import R5ZCantorExchange
/-! A two-parameter family whose outer exponent has two fixed-point terms. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Cantor.Pairs
open OmegaY.Expansion.Dynamics (Expr GeneratedExpr)
open OmegaY.Normalization (generated_rank rank)
open OmegaY.PTO (rho root b child)
open R5PointWeak (seed_fixed)
open R5Z.Roots (raw)
open R5TriProbe (L)
open Ordinal hiding zero
open scoped Ordinal
open Weak (Word)
open Form
variable {j k : ℕ}

def seed (k : ℕ) : Word := [1,k+3]
def word (k j : ℕ) : Word := [1,k+3,2,j+5]

theorem generated (le : j ≤ k) : ∃ x : GeneratedExpr, raw x = word k j := by
  let y := child (R5PointWeak.y (k+1)) 1
  have e : raw y = (1 :: [k+3,2]) ++ [k+5] := by
    rw [raw,show y = _ from rfl,R5PointWeak.Seam.first (Nat.succ_pos k)]
    rfl
  obtain ⟨v,z,w⟩ := R5PointWeak.decrease (u:=[k+3,2]) (m:=k+5) (t:=j+5)
    (s:=y.val) e (by omega) (by omega)
  obtain ⟨n,m⟩ := y.property
  exact ⟨⟨v,⟨n,m.trans z⟩⟩,w⟩

theorem epsilon (k : ℕ) : Letter.Epsilon (root (k+1)).val :=
  ⟨(root (k+1)).property,by rw [generated_rank];exact seed_fixed _⟩

theorem value (le : j ≤ k) (small : StrongRun.strong (seed j) = [1,2,j+5]) :
    ∃ x : GeneratedExpr, raw x = word k j ∧ rho x = ω ^ (b (k+1) + b (j+1)) := by
  obtain ⟨x,e⟩ := generated le
  have h : R5Global.Atom (raw x) := by rw [e];simp [word,R5Global.Atom]
  obtain ⟨a,u,r,w,_,_,v⟩ := Roots.cut (x:=x) (j:=2) h (by decide)
    (by change 2 ≤ (raw x).length;rw [e];exact Nat.le_add_right _ 2)
    (by change ∀ m : 2 < (raw x).length, (raw x)[2] = 2;rw [e];intro;rfl)
  rw [e] at r w
  have r' : a = root (k+1) := Roots.raw_injective r
  obtain ⟨t,c,_,_,g⟩ := Weak.strong_ok (epsilon j)
  have eq : u = t := Subtype.ext (w.trans (small.symm.trans c))
  have z : rank u = b (j+1) := by rw [eq,← OmegaY.Normalization.position];exact congrArg (fun i : GeneratedExpr => rho i) (Subtype.ext g)
  refine ⟨_,e,?_⟩
  rw [v,z,r',opow_add,seed_fixed,seed_fixed];rfl

def tower {α : Type} (s t : α) : Form α := more (more (atom s) (atom t)) zero

theorem score (k : ℕ) : Y.score (seed k) = b (k+1) := y_score (root (k+1))

theorem shape (le : j ≤ k) : Normal Y.score (tower (seed k) (seed j)) := by
  have q (i : ℕ) : Normal Y.score (atom (seed i)) := .leaf (by rw [score,seed_fixed])
  have h : Y.score (seed j) ≤ Y.score (seed k) := by
    rw [score,score]
    by_contra! l
    exact (show seed j ≤ seed k from by
      simp only [seed,← not_lt,List.cons_lt_cons_iff]
      simp;omega).not_gt ((R5Global.less (root (k+1)) (root (j+1))).mp l)
  refine .add (.add (q _) (q _) ?_ (by simp)) .empty (fun _ m => (List.not_mem_nil m).elim) (by simp)
  intro u m;obtain rfl := List.mem_singleton.mp m;exact h

theorem evaluated (k j : ℕ) : val Y.score (tower (seed k) (seed j)) =
    ω ^ (b (k+1) + b (j+1)) := by
  simp only [tower,val_more,val_zero,val_atom,score,seed_fixed,add_zero]

theorem convert_seed (k : ℕ) : Compare.reference.toOrdinary (seed k) = some (L k) := by
  apply (Compare.graph _ _).mpr
  exact .inr (.inl ((Compare.local_iff _ _).mpr (.inr (.inl (Scale.formula _).1))))

theorem translate_tower (k j : ℕ) :
    run Compare.reference.toOrdinary 3 (tower (seed k) (seed j)) = some (tower (L k) (L j)) := by
  refine run_more.mpr ⟨_,_,run_more.mpr ⟨_,_,leaf.mpr ⟨_,convert_seed k,rfl⟩,
    leaf.mpr ⟨_,convert_seed j,rfl⟩,rfl⟩,?_,rfl⟩
  rfl

def forest (k j : ℕ) := BT.writeAt 3 (tower (L k) (L j))

theorem translated (le : j ≤ k) (small : StrongRun.strong (seed j) = [1,2,j+5]) :
    R5Translator.Succeeds Exchange.reference (word k j,forest k j) := by
  obtain ⟨x,w,v⟩ := value le small
  have same := Normal.unique Y.identify (Weak.decompose_rank x).1 (shape le)
    (((Weak.decompose_rank x).2.trans v).trans (evaluated k j).symm)
  have h : run Compare.reference.toOrdinary (Weak.decompose (raw x)).budget
      (Weak.decompose (raw x)).term = some (tower (L k) (L j)) := by
    have u := (Weak.decompose (raw x)).bound
    rw [same] at u ⊢
    exact enough (translate_tower _ _) u
  obtain ⟨t,p,q⟩ := change_iff.mpr h
  have ok := (pair Compare.reference (translate_tower k j)).1.mp (shape le)
  obtain ⟨a,e,r⟩ := BT.write ok 3 (by exact le_rfl)
  obtain ⟨b,f,u⟩ := BT.output t (by rw [q];exact ok)
  have eq : b = a := B.unique (u.trans ((congrArg (val B.score) q).trans r.symm))
  apply R5Translator.success
  change Exchange.toOrdinary Compare.reference (word k j) = some (forest k j)
  rw [← w,Exchange.weak_ok,BT.toB,p,Option.map_some,f,eq,forest,e]

end R5Z.Cantor.Pairs

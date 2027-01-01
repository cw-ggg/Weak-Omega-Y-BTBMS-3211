import R5ZCantorFive
import R5ZStrongSeed
/-! The exact four-digit window for two nonzero epsilon terms. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Cantor.Pairs
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.Normalization (rank generated_rank)
open OmegaY.PTO (rho b root)
open R5PointWeak (seed_fixed)
open R5Z.Roots (raw)
open R5Translator (Succeeds)
open R5TriProbe (L R)
open Ordinal hiding zero
open scoped Ordinal
variable {j k : ℕ}

theorem window (le : j ≤ k) : Succeeds Exchange.reference (word k j,forest k j) :=
  translated le (StrongRun.strong_seed j)

theorem price {x : GeneratedExpr} (e : raw x = word k j) :
    rho x = ω ^ (b (k+1) + b (j+1)) := by
  have h : R5Global.Atom (raw x) := by rw [e];simp [word,R5Global.Atom]
  obtain ⟨a,u,r,w,_,_,v⟩ := Roots.cut (x:=x) (j:=2) h (by decide)
    (by change 2 ≤ (raw x).length;rw [e];exact Nat.le_add_right _ 2)
    (by change ∀ m : 2 < (raw x).length, (raw x)[2] = 2;rw [e];intro;rfl)
  rw [e] at r w
  have r' : a = root (k+1) := Roots.raw_injective r
  have z : rank u = b (j+1) := (StrongRun.seed_spec w).2.2.2.2
  rw [v,z,r',opow_add,seed_fixed,seed_fixed];rfl

theorem exact_window : (∃ x : GeneratedExpr, raw x = word k j) ↔ j ≤ k := by
  refine ⟨?_,generated⟩
  rintro ⟨x,e⟩
  by_contra! l
  have w : b (k+1) < b (j+1) := (R5Global.less (root (k+1)) (root (j+1))).mpr (by
    change seed k < seed j
    simp [seed,List.cons_lt_cons_iff,l])
  have n : IsPrincipal (· + ·) (b (j+1)) := by
    rw [← seed_fixed j];exact isPrincipal_add_omega0_opow _
  have a := price e
  rw [n.add_eq_right w,seed_fixed] at a
  have t : x = root (j+1) := Y.unique a
  have y : seed j = word k j := (congrArg raw t.symm).trans e
  simp [seed,word] at y

theorem image (j k : ℕ) (z : BTBMS.Forest) :
    Exchange.reference.toOrdinary (word k j) = some z ↔ j ≤ k ∧ z = forest k j := by
  constructor
  · intro h
    obtain ⟨x,_,e,_,_⟩ := Exchange.reference.sound h
    have r := exact_window.mp ⟨x,e⟩
    exact ⟨r,Option.some.inj (h.symm.trans (window r).1)⟩
  rintro ⟨h,rfl⟩;exact (window h).1

open R5ZFan (separate rootBT power combine)
open R5Series.Figure.Gate (placeB fill)
open R5Series.Figure.Gate.Fall (powerB)
open R5ZCheck.Outer (components)
open BTBMS (Forest Tree)

theorem deep (k : ℕ) : ∃ a : R5WReselectReview.Cut, a.val.val = L k ∧
    R5Global.Layers.Eps.DeepB a ∧ a.val.val ≠ rootBT := by
  obtain ⟨y,a,p,q,r⟩ := Scale.seed k
  have h : y = root (k+1) := Roots.raw_injective p
  have f : ω ^ R a = R a := by rw [← r,h];exact seed_fixed k
  have g := (R5ZFan.leaf_iff _).mpr f
  exact ⟨_,q,(R5ZFan.strong_raw _).mp g.1,g.2⟩

theorem attach (k j : ℕ) : forest k j = powerB (L k) (L j) := by
  obtain ⟨x,e,p,d⟩ := deep k
  obtain ⟨y,v,q,_⟩ := deep j
  obtain ⟨z,g⟩ := R5ZFan.zero_exists
  have t := R5ZFan.separate_powerB p z
  rw [g,show powerB x.val.val .empty = x.val.val by
    rw [powerB,placeB,List.take_length];change Tree.node (x.val.val.cols ++ []) = _
    rw [List.append_nil];cases x.val.val;rfl] at t
  rw [forest_eq,← e,← v,power,if_neg (by rw [e];simp [R5Global.plus,L,Tree.cols,Tree.empty]),R5ZFan.components_plus p.1 y]
  simp only [List.headD_cons,List.tail_cons,t,ne_eq,d,not_false_eq_true,and_self,↓reduceIte]
  rw [R5ZFan.combine_components]

def group (u m : ℕ) : BTBMS.Column :=
  [(u,.node (List.replicate m [(u+1,.empty),(u+1,.empty)] ++ [[(u+1,.empty)]]))]

def display (k j : ℕ) : Forest := .node [[],group 0 k,[(0,.empty)],group 2 j]

theorem spelled (k j : ℕ) : forest k j = display k j := by
  rw [attach,powerB,placeB,List.take_length]
  simp only [L,R5TriProbe.pairs,BTBMS.Scan.shift,Tree.map,Tree.cols,BTBMS.Scan.treeMapCols_eq_map,
    BTBMS.Scan.treeMapCol_eq_map,List.map_cons,List.map_nil,List.map_append,List.map_replicate]
  rfl

theorem result (h : j ≤ k) : Succeeds Exchange.reference ([1,k+3,2,j+5],display k j) :=
  spelled k j ▸ window h

end R5Z.Cantor.Pairs

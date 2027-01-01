import R5ZCantorSize
import R5ZFanFuel
/-! Ordinary `cnf`. Each recursive call works on strictly shorter components,
even in the branch where the logarithm has the same total width. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Cantor.BT
open BTBMS (Forest)
open R5ZFan (raw logB log_spec log_leaf leaf_iff component_width log_width decompose)
open R5ZCheck.Outer (components)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal hiding zero
open scoped Ordinal

def piece (recur : Forest → Sized Forest) (x : Forest) : Sized Forest :=
  let u := logB x
  if u = x then Sized.single x else recur u

def stage (recur : Forest → Sized Forest) (x : Forest) : Sized Forest :=
  Sized.collect ((components x).map (piece recur))

def readAt : ℕ → Forest → Sized Forest :=
  Nat.rec (motive:=fun _ => Forest → Sized Forest) (fun _ => Sized.nil) (fun _ => stage)

def cnf (x : Forest) := readAt x.cols.length x

def Fits (n : ℕ) (x : Cut) := ∀ f ∈ components x.val.val, f.cols.length ≤ n

def Correct (n : ℕ) (x : Cut) := Normal B.score (readAt n x.val.val).term ∧
    val B.score (readAt n x.val.val).term = R x

theorem each {n : ℕ} (ih : ∀ x : Cut, Fits n x → Correct n x)
    (a : Cut) (h : R5Global.Ordinary.Clean a) (w : a.val.val.cols.length ≤ n+1) :
    Normal B.score (piece (readAt n) a.val.val).term ∧
    ω ^ val B.score (piece (readAt n) a.val.val).term = R a := by
  simp only [piece]
  split
  · next eq =>
    have f := (leaf_iff a).mp ((log_leaf h).mp eq)
    change Normal B.score (.atom a.val.val) ∧ ω ^ B.score a.val.val = R a
    have r : ω ^ B.score a.val.val = R a := by rw [b_score,f]
    exact ⟨.leaf (r.trans (b_score a).symm),r⟩
  · next ne =>
    obtain ⟨t,j,k⟩ := log_spec h
    have small : Fits n t := by
      intro f m
      rw [← j] at m
      exact Nat.le_of_lt_succ ((log_width h ne m).trans_le w)
    obtain ⟨legal,e⟩ := ih t small
    rw [j,e]
    exact ⟨legal,k⟩

theorem correct (n : ℕ) (x : Cut) (w : Fits n x) : Correct n x := by
  induction n generalizing x with
  | zero =>
    have e : components x.val.val = [] := by
      by_contra h
      obtain ⟨f,m⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨a,rfl,c,_⟩ := R5ZFan.components_valid x _ m
      exact (R5ZFan.width_pos (R5Global.Ordinary.positive c)).not_ge (w _ m)
    exact ⟨.empty,((R5ZFan.components_empty _).mp e).symm⟩
  | succ n ih =>
    obtain ⟨xs,parts,clean,sorted,sum⟩ := decompose x
    let name (a : Cut) := (piece (readAt n) a.val.val).term
    have facts (a : Cut) (m : a ∈ xs) : Normal B.score (name a) ∧ ω ^ val B.score (name a) = R a :=
      each ih a (clean a m) (w _ (parts ▸ List.mem_map_of_mem (f := raw) m))
    have same : (readAt (n+1) x.val.val).term = number (xs.map name) := by
      change (Sized.collect ((components x.val.val).map (piece (readAt n)))).term = _
      rw [Sized.form,← parts,List.map_map,List.map_map];rfl
    have legal := List.forall_mem_map.mpr (fun a m => (facts a m).1)
    have desc : (xs.map name).Pairwise (fun a b => val B.score b ≤ val B.score a) := by
      rw [List.pairwise_map]
      exact sorted.imp_of_mem fun {a b} ma mb le => (opow_le_opow_iff_right one_lt_omega0).mp
        (by rw [(facts b mb).2,(facts a ma).2];exact le)
    obtain ⟨ok,rank⟩ := normal_number (xs.map name) legal desc
    simp only [List.map_map,Function.comp_def] at rank
    rw [List.map_congr_left (g:=R) (fun a m => (facts a m).2)] at rank
    rw [Correct,same]
    exact ⟨ok,rank.trans sum.symm⟩

theorem read (x : Cut) : Normal B.score (cnf x.val.val).term ∧
    val B.score (cnf x.val.val).term = R x := correct _ x (fun _ h => component_width h)

end R5Z.Cantor.BT

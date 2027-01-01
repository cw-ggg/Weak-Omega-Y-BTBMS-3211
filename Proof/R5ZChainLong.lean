import R5ZChainLeaf
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

namespace Path
open R5PointAnchor (child Live)
open R5TriProbe (R follow follow_cons)
open R5WReselectReview (Cut point)
open R5WEqualityWindow (atTerm termRank)
open R5ZCheck.Chain (actual)
open Ordinal

def step (x : Cut) (bs : List ℕ) := bs.foldl child x

def tiers (e : ℕ) (bs : List ℕ) : List ℕ :=
  bs.zipIdx.flatMap (fun p => List.replicate p.1 (e-1-p.2))

theorem layers (e b : ℕ) (bs : List ℕ) :
    tiers (e+1) (b::bs) = List.replicate b e ++ tiers e bs := by
  rw [tiers,tiers,List.zipIdx_cons,List.flatMap_cons,List.zipIdx_succ,List.flatMap_map]
  congr 2
  funext p;rcases p with ⟨x,i⟩;dsimp;rw [show e-(i+1) = e-1-i by omega]

theorem run (x : Cut) (bs : List ℕ) : follow x.val.val bs = some (step x bs).val.val := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => rw [follow_cons,R5PointAnchor.expand,Option.bind_some,ih];rfl

theorem formula (x : Cut) (ds bs : List ℕ) (e : ℕ) (h : x.val.val = R5ZCheck.Chain.ordinary ds e)
    (b : bs.length ≤ e) : (step x bs).val.val =
    R5ZCheck.Chain.ordinary (ds ++ tiers e bs) (e-bs.length) := by
  induction bs generalizing ds e x with
  | nil => simpa [step,tiers] using h
  | cons i bs ih =>
    cases e with
    | zero => simp at b
    | succ e =>
      rw [layers,List.length_cons,Nat.succ_sub_succ_eq_sub,← List.append_assoc]
      exact ih _ _ _ (actual x ds e i h) (by simpa using b)

theorem full (d : ℕ) (bs : List ℕ) (l : bs.length ≤ d+1) :
    follow point.val (d::bs) = some (R5ZCheck.Chain.ordinary (tiers (d+1) bs) (d+1-bs.length)) := by
  rw [follow_cons,R5WEqualityWindow.expand,Option.bind_some]
  change follow (atTerm d).val.val bs = _
  rw [run,formula _ _ _ _ (exact_term d) l,List.nil_append]

theorem active {x : Cut} {ds : List ℕ} {e : ℕ} (h : x.val.val = R5ZCheck.Chain.ordinary ds e) :
    Live (R5PointAnchor.code x) := by
  rw [R5PointAnchor.code,h,R5ZCheck.Chain.encoded];exact ⟨_,_,_,_,rfl⟩
end Path
end
end R5ZChain

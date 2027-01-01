import R5ZEvenFamilyLocal
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZEvenFamily
open R5Z R5Z.Fee R5Z.Outer R5ZStableScanY R5ZZoneYRun R5ZHeadWF R5ZStableY
open R5Z.Fee.Pieces.Forest.Relative.Cert (bit)
open R5Z.Letter.SupportY (owner)
open R5ZStableEntryY (candidate)
open R5Z.Cantor.Queries (Fixed weak)
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)

theorem no_names (n : ℕ) : names (head n) = [] := by
  have tail (k : ℕ) (pre : Y) (h : owner pre 13 = some 8) :
      values (sweep false k pre (List.replicate k 13)) = [] := by
    induction k generalizing pre with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,sweep_cons,h]
      apply ih
      simp [owner,List.reverse_append,show pre.reverse.find? (· < 13) = some 8 from h]
  rw [head,names,at_four,List.length_cons,List.length_replicate,sweep_cons]
  exact tail n [1,2,4,8] rfl

theorem good (n : ℕ) : Outer.Y.good Outer.Y.initial (head n).tail := by
  have tail (k : ℕ) (c : Outer.Y.State) (h : Outer.Y.owner 13 c.rev = 8) :
      Outer.Y.good c (List.replicate k 13) := by
    induction k generalizing c with
    | zero => trivial
    | succ k ih =>
      have t : Outer.Y.delta c 13 = 0 ∨ Outer.Y.delta c 13 = 5 := by
        rw [Outer.Y.delta,h];split <;> simp
      rw [List.replicate_succ,Outer.Y.good]
      refine ⟨by decide,by omega,by omega,ih _ ?_⟩
      change Outer.Y.owner 13 (13 :: c.rev) = 8
      rw [Outer.Y.owner_cons,if_neg (lt_irrefl _),h]
  change Outer.Y.good _ (8 :: List.replicate n 13)
  rw [Outer.Y.good]
  exact ⟨by decide,by decide,fun _ => by decide,tail _ _ rfl⟩

theorem permission (n : ℕ) : yFace.Fin (head n) ∧ stable (head n) = true ∧ supportLeaves (head n) = [] := by
  obtain ⟨s,e,b,_⟩ := native n
  have l := relative e b
  have a : ∀ x ∈ (8 :: List.replicate n (13 : ℕ)), 7 < x := by
    intro x m
    rcases List.mem_cons.mp m with rfl|u
    · decide
    rw [(List.mem_replicate.mp u).2];decide
  have r : RealHead (head n) := ⟨⟨⟨_,rfl,fun x m => lt_trans (by decide) (a x m)⟩,s,e,
    fun _ _ _ h => l (by omega)⟩,_,rfl,fun x m => lt_trans (by decide) (a x m)⟩
  have t : supportLeaves (head n) = [] := by rw [supportLeaves,no_names];rfl
  refine ⟨⟨r,?_⟩,(candidate r).mpr ⟨by simp [head],good n⟩,t⟩
  intro x m
  change x ∈ supportLeaves (head n) at m
  rw [t] at m;contradiction

theorem external (n : ℕ) :
    (∃ s : Expr, s.val = original n ∧ Letter.Epsilon s ∧ Letter.Entry s [head n]) ∧
    Cantor.Weak.valid (original n) = true ∧ Fixed Cantor.Y (original n) ∧
    LetterRun.entry (original n) = [head n] ∧ YRestore.read? [head n] = some (original n) := by
  obtain ⟨s,e,b,_⟩ := native n
  have f := (permission n).1
  obtain ⟨v,i,_,_,r,_,_,_,c,d⟩ := R5ZEvenY.direct (w:=head n) e f.1.1.1 (relative e b)
  have k := (recoverY f).1
  rw [c] at k
  rw [←e]
  exact ⟨⟨s,rfl,v,i⟩,(Cantor.Weak.valid_iff _).mpr ⟨⟨s,v.1⟩,rfl⟩,k,r,d⟩

theorem single (n : ℕ) : R5ZFullPairRank.Single (original n) (head n) := by
  obtain ⟨_,_,a,b,_⟩ := external n
  obtain ⟨f,h,k⟩ := permission n
  exact ⟨a,b,f,h,k⟩
end R5ZEvenFamily

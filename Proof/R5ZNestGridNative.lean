import R5ZNestGridReturns
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
namespace R5ZNestGrid
open R5Z R5Z.Fee R5Z.Outer R5ZStableScanY R5ZZoneYRun R5ZHeadWF R5ZStableY
open R5Z.Letter.SupportY (owner)
open R5ZStableEntryY (candidate)
open R5Z.Cantor.Queries (Fixed weak)
open R5ZSelfWriteY (from_rows cells)
open R5Z.Fee.Pieces.Forest.Relative.Cert (rest)
open OmegaY.Normalization.Scale Table Machine
open OmegaY.Expansion.Dynamics (Expr)

theorem native (n : ℕ) : ∃ s : Expr, s.val = fullHead (head n) ∧
    StrongRun.rows (quickInput s) = grid n ∧ Failure.Local (code s) 2 ∧ Letter.Relative s ∧
    after (code s) 2 = rest (cells (grid n)) (grid n).length 2 := by
  obtain ⟨g,a,b⟩ := ok n
  obtain ⟨s,e,r,l,z⟩ := from_rows g a
  obtain ⟨t,v,_,k,_⟩ := from_rows g b
  have eq : t = s := Subtype.ext (v.trans e.symm)
  subst t
  exact ⟨s,e.trans (decoded n),r,l,k,z⟩

theorem physical (n : ℕ) : StrongRun.rows (CrownThin.input (fullHead (head n))) = grid n := by
  obtain ⟨s,e,r,_⟩ := native n
  rw [←e];exact r

theorem no_names (n : ℕ) : names (head n) = [] := by
  have tail (k : ℕ) (pre : Y) (h : owner pre 28 = some 20) :
      values (sweep false k pre (List.replicate k 28)) = [] := by
    induction k generalizing pre with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,sweep_cons,h]
      apply ih
      simp [owner,List.reverse_append,show pre.reverse.find? (· < 28) = some 20 from h]
  rw [head,names,at_four,List.length_cons,List.length_cons,List.length_cons,List.length_replicate,sweep_cons]
  exact tail n [1,2,4,8,13,20] rfl

theorem good (n : ℕ) : Outer.Y.good Outer.Y.initial (head n).tail := by
  have tail (k : ℕ) (c : Outer.Y.State) (h : Outer.Y.owner 28 c.rev = 20) :
      Outer.Y.good c (List.replicate k 28) := by
    induction k generalizing c with
    | zero => trivial
    | succ k ih =>
      have t : Outer.Y.delta c 28 = 0 ∨ Outer.Y.delta c 28 = 8 := by
        rw [Outer.Y.delta,h];split <;> simp
      rw [List.replicate_succ,Outer.Y.good]
      refine ⟨by decide,by omega,by omega,ih _ ?_⟩
      change Outer.Y.owner 28 (28 :: c.rev) = 20
      rw [Outer.Y.owner_cons,if_neg (lt_irrefl _),h]
  change Outer.Y.good _ (8 :: 13 :: 20 :: List.replicate n 28)
  rw [Outer.Y.good,Outer.Y.good,Outer.Y.good]
  exact ⟨by decide,by decide,fun _ => by decide,by decide,by decide,fun _ => by decide,
    by decide,by decide,fun _ => by decide,tail _ _ rfl⟩

theorem permission (n : ℕ) : yFace.Fin (head n) ∧ stable (head n) = true ∧ supportLeaves (head n) = [] := by
  obtain ⟨s,e,_,l,_⟩ := native n
  have a : ∀ x ∈ (8 :: 13 :: 20 :: List.replicate n (28 : ℕ)), 7 < x := by
    intro x m
    simp only [List.mem_cons,List.mem_replicate] at m;omega
  have r : RealHead (head n) := ⟨⟨⟨_,rfl,fun x m => lt_trans (by decide) (a x m)⟩,s,e,l⟩,
    _,rfl,fun x m => lt_trans (by decide) (a x m)⟩
  have t : supportLeaves (head n) = [] := by rw [supportLeaves,no_names];rfl
  refine ⟨⟨r,?_⟩,(candidate r).mpr ⟨by simp [head],good n⟩,t⟩
  intro x m
  change x ∈ supportLeaves (head n) at m
  rw [t] at m;contradiction

theorem external (n : ℕ) :
    (∃ s : Expr, s.val = fullHead (head n) ∧ Letter.Epsilon s ∧ Letter.Entry s [head n]) ∧
    Cantor.Weak.valid (fullHead (head n)) = true ∧ Fixed Cantor.Y (fullHead (head n)) ∧
    LetterRun.entry (fullHead (head n)) = [head n] ∧
    CrownThin.crown (fullHead (head n)) = fullHead (head n) ∧
    YRestore.read? [head n] = some (fullHead (head n)) := by
  obtain ⟨s,e,_,_,l,_⟩ := native n
  have f := (permission n).1
  obtain ⟨v,i,_,_,r,_,_,u,c,d⟩ := R5ZEvenY.direct (w:=head n) e f.1.1.1 l
  have k := (recoverY f).1
  rw [c] at k
  rw [←e]
  exact ⟨⟨s,rfl,v,i⟩,(Cantor.Weak.valid_iff _).mpr ⟨⟨s,v.1⟩,rfl⟩,k,r,u,d⟩

theorem single (n : ℕ) : R5ZFullPairRank.Single (fullHead (head n)) (head n) := by
  obtain ⟨_,_,a,b,_⟩ := external n
  obtain ⟨f,h,k⟩ := permission n
  exact ⟨a,b,f,h,k⟩
end R5ZNestGrid

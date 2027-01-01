import R5ZRenameBTFullLaw

/-! 普通双裸块在整片保序换名下封闭。 -/
set_option maxHeartbeats 1800000
namespace R5ZRenameBTFull
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZRenameBT
open R5Z.Cantor
open R5Z.Cantor.Codec (forests)

variable {S : List Forest} {f : R5ZRenameBT.Map} {x y : Forest} {xs : List Forest}

theorem genuine (S : List Forest) (f : R5ZRenameBT.Map) : Genuine (Related S f) := by
  rintro _ _ ⟨⟨i,rfl⟩,⟨j,rfl⟩,_⟩
  exact ⟨i.val.property,j.val.property⟩

theorem automatic_local (u : Supplied x) (v : Table.Valid B.score S) (h : On S f) (r : Result S f x y) :
    Local y := aligned_local u r.aligned (fun _ _ _ _ p q => Related.lt h v p q) (genuine S f)

theorem supplied (u : Supplied x) (v : Table.Valid B.score S) (h : On S f) (r : Result S f x y) :
    Supplied y := (r.relative v h u).mpr (automatic_local u v h r)

theorem real (u : RealHead x) (v : Table.Valid B.score S) (h : On S f) (r : Result S f x y) :
    RealHead y := ⟨supplied u.1 v h r,(shape r u.1.1).2 u.2⟩

theorem renamed (u : Supplied x) (h : On (atoms x) f) :
    ∃ y, Result (atoms x) f x y ∧ Supplied y ∧ (RealHead x → RealHead y) := by
  obtain ⟨y,r,_,k,g⟩ := R5ZRenameBT.renamed u h
  have l := automatic_local u (valid (R5ZBTMaterial.standard u)) h r
  exact ⟨y,r,k.mpr l,fun v => (g v).mpr l⟩

theorem run (u : Supplied x) (h : On (atoms x) f) (e : R5ZZoneBTRun.rename f x = some y) :
    Supplied y ∧ (RealHead x → RealHead y) := by
  obtain ⟨_,r,j⟩ := renamed u h
  rw [← Option.some.inj (r.run.symm.trans e)];exact j

theorem real_renamed (u : RealHead x) (h : On (atoms x) f) :
    ∃ y, R5ZZoneBTRun.rename f x = some y ∧ RealHead y := by
  obtain ⟨y,r,_,t⟩ := renamed u.1 h
  exact ⟨y,r.run,t u⟩

theorem common (u : Supplied x) (w : Supplied y) (h : On (joint x y) f) :
    ∃ a b, Result (joint x y) f x a ∧ Result (joint x y) f y b ∧ Cmp x y a b ∧
      Supplied a ∧ Supplied b ∧ (RealHead x → RealHead a) ∧ (RealHead y → RealHead b) := by
  obtain ⟨a,b,p,q,c⟩ := R5ZRenameBT.common u w h
  have v := joint_valid u w
  exact ⟨a,b,p,q,c,supplied u v h p,supplied w v h q,fun t => real t v h p,fun t => real t v h q⟩

theorem compressed (u : Supplied x) :
    ∃ y, lower x = some y ∧ Supplied y ∧ Image [y] ∧ strictSupport y = [] ∧
      (RealHead x → RealHead y) := by
  obtain ⟨y,e,r,_,_,_,_,_,_,_,k,i,s,w⟩ := R5ZRenameBT.compressed u
  have v := valid (R5ZBTMaterial.standard u)
  have l := automatic_local u v (On.low v) r
  exact ⟨y,e,k.mpr l,i.mpr l,s l,fun t => (w t).mpr l⟩

theorem word (u : ∀ x ∈ xs, Supplied x) (o : Desc xs) (n : xs ≠ []) :
    let S := book xs
    ∃ ys, xs.mapM (R5ZZoneBTRun.rename (forests.low S)) = some ys ∧
      List.Forall₂ (Result S (forests.low S)) xs ys ∧ Desc ys ∧ R5ZBTMaterial.TableTest ys ∧ Image ys := by
  obtain ⟨ys,e,p,d,t,k⟩ := R5ZRenameBT.relative_word u o n
  refine ⟨ys,e,p,d,t,k.mpr ?_⟩
  intro y m
  obtain ⟨x,j,r⟩ := Table.memberRight p m
  exact automatic_local (u _ j) (book_valid u) (On.low (book_valid u)) r

theorem named_word (u : ∀ x ∈ xs, Supplied x) (o : Desc xs) (n : xs ≠ []) (h : On (book xs) f) :
    ∃ ys, xs.mapM (R5ZZoneBTRun.rename f) = some ys ∧
      List.Forall₂ (Result (book xs) f) xs ys ∧ Desc ys ∧ (∀ y ∈ ys, Supplied y) ∧
      (Image ys ↔ R5ZBTMaterial.TableTest ys) := by
  have v := book_valid u
  obtain ⟨ys,e,p⟩ := R5ZRenameBT.parallel u (fun _ m => book_sub m) v h
  have d := (descending v h p).mp o
  have a : ∀ y ∈ ys, Supplied y := by
    intro y m
    obtain ⟨x,j,r⟩ := Table.memberRight p m
    exact supplied (u _ j) v h r
  refine ⟨ys,e,p,d,a,?_⟩
  cases ys with
  | nil => cases p;contradiction
  | cons => rw [R5ZBTFirst.ordinary_image,and_iff_right d,and_iff_right a]
end R5ZRenameBTFull

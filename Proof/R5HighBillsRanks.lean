import R5HighBillsScore

/-! 强化 R5HighPrice.book，保留实票据段的精确编码与所选局部序的比较等式。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5HighBills
open OmegaY.PTO.Gap Thin Reduct HeadClock Function OneY.PairPTO.ACA Second
open HeadClock.OldDef (Base Obj)
open R5WChanges R5WPrices R5WChart R5WGoodPart R5HighPrice
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {R : RawModel (Tests B.V)} {K n : ℕ} {D : R5WCode.Decoder (K+1)}
  {A C J : Type} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : R5WKeys.Parts B.H A J} {F : Alphabet A C} {T : Table R D P F K n}
  {Y : Rows B.H} (a : Audit R D P F Y) (b : Letters P F) (e : Fin (K+2))

theorem exactBook (init : Initial a b e) : ∃ (G : Type) (_ : LinearOrder G)
    (L : R5WClock.LocalOrder B.H G) (w : Book b L),
    (∀ x, ∃ y, w.row y = a.tails x e ∧ L.code y = code a b e x) ∧
    (∀ y, ∃ s r, L.Table y s r) ∧ L.LECode = R5WGoodPart.LE a b e := by
  obtain ⟨G,ord,⟨o⟩⟩ := R5WGoodPart.order a e
  let c := code a b e ∘ o.rep
  have inj : Injective c := R5WGoodPart.inj a b e o
  have table (y : G) : ∃ s r : Old B.V,
      (∀ t, Mem (part B.V) t s ↔ Relation c t (c y)) ∧
      (∀ u v, Graph.Entry (part B.V) r u v ↔ Mem (part B.V) u s ∧ Mem (part B.V) v s ∧
        Relation c u v ∧ u ≠ v) ∧ SetRank.Min (part B.V) s r := by
    obtain ⟨s,r,p,q,m⟩ := init (o.rep y)
    simp only [relation a b e o] at p q
    exact ⟨s,r,p,q,m⟩
  have least (t : Old B.V) (sub : ∀ z, Mem (part B.V) z t → ∃ x, c x = z)
      (ne : ∃ z, Mem (part B.V) z t) :
      ∃ x, Mem (part B.V) (c x) t ∧ ∀ y, Mem (part B.V) (c y) t → ¬ y < x := by
    obtain ⟨z,hz⟩ := ne
    obtain ⟨y,rfl⟩ := sub z hz
    obtain ⟨s,r,p,q,m⟩ := table y
    obtain ⟨w,v⟩ := meet B.H s t
    obtain ⟨u,h,k⟩ := m w (fun _ a => ((v _).mp a).1)
      ⟨_,(v _).mpr ⟨(p _).mpr ⟨y,y,rfl,rfl,le_rfl⟩,hz⟩⟩
    obtain ⟨hs,ht⟩ := (v _).mp h
    obtain ⟨x,rfl⟩ := sub _ ht
    obtain ⟨i,j,ix,jy,l⟩ := (p _).mp hs
    obtain rfl := inj ix
    obtain rfl := inj jy
    refine ⟨i,ht,fun a ha g => ?_⟩
    have as' := (p _).mpr ⟨a,j,rfl,rfl,g.le.trans l⟩
    exact k _ ((v _).mpr ⟨as',ha⟩) ((q _ _).mpr ⟨as',hs,⟨a,i,rfl,rfl,g.le⟩,fun e => g.ne (inj e)⟩)
  let L : R5WClock.LocalOrder B.H G :=
    ⟨c,inj,(comparison a b e).congr (fun z => relation a b e o z.1 z.2),by
      intro y
      obtain ⟨s,_,p,_⟩ := table y
      exact ⟨s,fun x l => (p _).mpr ⟨x,y,rfl,rfl,l⟩⟩,least⟩
  refine ⟨G,ord,L,⟨_,row_inj a e o,o.lt,fun x => (exact_code a b e (o.rep x)).2⟩,?_,?_,?_⟩
  · intro x
    obtain ⟨y,h⟩ := o.onto x
    exact ⟨y,h,(code_eq a b e _ _).mpr h⟩
  · intro y
    obtain ⟨s,r,p,q,_⟩ := table y
    exact ⟨s,r,p,q⟩
  exact funext fun x => funext fun y => propext (relation a b e o x y).symm

theorem ranks (u : Actual T Y)
    (init : ∀ j : Fin (K+1), Initial u.audit b j.succ) :
    ∃ z : Ranks B.H C K, (∀ x : Y.Occ, T.covered z x.val.1 x.val.2) ∧
      ∀ (j : Fin (K+1)) (x : Y.Occ) (y : O B.H),
        Score (B:=B) (R5WGoodPart.LE u.audit b j.succ) (code u.audit b j.succ x) (obj B.H y) ↔
          z.rank j (T.segment x.val.1 x.val.2 j) = y := by
  choose G ord L w cover tab rel using fun j => exactBook _ b _ (init j)
  choose rep eq codeEq using cover
  obtain ⟨z,cov,_,price⟩ := u.prices w (fun j x => ⟨_,eq j x⟩) tab
  refine ⟨z,cov,fun j x y => ?_⟩
  obtain ⟨f,_,spec⟩ := R5WLogic.rank_of_tables (L j) (tab j)
  have paid := price j x (rep j x) ((eq j x).trans (u.tails x j))
  rw [← rel j,← codeEq j x,← (spec _ _).mp paid,← spec]
  rfl

end
end R5HighBills

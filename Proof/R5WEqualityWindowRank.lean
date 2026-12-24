import R5WEqualityWindowFS

/-! 由 3211 严格初段的良序直接计算各基本列项的严格初段序型。 -/
set_option autoImplicit false
namespace R5WEqualityWindow
open R5WReselectReview OmegaY.PTO Ordinal
noncomputable section

abbrev pred (x : BTBMS.Std) := Subrel BTBMS.Std.lt (fun y => BTBMS.Std.lt y x)
abbrev atTerm (n : ℕ) : Cut := ⟨term n,earlier n⟩
abbrev limitRank := rho3211 R5WEquality.wellOrder

/-- 在较大严格初段内按原森林嵌入，像恰为指定点的全部前驱。 -/
def segment {x y : BTBMS.Std} (h : BTBMS.Std.lt x y) : PrincipalSeg (pred x) (pred y) where
  toFun z := ⟨z.val,lt_trans z.property h⟩
  inj' _ _ e := Subtype.ext (congrArg (fun t : {u // BTBMS.Std.lt u y} => t.val) e)
  map_rel_iff' := Iff.rfl
  top := ⟨x,h⟩
  mem_range_iff_rel' z := by
    constructor
    · rintro ⟨u,rfl⟩
      exact u.property
    exact fun l => ⟨⟨z.val,l⟩,rfl⟩

local instance orderF : IsWellOrder Cut below := R5WEquality.wellOrder

theorem termWO (n : ℕ) : IsWellOrder _ (pred (term n)) :=
  (segment (earlier n)).toRelEmbedding.isWellOrder

/-- 直接在全标准域中取严格初段的序型。 -/
def termRank (n : ℕ) : Ordinal.{0} := @type _ (pred (term n)) (termWO n)

theorem rank_eq (n : ℕ) : termRank n = typein below (atTerm n) := by
  letI := termWO n
  exact (typein_top (segment (earlier n))).symm

theorem increasing : StrictMono termRank := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [rank_eq,rank_eq]
  exact (typein_lt_typein below).mpr (step n)

theorem bounded (n : ℕ) : termRank n < limitRank :=
  (rank_eq n).trans_lt (typein_lt_type below (atTerm n))

theorem exhaustion : (⨆ n, termRank n) = limitRank := by
  refine le_antisymm (Ordinal.iSup_le fun n => (bounded n).le) ?_
  apply le_of_forall_lt
  intro a ha
  obtain ⟨x,rfl⟩ := typein_surj below ha
  obtain ⟨n,_,_,l⟩ := cofinal x
  apply lt_of_lt_of_le _ (Ordinal.le_iSup _ n)
  rw [rank_eq]
  exact (typein_lt_typein below).mpr l

theorem supremum : (⨆ n, termRank n) = omegaType :=
  exhaustion.trans R5WEquality.equality.symm

/-- 任何较大良序初段中，同一标准式的位置都与它在原标准域的严格初段序型相同。 -/
theorem compatible {A : Type} {r : A → A → Prop} [IsWellOrder A r]
    (j : InitialSeg r BTBMS.Std.lt) (a : A) (w : IsWellOrder _ (pred (j a))) :
    @type _ (pred (j a)) w = typein r a := by
  letI := w
  let f : Subrel r (fun x => r x a) ↪r pred (j a) := {
    toFun := fun x => ⟨j x.val,j.map_rel_iff.mpr x.property⟩
    inj' := fun _ _ e => Subtype.ext (j.injective (congrArg Subtype.val e))
    map_rel_iff' := j.map_rel_iff }
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x,h⟩ := j.mem_range_of_rel (a := a) (b := y.val) y.property
    exact ⟨⟨x,j.map_rel_iff.mp (h.symm ▸ y.property)⟩,Subtype.ext h⟩
  exact (RelIso.ofSurjective f surj).symm.ordinalType_congr.trans (type_subrel r a)

/-- 只在接回旧接口时才引入截至 E 的良序。 -/
theorem legacy [IsWellOrder WeakE.Segment WeakE.prior] :
    (∀ n, termRank n = WeakE.rank (WeakE.layer n)) ∧ limitRank = WeakE.rank WeakE.stack :=
  ⟨fun n => compatible R4Validity.initial _ (termWO n),
    compatible R4Validity.initial _ R5WEquality.wellOrder⟩

end
end R5WEqualityWindow

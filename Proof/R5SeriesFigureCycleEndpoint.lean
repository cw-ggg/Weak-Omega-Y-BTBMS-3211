import R5SeriesFigureCycleTotal

/-! 实际上端点。紧邻特例的字面比较界在任一侧都不生成，真实母项恰落在后继指标上。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Cycle
open R5WReselectReview (Cut)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open Fall (Mark four)
open Wave (Real)
open R5Translator (EqualRank waves)
variable {K j r n m : ℕ} {p q s t : Data}

theorem to_crest (b : Mark K j r p s) (a : Real K t) (h : t.2 < (limit j r s).2) :
    t.1 < (crest s).1 ∧ t.2 < (crest s).2 := by
  obtain ⟨_,e⟩ := ordinary a
  obtain ⟨n,w⟩ := cofinal b e h
  exact ⟨(a.upper (blocks b n).matched.1 w).trans (inside b n).1,w.trans (inside b n).2⟩

theorem weak_crest (b : Mark K j r p s) : (∃ v : GeneratedExpr, v.val.val = (crest s).1) ↔ ¬Tight j r s := by
  constructor
  · rintro ⟨v,e⟩ h
    have a : Real K (raw v (R5WEquality.iso v)) := .inl ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso v).symm⟩
    have l := (compare b a).mp e.le
    exact (to_crest b a (l.trans_lt (early b h).2)).1.ne e
  intro h;obtain ⟨v,_,e,_⟩ := (delayed b h).upper;exact ⟨_,(congrArg Prod.fst e).symm⟩

theorem ordinary_crest (b : Mark K j r p s) : (∃ z : Cut, z.val.val = (crest s).2) ↔ ¬Tight j r s := by
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨v,rfl⟩ := R5WEquality.iso.surjective z
    exact possible b (.inl (show EqualRank (raw v (R5WEquality.iso v)).1 (raw v (R5WEquality.iso v)).2 from
      ⟨_,_,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso v).symm⟩)) e
  intro h;obtain ⟨_,z,e,_⟩ := (delayed b h).upper;exact ⟨_,(congrArg Prod.snd e).symm⟩

theorem split_limit (b : Mark K j r p s) (a : Real K t) (l : s.2 ≤ t.2) (h : t.2 < (limit j r s).2) :
    ∃! k : ℕ × ℕ, (point s k.1 k.2).2 ≤ t.2 ∧ t.2 < (four (point s k.1 k.2)).2 :=
  split b a l (to_crest b a h).2

theorem limit_exact (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) :
    let s := pack j r p q
    let t := limit j r s
    Success t ∧ (Wave.Success t ↔ Tight j r s) ∧ (Added t ↔ ¬ Tight j r s) ∧
      body t = (if Tight j r s then bump q else q) := by
  let s := pack j r p q
  have b := Fall.marked a g d.short l
  have f := (Shape.limit_at (δ:=false) a g d l).pair
  refine ⟨f,?_⟩
  by_cases h : Tight j r s
  · have c := under_bump a g d.short.1 l
    have k : limit j r s = pack j r p (bump q) := by rw [limit,if_pos h];exact second a g d.short l h
    have y : Wave.Shape K true (bump q) := by rw [tiny a d.short h];exact .base (Zero.Form.one _).bump
    have z : Wave.Success (limit j r s) := by rw [k];exact (Wave.Shape.port a g y c).pair
    refine ⟨iff_of_true z h,iff_of_false (fun v => Option.some_ne_none _ (z.1.symm.trans v.2.1)) (not_not.mpr h),?_⟩
    rw [k,if_pos h];exact (unpack a g d.short.bump.1 c).2.2.2.2.1
  have k : limit j r s = crest s := by rw [limit,if_neg h]
  have z : Added (limit j r s) := by rw [k];exact added_limit a g d l h
  refine ⟨iff_of_false (fun v => Option.some_ne_none _ (v.1.symm.trans z.2.1)) h,iff_of_true z h,?_⟩
  rw [k,if_neg h,(crest_known b h).body_eq];exact (unpack a g d.short.1 l).2.2.2.2.1

end R5Series.Figure.Gate.Cycle

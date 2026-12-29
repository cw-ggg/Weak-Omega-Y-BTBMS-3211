import R5HighLevelsKey
import R5HighPriceEvents
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace R5HighCheap
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighLevels R5HighUp
open R5WFreeze R5WKeys R5WChanges R5WInternal R5WPool R5WPrices Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons
variable {X : Ty} {v : Layout X} {i j : Fn X N} {x y : Fn X U}

theorem successor (h : Calc v i) : Calc v (fun m t => m.R.S (i m t)) :=
  Calc.apply Raw.PR.id.succ h

theorem numeral (v : Layout X) (k : ℕ) : Calc v (fun m _ => R5WRegister.num m.B.H k) := by
  induction k with
  | zero =>
    refine Read.congr (Calc.zero v) fun m t => ?_
    have e : m.R.zero = R5WRegister.num m.B.H 0 := by
      apply le_antisymm (R5WBlocks.zero_le m.R _)
      exact le_of_not_gt fun l => (PacketTower.zero m.B.H).choose_spec.2 m.R.zero.val
        (cast_order m.R m.e.X.names l)
    exact iff_of_eq (congrArg (· = t.2) e)
  | succ k ih =>
    exact Read.congr (successor ih) fun m t => iff_of_eq (congrArg (· = t.2) (bump_eq m.e.X.names m.R k))

theorem columns (p : At v x) : Calc v (fun m t => col m.R m.B.H (x m t)) :=
  by
    have h := Calc.apply (get_pr loc_pr.left.left loc_pr.right) (addr p)
    exact h

theorem capRead (d : ℕ) (p : At v x) :
    Calc v (fun m t => tapeCap m.R (baseAt m.R m.B.H (x m t)) d) :=
  Calc.apply (show Raw.PR R5WKeys.expr from compute_pr _ _) (Calc.apply (cap_pr d phys_pr) (addr p))

/-- 以本行的物理基址构造纯字，再用共同的冻结文本序比较。 -/
theorem above (d : ℕ) (p : At v x) (h : Calc v i) :
    Read v (fun m t => capText m.e.order (pureZero m.e.sound m.e.X.names) d ≤
      m.e.split.height (x m t) (i m t)) := by
  refine (texts p p (rises p h) (capRead d p)).neg.congr fun m t => ?_
  rw [m.e.complete.top,cap_equal m.e.sound m.e.X.names m.e.order _ (OldInduction.old m.B.H m.R.zero),not_lt]
  rfl

variable (K : ℕ)

theorem sizes (p : At v x) (h : Calc v i) :
    Calc v (fun m t => size m.R (decoderFor (K+1)) m.B.H (x m t) (i m t)) :=
  Calc.apply (maxima (decoderFor (K+1))).count_pr (((columns p).pair h).pair h)

theorem flagAt (h : Calc v i) (g : IsN v j) :
    Read v (fun m t => (maxima (decoderFor (K+1))).sees m.R (i m t) (j m t)) := by
  refine h.bind (p:=fun m t z => (maxima (decoderFor (K+1))).sees m.R z (j m t)) ?_
  exact test (maxima (decoderFor (K+1))).test (snd _ nat) (At.fst g nat)

/-- 归约词第 j 个保留字的物理位置。超出词长时读成前缀长度。 -/
theorem indices (p : At v x) (h : Calc v i) (g : Calc v j) :
    Calc v (fun m t => R5WPrices.index m.R (decoderFor (K+1)) m.B.H (x m t) (i m t) (j m t)) := by
  let D := decoderFor (K+1)
  have inp := ((columns p).pair h).fst nat
  have curr := Calc.var (snd v nat)
  have cnt := Calc.apply (maxima D).count_pr (inp.pair curr)
  have eq := (Cmp.numbers cnt (g.fst nat)).eq
  have good := (curr.lt (h.fst nat)).and ((flagAt K inp (snd v nat)).and eq)
  have inside := (g.lt (sizes K p h)).fst nat
  refine ((inside.and good).or (inside.neg.and h)).congr ?_
  rintro m ⟨t,s⟩
  change _ ↔ R5WPrices.index m.R D m.B.H (x m t) (i m t) (j m t) = s
  unfold R5WPrices.index
  split <;> rename_i l
  · have e := (R5WPrices.pos m.R D l).choose_spec
    refine ⟨fun w => ?_,fun q => .inl ⟨l,?_⟩⟩
    · obtain ⟨_,_,a,b⟩ := w.resolve_right fun q => q.1 l
      exact (maxima D).unique m.R ((sees ..).mpr e.2.1) a (e.2.2.trans b.symm)
    subst s
    exact ⟨e.1,(sees ..).mpr e.2.1,e.2.2⟩
  exact ⟨fun w => (w.resolve_left fun q => l q.1).2,fun e => .inr ⟨l,e⟩⟩

end
end R5HighCheap

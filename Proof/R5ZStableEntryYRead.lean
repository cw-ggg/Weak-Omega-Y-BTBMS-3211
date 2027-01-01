import R5ZStableEntryYSwap
import R5ZStableEntryYStop
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZStableEntryY
open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces R5Z.Failure R5Z.Outer R5Z.Failure.FeeStar
open R5Z.Letter.SupportY R5ZTreeY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZRaisedY
open OmegaY.Normalization Scale Table
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {x : ℕ} {w : Letter.Word}

/-- 每个物理根的完整首层。列号相对于补入 1、2 的原词。 -/
structure Root (s : Expr) (x : ℕ) : Prop where
  direct : Direct (code s) 2 x
  registered : (code s) publicRow 2 x
  trail : pathOf (code s) x = [2]
  position : positionOf (code s) x = 1
  peak : ∃ d, num s.val x = d + 8 ∧ (code s).Peak x (level d) 2 ∧
    rows (code s) x = (ground,2) :: (secondRow,2) :: events d ∧
    symbol s.val x = [Outer.entry 2 (level d)] ∧
    principal (code s) x = if d = 0 then none else some (2,level d)
  span : RootRange (code s) (symbol s.val x) x (ystop s.val x)
  cut : outerStop s.val x = priceStop (code s) x
  kind : outerPlus s.val x = true ↔ pricePlus (code s) x
  bounds : x < outerStop s.val x ∧ outerStop s.val x ≤ ystop s.val x ∧ ystop s.val x ≤ len s

theorem root (a : Input s) (r : Direct (code s) 2 x) (k : 7 < num s.val x) : Root s x := by
  have z := direct_public a r k
  have b := Fee.relative a.first
  obtain ⟨d,p⟩ := root_peak b (code_order _) r z
  obtain ⟨t,l,e,_⟩ := root_rows b (code_order _) z r
  have g := ystop_range (r.1.bound.trans_eq (code_n _))
  have c := cut_bound (code_order _) g
  rw [all_events b (code_order _) r p] at e
  exact ⟨r,z,t,l,⟨d,level_digit a r p,p,e,(symbol_eq _ _).trans (only_record r p),principal_eq r p⟩,
    by rw [symbol_eq];exact g,stop_eq a r p,plus_iff a r p,by
      rw [stop_eq a r p];exact ⟨c.1,c.2,g.bound.trans_eq (code_n _)⟩⟩

theorem readY (f : yFace.Fin w) (h : stable w = true) :
    ∃ s : Expr, s.val = fullHead w ∧ s.val = demand w ∧ Input s ∧ Local (code s) 2 ∧
      Forest.Relative.Readable (code s) Forest.original ∧
      Root s 3 ∧ (roots w).head? = some 3 ∧ (roots w).Pairwise (· < ·) ∧
      ∀ x, x ∈ roots w ↔ Root s x := by
  obtain ⟨sh,s,e,y⟩ := f.1.1
  have a := input_raw e sh
  have u : s.val = fullHead w := e
  obtain ⟨o,m⟩ := roots_spec a u
  refine ⟨s,u,u.trans (raw f.1 h).1.symm,a,y,Forest.Relative.internal a.first y,?_⟩
  obtain ⟨v,rfl,_⟩ := f.1.2
  obtain ⟨n,b,_⟩ := stable_iff.mp h
  have z : 3 < len s := by simp [len,e];exact List.length_pos_iff.mpr n
  have g (i : ℕ) (r : Direct (code s) 2 i) : Root s i := by
    apply root a r
    have k := r.1.left
    have l := r.1.bound.trans_eq (code_n _)
    rw [val_num l];apply b.1
    have q : s.val.drop 3 = v := by rw [e];rfl
    rw [←q];exact List.mem_drop_iff_getElem.mpr ⟨i-3,by unfold len at l;omega,by simp [Nat.add_sub_of_le k]⟩
  refine ⟨g _ (first_root a z),?_,o,fun i => (m i).trans ⟨g i,Root.direct⟩⟩
  rw [roots,←u]
  change (if 3 < s.val.length then 3 :: scanRoots s.val (ystop s.val 3) v.length else []).head? = _
  rw [if_pos z];rfl

end R5ZStableEntryY

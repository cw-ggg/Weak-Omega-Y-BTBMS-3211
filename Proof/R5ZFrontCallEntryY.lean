import R5ZFrontYReturn

/-! 从第一锚的实际记录继承内头许可。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontCallEntry.Y
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Z R5Z.Fee R5Z.Failure R5Z.Outer R5ZFrontYReturn
open R5ZZoneYRun (HeadShape fullHead)
open R5Z.Cantor.Queries.LiftRun (yRun)
open R5ZHeadWF (yFace)
variable {s t : Expr} {H f : Letter.Word} {k d x : ℕ} {A B : Table}

theorem common (e : t.val.take 3 = s.val.take 3) : (code t).Same (code s) 3 := by
  have r : OmegaY.Expansion.Dynamics.take t 3 = OmegaY.Expansion.Dynamics.take s 3 := Subtype.ext e
  have a := take_same (code t) 3
  rw [← code_take,r,code_take] at a
  exact a.symm.trans (take_same _ _)

/-- 母表和内表可有不同的原词。逐列恢复实际位移，包括没有成为记录的格。 -/
theorem slide (a : (code t).Same (code s) 3) (r : (code s).Return 2 (2+d))
    (z : Rehang s t d k) : (code t).Slide (code s) 2 d (3+k) := by
  induction k with
  | zero => exact (Failure.start (code_order _) r).source a
  | succ k ih =>
    obtain ⟨B,m⟩ := move_last (ih (fun x l u => z x l (by omega))) (by omega : 2 < 3+k)
    have w := (record_slide m.slide (by omega) (Nat.lt_succ_self _)).trans (z (3+k) (by omega) (by omega)).symm
    have h : Agree (col B (3+k+d)) (col (code s) (3+k+d)) (3+k+d) := by
      rcases m.pre.tri with b|b|b
      · exact ((record_lt m.pre b).ne w).elim
      · exact b
      exact ((record_lt m.pre.symm b).ne w.symm).elim
    exact m.slide.target (m.pre.column h) (fun i y => by unfold push;split <;> omega)

/-- 对可能回到内表第一锚的列，只需核其在该锚确实支付次行。 -/
def Guard (A : Table) := ∀ x, 2 < x → x < A.n → A.Return 2 x → A secondRow 2 x

/-- 母表的可见次行条件沿真实位移拉回，内词不必另作稳定性假设。 -/
theorem guard (w : Written s H) (a : (code t).Slide (code s) 2 d (code t).n)
    (u : t.val.take 3 = [1,2,4]) : Guard (code t) := by
  intro x l y e
  have p := (Fee.relative u).second.bit
  have i := (a.late y l.le (by decide : 1 < 2)).mpr ((e (by decide : 1 < 2)).mp p)
  have b := w.second (by omega) i
  rw [← push_right l.le] at b
  have g : OmegaY.Normalization.Scale.Group (push 2 d) 2 2 := by
    exact ⟨by rw [push_at];omega,fun ⦃_⦄ k => by rw [push_left k];exact k⟩
  obtain ⟨_,h,j,k⟩ := a.back y l g b
  apply Table.lower j (Loc.of_bit p)
  exact (Addr.strict a.strict).le_iff_le.mp (by
    rwa [show secondRow.map (push 2 d) = secondRow from rfl])

theorem shifted (a : A.Slide B 2 d A.n) (h : Ceiling B (2+d) secondRow) (g : Guard A)
    {q x : ℕ} (l : 2 ≤ q) (p : q < x) (b : x < A.n) (r : A.Return q x) : B.Return (q+d) (x+d) := by
  rcases l.eq_or_lt with rfl|k
  · have y := a.carry b (g x p b r)
    rw [push_at,push_right p.le] at y
    exact freeze (H:=secondRow.map (push 2 d)) (fun ⦃_ _⦄ i => (h i).trans (raised _ _ _)) y
  exact R5ZTreeY.slide_pair₂ (a.restrict b) k p r

theorem commute_item {q : ℕ} (l : 2 ≤ q) (m d : ℕ) :
    moved 2 d ∘ moved q m = moved (q+d) m ∘ moved 2 d := by
  funext u
  have a (v : Addr) : (v.map (push q m)).map (push 2 d) =
      (v.map (push 2 d)).map (push (q+d) m) := by
    induction v with
    | sky => rfl
    | tip v i j ih =>
      have e := congrFun (commute l m d) i
      simp only [Function.comp_apply] at e
      simp only [Addr.map,ih,e]
  exact congrArg toLex (Prod.ext (congrFun (commute l m d) _) (a _))

/-- 内表首败的记录首差在原表上仍是首差。适用于含次行的入口。 -/
theorem pull (a : A.Slide B 2 d A.n) (h : Ceiling B (2+d) secondRow) (g : Guard A)
    (o : A.Ordered) (p : B.Ordered) (b : A.n+d ≤ B.n) (v : Local B 2) : Local A 2 := by
  intro q m i l u
  obtain ⟨r,t⟩ := over_root u
  have w := u.width
  have z := shifted a h g l (by omega : q < q+m) t r
  rw [show q+m+d = q+d+m by omega] at z
  obtain ⟨k,e,pre,lt⟩ := (over_iff o r w).mp u
  apply v (by omega : 2 ≤ q+d) (k:=i+d)
  apply (over_iff p z w).mpr
  refine ⟨by omega,by omega,?_,?_⟩
  · intro x y j
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ x)
    rw [show x+d+m=x+m+d by omega,record_slide a (by omega) (by omega),
      record_slide a (by omega) (by omega),pre x (by omega) (by omega),List.map_map,List.map_map,
      commute_item l]
  rw [show i+d+m=i+m+d by omega,record_slide a (by omega) (by omega),record_slide a (by omega) (by omega),
    List.map_map,← commute_item l,← List.map_map]
  exact map_strict (moved_strict _ _) lt

theorem double (v : HeadShape f) : Letter.Double f := by
  obtain ⟨l,rfl,h⟩ := v
  exact ⟨_,rfl,fun i j => (by decide : 4 < 6).trans (h i j)⟩

theorem localHead (v : yFace.real H) (w : Written s H) : Local (code s) 2 := by
  obtain ⟨⟨_,t,e,g⟩,_⟩ := v
  obtain rfl := Subtype.ext (w.eq.trans e.symm)
  exact g

/-- 真入口的整段记录。只核对齐到内词末尾，没有对末尾以后母表的限制。 -/
theorem retained (v : yFace.real H) (w : Written s H) (e : t.val = fullHead f) (j : HeadShape f)
    (bit : (code s) secondRow 2 (2+d)) (c : Ceiling (code s) (2+d) secondRow)
    (lenEq : len t = 3+k) (b : len t+d ≤ len s) (z : Rehang s t d k) :
    yFace.real f ∧ f < H := by
  have a := common ((Letter.SupportY.input_raw e (double j)).first.trans w.input.first.symm)
  have m := slide a (root (Fee.relative w.input.first) (code_order _) bit) z
  rw [← lenEq] at m
  have y := localHead v w
  have p := Table.lt bit
  have cmp := R5ZTreeY.less m (by omega) y a b
  rw [e,w.eq] at cmp
  have u : (code t).Slide (code s) 2 d (code t).n := by rw [code_n];exact m
  exact ⟨⟨⟨double j,t,e,pull u c (guard w u ((Letter.SupportY.input_raw e (double j)).first)) (code_order _) (code_order _) (by rw [code_n,code_n];exact b) y⟩,j⟩,
    by simpa [fullHead] using cmp⟩
end R5ZFrontCallEntry.Y

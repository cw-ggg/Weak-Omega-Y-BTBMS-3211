import R5SeriesFigureCycleEndpoint

/-! 每对相邻 ε 迭代之间，都有任意深度的可译指数塔。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Cycle
open Fall (Mark four marked tower sample raise whole)
open Affine (num)
open R5WReselectReview (Cut)
variable {K j r i n m : ℕ} {p q s t : Data}

theorem increased (b : Mark K j r p s) (n i : ℕ) : (Wave.peak s).2 ≤ (point s (n+1) i).2 :=
  ((order b).monotone (by omega : 1 ≤ n+1)).trans (lower b _ _)

theorem added_whole (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (c : Shape K true t) (h : t.2 < (four (point (pack j r p q) (n+1) i)).2) :
    Added (whole (point (pack j r p q) (n+1) i) t) := by
  have b := marked a g d.short l
  obtain ⟨e,_,m,u⟩ := Fall.point (floor b _ _) (cap b _ _) c.short.1 h
  exact ⟨(Shape.lower (δ:=false) a g d l c h).pair,
    refused b e ((increased b _ _).trans_lt m) ((u.trans (ceiling b _ _)).trans (inside b _).2).le⟩

theorem unit_below (b : Mark K j r p s) (n i : ℕ) : (unit K).2 < (four (point s n i)).2 := by
  cases n with
  | zero => exact Wave.unit_below b _
  | succ n =>
    rw [← succ];exact ((Fall.one_below b).trans (Wave.higher b)).trans_le (increased b _ _)

theorem build (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) (n i m : ℕ) :
    let y := point (pack j r p q) n i
    let t := tower K y m
    Shape K true t ∧ t.2 < (four y).2 ∧ width t = m*width y+1 ∧
      t.1.length = m*(y.1.length-2)+3 := by
  let y := point (pack j r p q) n i
  have b := marked a g d.short l
  induction m with
  | zero =>
    exact ⟨.base (.one _),unit_below b n i,by rw [Nat.zero_mul,Nest.Floor.wide];rfl,by rw [Nat.zero_mul];rfl⟩
  | succ m ih =>
    obtain ⟨c,f,u,h⟩ := ih
    have w : 2 < y.1.length := (Zero.lower (point_short b n i)).1
    change width (tower K y m) = m*width y+1 at u
    change (tower K y m).1.length = m*(y.1.length-2)+3 at h
    refine ⟨.lower a g d l c f,(Fall.raised (floor b n i) c.short.1 f).2.2,?_,?_⟩
    · change width (raise y (tower K y m)) = (m+1)*width y+1
      rw [Fall.width_power,u,Nat.succ_mul];omega
    change (raise y (tower K y m)).1.length = (m+1)*(y.1.length-2)+3
    rw [raise,List.length_append,List.length_map,List.length_drop,h,Nat.succ_mul];omega

theorem least (b : Mark K j r p s) (n i : ℕ) : (whole (point s n i) (unit K)).1 = (point s n i).1 ++ [2] := by
  have h := (Zero.fits_unit (point_short b n i) (Zero.fixed_clean (point_short b n i) (floor b n i).matched.1)).2
  rw [whole,Fall.enter,if_pos h];rfl

theorem family (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) (n i m : ℕ) :
    let s := pack j r p q
    let y := point s (n+1) i
    let z := Fall.sample K y m
    Added z ∧ slice z = s ∧ stageY z.1 = n+1 ∧ stageB z.2 = n+1 ∧
      countY z.1 = i ∧ countB z.2 = i ∧ restore false z = tower K y m ∧
      y.2 < z.2 ∧ z.2 < (point s (n+1) (i+1)).2 ∧ width z = (m+1)*width y+1 ∧
      z.1.length = (if m = 0 then y.1.length+1 else m*(y.1.length-2)+3) ∧
      num z.1 y.1.length = (if m = 0 then 2 else 3) := by
  let s := pack j r p q
  let y := point s (n+1) i
  have b := marked a g d.short l
  obtain ⟨v,f,_⟩ := build a g d l (n+1) i m
  have w := locate false b v.short.1 f
  obtain ⟨_,c,k⟩ := bounds false b v.short.1 f
  have info := (build a g d l (n+1) i m).2.2
  have o := Wave.lengths K m y info.1 info.2 (least b _ _) (fun k => (build a g d l (n+1) i k).1.short)
  have l0 : (Fall.sample K y m).2 < (point s (n+1) (i+1)).2 := by
    rw [succ s (n+1)];exact k
  exact ⟨added_whole a g d l v f,w.pre,w.left_stage,w.right_stage,w.left_count,w.right_count,restore_project false b v.short.1 f,c,l0,o⟩

theorem series (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) (n m : ℕ) :
    let s := pack j r p q
    let f := Fall.sample K (point s (n+1) m)
    (∀ i, Added (f i)) ∧ StrictMono (fun i => (f i).2) ∧
    ∀ w : Cut, w.val.val < (point s (n+1) (m+1)).2 → ∃ i, w.val.val < (f i).2 := by
  refine ⟨fun i => (family a g d l n m i).1,?_⟩
  rw [succ _ (n+1)]
  apply Wave.climb (floor (marked a g d.short l) _ _)
  intro i
  obtain ⟨z,h,_⟩ := build a g d l (n+1) m i
  exact ⟨z.short,h⟩

end R5Series.Figure.Gate.Cycle

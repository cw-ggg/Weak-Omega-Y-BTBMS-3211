import R5SeriesFigureWaveTotal

/-! 每对相邻 ε 迭代之间，都有任意深度的可译指数塔。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Series.Figure.Gate.Wave
open Fall (Mark four marked tower sample raise whole)
open Affine (num)
variable {K j r i n m : ℕ} {p q s t : Data}

theorem unit_below (b : Mark K j r p s) (n : ℕ) : (unit K).2 < (four (row s n)).2 := by
  rw [← row_succ];exact (Fall.one_below b).trans_le (increased b n)

theorem build (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) (n m : ℕ) :
    let y := row (pack j r p q) n
    let t := tower K y m
    Shape K true t ∧ t.2 < (four y).2 ∧ width t = m*width y+1 ∧
      t.1.length = m*(y.1.length-2)+3 := by
  let y := row (pack j r p q) n
  have b := marked a g d.short l
  induction m with
  | zero =>
    exact ⟨.base (.one _),unit_below b n,by rw [Nat.zero_mul,Nest.Floor.wide];rfl,by rw [Nat.zero_mul];rfl⟩
  | succ m ih =>
    obtain ⟨c,f,u,h⟩ := ih
    have w : 2 < y.1.length := (Zero.lower (row_short b n)).1
    change width (tower K y m) = m*width y+1 at u
    change (tower K y m).1.length = m*(y.1.length-2)+3 at h
    refine ⟨.lower a g d l c f,(Fall.raised (floor b n) c.short.1 f).2.2,?_,?_⟩
    · change width (raise y (tower K y m)) = (m+1)*width y+1
      rw [Fall.width_power,u,Nat.succ_mul];omega
    change (raise y (tower K y m)).1.length = (m+1)*(y.1.length-2)+3
    rw [raise,List.length_append,List.length_map,List.length_drop,h,Nat.succ_mul];omega

theorem first (b : Mark K j r p s) (n : ℕ) : (whole (row s n) (unit K)).1 = (row s n).1 ++ [2] := by
  have h := (Zero.fits_unit (row_short b n) (Zero.fixed_clean (row_short b n) (floor b n).matched.1)).2
  rw [whole,Fall.enter,if_pos h];rfl

theorem width_sample (y t : Data) : width (whole y t) = width y + width t := by
  rw [Nest.Floor.wide,Nest.Floor.wide,Nest.Floor.wide];exact Fall.power_cols _ _

theorem lengths (K m : ℕ) (y : Data)
    (u : width (tower K y m) = m*width y+1)
    (h : (tower K y m).1.length = m*(y.1.length-2)+3)
    (i : (whole y (unit K)).1 = y.1 ++ [2])
    (e : ∀ k, Short K (tower K y k)) :
    let z := Fall.sample K y m
    width z = (m+1)*width y+1 ∧
      z.1.length = (if m = 0 then y.1.length+1 else m*(y.1.length-2)+3) ∧
      num z.1 y.1.length = (if m = 0 then 2 else 3) := by
  refine ⟨?_,?_⟩
  · rw [Fall.sample,width_sample,u,Nat.succ_mul];omega
  cases m with
  | zero =>
    change (whole y (unit K)).1.length = y.1.length+1 ∧ num (whole y (unit K)).1 y.1.length = 2
    rw [i,List.length_append,num,List.getElem?_concat_length];exact ⟨rfl,rfl⟩
  | succ m =>
    have t := e m
    change (whole y (raise y (tower K y m))).1.length = (m+1)*(y.1.length-2)+3 ∧
      num (whole y (raise y (tower K y m))).1 y.1.length = 3
    rw [Fall.high y t]
    refine ⟨h,?_⟩
    obtain ⟨_,e⟩ := Zero.first t
    change (tower K y m).1.drop 2 = _ at e
    rw [raise,e,List.map_cons,num,List.getElem?_append_right le_rfl,Nat.sub_self];rfl

theorem family (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) (n m : ℕ) :
    let s := pack j r p q
    let y := row s (n+1)
    let z := Fall.sample K y m
    Added z ∧ slice z = s ∧ countY z.1 = n+1 ∧ countB z.2 = n+1 ∧ restore false z = tower K y m ∧
      y.2 < z.2 ∧ z.2 < (row s (n+2)).2 ∧ width z = (m+1)*width y+1 ∧
      z.1.length = (if m = 0 then y.1.length+1 else m*(y.1.length-2)+3) ∧
      num z.1 y.1.length = (if m = 0 then 2 else 3) := by
  let s := pack j r p q
  let y := row s (n+1)
  have b := marked a g d.short l
  obtain ⟨v,f,_⟩ := build a g d l (n+1) m
  have w := locate false b v.short.1 f
  obtain ⟨_,c,k⟩ := bounds false b v.short.1 f
  have info := (build a g d l (n+1) m).2.2
  have o := lengths K m y info.1 info.2 (first b _) (fun k => (build a g d l (n+1) k).1.short)
  have l0 : (Fall.sample K y m).2 < (row s (n+2)).2 := by
    rw [row_succ s (n+1)];exact k
  exact ⟨added_whole a g d l v f,w.pre,w.left_count,w.right_count,restore_project false b v.short.1 f,c,l0,o⟩

end R5Series.Figure.Gate.Wave

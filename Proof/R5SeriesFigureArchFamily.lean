import R5SeriesFigureArchSum

/-! 任意已读完的闭段路径之后，每对相邻 ε 后继之间有严格递增且共尾的可译塔。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
open Fall (tower raise whole)
open Affine (num)
open R5WReselectReview (Cut)

namespace Seat
variable (v : Seat K j r p q ls z)
include v

theorem build (d : Shape K true q) (f : ∀ c ∈ ls, Shape K true c) (n m : ℕ) :
    let y := row z n
    let t := tower K y m
    Shape K true t ∧ t.2 < (four y).2 ∧ width t = m*width y+1 ∧
      t.1.length = m*(y.1.length-2)+3 := by
  let y := row z n
  induction m with
  | zero =>
    have k := v.jump.step n;rw [row_succ] at k
    exact ⟨.base (.one _),(unit_le (v.short n)).trans_lt k,by rw [Nat.zero_mul,Nest.Floor.wide];rfl,by rw [Nat.zero_mul];rfl⟩
  | succ m ih =>
    obtain ⟨c,h,u,w⟩ := ih
    have k : 2 < y.1.length := (Zero.lower (v.short n)).1
    change width (tower K y m) = m*width y+1 at u
    change (tower K y m).1.length = m*(y.1.length-2)+3 at w
    refine ⟨.lower v d f c h,(Fall.raised (v.floor n) c.short.1 h).2.2,?_,?_⟩
    · change width (raise y (tower K y m)) = (m+1)*width y+1
      rw [Fall.width_power,u,Nat.succ_mul];omega
    change (raise y (tower K y m)).1.length = (m+1)*(y.1.length-2)+3
    rw [raise,List.length_append,List.length_map,List.length_drop,w,Nat.succ_mul];omega

theorem least (n : ℕ) : (whole (row z n) (unit K)).1 = (row z n).1 ++ [2] := by
  have h := (Zero.fits_unit (v.short n) (Zero.fixed_clean (v.short n) (v.floor n).matched.1)).2
  rw [whole,Fall.enter,if_pos h];rfl

theorem family (d : Shape K true q) (f : ∀ c ∈ ls, Shape K true c) (n m : ℕ) :
    let y := row z n
    let x := Fall.sample K y m
    Success x ∧ slice x = pack j r p q ∧ restore false y x = tower K y m ∧
      y.2 < x.2 ∧ x.2 < (row z (n+1)).2 ∧ width x = (m+1)*width y+1 ∧
      x.1.length = (if m = 0 then y.1.length+1 else m*(y.1.length-2)+3) ∧
      num x.1 y.1.length = (if m = 0 then 2 else 3) := by
  let y := row z n
  obtain ⟨u,l,k,h⟩ := v.build d f n m
  have w := v.read_more false u.short l
  obtain ⟨_,a0,b0⟩ := v.bounds false u.short.1 l
  have o := Wave.lengths K m y k h (v.least _) (fun i => (v.build d f n i).1.short)
  rw [row_succ]
  exact ⟨(Shape.lower (δ:=false) v d f u l).pair,w.pre,v.restore_project false u.short.1 l,a0,b0,o⟩

theorem series (d : Shape K true q) (f : ∀ c ∈ ls, Shape K true c) (n : ℕ) :
    let h := Fall.sample K (row z n)
    (∀ i, Success (h i)) ∧ StrictMono (fun i => (h i).2) ∧
    ∀ w : Cut, w.val.val < (row z (n+1)).2 → ∃ i, w.val.val < (h i).2 := by
  refine ⟨fun i => (v.family d f n i).1,?_⟩
  rw [row_succ];apply Wave.climb (v.floor _)
  intro i;obtain ⟨a0,b0,_⟩ := v.build d f n i;exact ⟨a0.short,b0⟩

end Seat
end R5Series.Figure.Gate.Arch

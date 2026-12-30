import R5SeriesFigureFallExact

/-! 固定同一个出口及其完整指标，仍有任意深度的严格新增。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Fall
open R5Translator (EqualRank)
open BTBMS (Forest)
open Affine (num)
variable {K j r i n : ℕ} {p q s t : Data}

def tower (K : ℕ) (s : Data) : ℕ → Data := Nat.rec (motive:=fun _ => Data) (unit K) (fun _ => raise s)

def sample (K : ℕ) (s : Data) (n : ℕ) := whole s (tower K s n)

theorem one_below (b : Mark K j r p s) : (unit K).2 < (four s).2 := by
  obtain ⟨v,z,y,x,rfl,e,k⟩ := b.limit.step
  obtain ⟨t,g,l⟩ := unit_value K
  rw [g,e]
  apply (Nest.rank_lt _ _).mp
  have c := (b.short.1.1.info).1
  have h := (Nest.rank_lt _ _).mpr (show z.val.val < x.val.val from by
    have u := four_lt b;rw [e] at u;exact u)
  rw [l,← zero_add (1 : Ordinal.{0}),← Order.succ_eq_add_one]
  exact (Order.succ_le_iff.mpr c).trans_lt h

theorem width_power (s q : Data) : width (raise s q) = width s + width q := by
  rw [Nest.Floor.wide,Nest.Floor.wide,Nest.Floor.wide];exact power_cols s q

theorem build (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) (n : ℕ) :
    let s := pack j r p q
    let t := tower K s n
    Shape K true t ∧ t.2 < (four s).2 ∧ width t = n*width s+1 ∧
      t.1.length = n*(s.1.length-2)+3 := by
  let s := pack j r p q
  have b := marked a g d.short l
  induction n with
  | zero =>
    exact ⟨.base (.one _),one_below b,by rw [Nat.zero_mul,Nest.Floor.wide];rfl,by rw [Nat.zero_mul];rfl⟩
  | succ n ih =>
    obtain ⟨m,f,u,h⟩ := ih
    have w : 2 < s.1.length := (Zero.lower b.short.1).1
    change width (tower K s n) = n*width s+1 at u
    change (tower K s n).1.length = n*(s.1.length-2)+3 at h
    refine ⟨.lower a g d l m f,(raised b.limit m.short.1 f).2.2,?_,?_⟩
    · change width (raise s (tower K s n)) = (n+1)*width s+1
      rw [width_power,u,Nat.succ_mul];omega
    change (raise s (tower K s n)).1.length = (n+1)*(s.1.length-2)+3
    rw [raise,List.length_append,List.length_map,List.length_drop,h,Nat.succ_mul];omega

theorem high (s : Data) (w : Short K t) : (whole s (raise s t)).1 = (raise s t).1 := by
  have l : s.1 ++ [3] ≤ (raise s t).1 := by
    obtain ⟨_,e⟩ := Zero.first w
    rw [raise,e,List.map_cons]
    exact le_of_not_gt (List.IsPrefix.le (show s.1 ++ [3] <+: s.1 ++ Nat.succ 2 :: _ from
      ⟨_,by rw [List.append_assoc];rfl⟩))
  rw [whole,enter,if_neg l.not_gt]

theorem initial (b : Mark K j r p s) : (whole s (unit K)).1 = s.1 ++ [2] := by
  have h := (Zero.fits_unit b.short.1 (Zero.fixed_clean b.short.1 b.limit.matched.1)).2
  rw [whole,enter,if_pos h];rfl

theorem family (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) (n : ℕ) :
    let s := pack j r p q
    let y := sample K s n
    Added y ∧ slice y = s ∧ un y = tower K s n ∧ width y = (n+1)*width s+1 ∧
      y.1.length = (if n = 0 then s.1.length+1 else n*(s.1.length-2)+3) ∧
      num y.1 s.1.length = (if n = 0 then 2 else 3) := by
  let s := pack j r p q
  have b := marked a g d.short l
  obtain ⟨m,f,u,h⟩ := build a g d l n
  have w := (read_project false b m.short.1 f).pre
  refine ⟨added_whole a g d l m f,w,un_whole b m.short.1 f,?_,?_⟩
  · change width (raise s (tower K s n)) = (n+1)*width s+1
    change width (tower K s n) = n*width s+1 at u
    rw [width_power,u,Nat.succ_mul];omega
  cases n with
  | zero =>
    change (whole s (unit K)).1.length = s.1.length+1 ∧ num (whole s (unit K)).1 s.1.length = 2
    rw [initial b,List.length_append,num,List.getElem?_concat_length];exact ⟨rfl,rfl⟩
  | succ n =>
    obtain ⟨c,_⟩ := build a g d l n
    change (whole s (raise s (tower K s n))).1.length = (n+1)*(s.1.length-2)+3 ∧
      num (whole s (raise s (tower K s n))).1 s.1.length = 3
    rw [high s c.short]
    refine ⟨h,?_⟩
    obtain ⟨_,e⟩ := Zero.first c.short
    change (tower K s n).1.drop 2 = _ at e
    rw [raise,e,List.map_cons,num,List.getElem?_append_right le_rfl,Nat.sub_self];rfl

def specimen (K i m n : ℕ) : Data :=
  let p := Nest.Floor.many (Nest.basePoint K i) m
  let s := pack (3+i+m) (2+i) p (unit K)
  sample K s n

theorem examples (K i m n : ℕ) :
    Added (specimen K i m n) ∧ width (specimen K i m n) = (n+1)*(3+i+m+1)+1 := by
  obtain ⟨a,w⟩ := Nest.base_last K i
  have v : Roof K (3+i+m) (2+i) (Nest.Floor.many (Nest.basePoint K i) m) := by
    cases m with
    | zero =>
      rw [Nat.add_zero,Nest.Floor.many_zero,show 2+i=3+i-1 by omega]
      exact (old_roof a w.good.tier.1).1
    | succ m =>
      obtain ⟨_,_,e⟩ := All.many_last w.good a.len m
      exact ⟨(Nest.Floor.repeats w _).2,by omega,by omega,
        by rw [show 3+i+(m+1)=3+i+m+1 by omega,e,a.mark,show 3+i-1=2+i by omega]⟩
  obtain ⟨u,_,_,e,_⟩ := family v (by omega) (.base (.one _)) (v.lower (by omega)) n
  rw [width_pack v,show width (unit K) = 1 by rw [Nest.Floor.wide];rfl] at e
  exact ⟨u,e⟩

end R5Series.Figure.Gate.Fall

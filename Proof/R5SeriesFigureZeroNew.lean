import R5SeriesFigureZeroRun

/-! 每个零父号上界下的无界新增族，包含首个数字为 2 或 3 的两种情形。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Series.Figure.Gate.Zero
open R5Translator (ports)
open Nest.Power (row raw_row row_len end_col low_len)
open R5PointAnchor (code child)
open Affine (num)
variable {K j i n : ℕ} {p q : Data}

theorem row_roof (K m : ℕ) : Roof K (2+(m+1)) 0 (row K (m+1)) := by
  refine ⟨row_good _ _,by omega,by rw [raw_row];exact row_len _ _,?_⟩
  rw [raw_row]
  change (code (orow (K+1) (m+1))).columns[2+(m+1)]? = _
  rw [(end_col K (m+1)).1,TBMS.Native.Expr.columns,List.getElem?_append_right (low_len _ _).le,
    low_len,Nat.sub_self];rfl

theorem under_unit (a : Roof K j 0 p) : (unit K).2 < p.2 := by
  obtain ⟨y,x,rfl,c⟩ := obtain_bar a
  obtain ⟨z,e,f⟩ := unit_value K
  rw [e]
  have g : R5PointAnchor.Live (code x) := by rw [c.col];exact ⟨_,_,_,_,rfl⟩
  have d : 0 < R5TriProbe.R (child x 1) := (show 0 ≤ R5TriProbe.R (child x 0) from bot_le).trans_lt
    (R5PointAnchor.increasing g (by decide : 0 < 1))
  apply (Nest.rank_lt _ _).mp
  rw [f,← zero_add (1 : Ordinal.{0}),← Order.succ_eq_add_one]
  exact (Order.succ_le_iff.mpr d).trans_lt (R5PointAnchor.smaller g.ne _)

def tower (K j : ℕ) (p : Data) : ℕ → Data :=
  Nat.rec (motive:=fun _ => Data) (unit K) (fun _ t => pack j 0 p t)

def exampleAt (K m n : ℕ) : Data :=
  let j := 2+(m+1)
  let p := row K (m+1)
  whole j p (tower K j p n)

theorem tower_form (a : Roof K j 0 p) (n : ℕ) :
    let q := tower K j p n
    Form K q ∧ q.2 < p.2 ∧ width q = n*j+1 ∧ q.1.length = n*j+3 := by
  induction n with
  | zero => exact ⟨.one _,under_unit a,by rw [Nat.zero_mul,Nest.Floor.wide];rfl,by rw [Nat.zero_mul];rfl⟩
  | succ n ih =>
    obtain ⟨d,h,e,w⟩ := ih
    refine ⟨.power a d h,(raised a d.short.1 h).2,?_,?_⟩
    · change width (pack j 0 p (tower K j p n)) = _
      rw [width_pack a,e,Nat.succ_mul];omega
    change (pack j 0 p (tower K j p n)).1.length = _
    rw [pack_word a,List.length_append,prefix_len a,List.length_map,List.length_drop,w,Nat.succ_mul];omega

theorem short_one (a : Roof K j 0 p) : (whole j p (unit K)).1 = p.1.take (j+2) ++ [2] := by
  have e : (cut p j).1 = p.1.take (j+2) := rfl
  have h : Clean (cut p j).1 := by
    obtain ⟨y,x,rfl,_⟩ := a.good
    obtain ⟨_,f,_,d⟩ := ground a;rw [f];exact d
  have r := (fits_unit (short_good (a.good.pre a.wide)) h).2
  rw [e] at r
  rw [whole,enterY,if_pos r];rfl

theorem added (a : Roof K j 0 p) (d : Form K q) (l : q.2 < p.2) :
    Success (whole j p q) ∧ Refused ports (whole j p q) := by
  have t := (Top.power a d l).pair
  exact ⟨t,zero_new (Image.window a ⟨_,d.short.1,l,rfl⟩) t.2.2⟩

theorem family (a : Roof K j 0 p) (n : ℕ) :
    let s := whole j p (tower K j p n)
    Success s ∧ Refused ports s ∧ width s = (n+1)*j+1 ∧
      s.1.length = (if n = 0 then j+3 else n*j+3) ∧
      num s.1 (j+2) = (if n = 0 then 2 else 3) := by
  obtain ⟨d,l,w,h⟩ := tower_form a n
  have g := added a d l
  refine ⟨g.1,g.2,?_,?_⟩
  · change width (pack j 0 p (tower K j p n)) = _
    rw [width_pack a,w,Nat.succ_mul];omega
  have k := prefix_len a
  cases n with
  | zero =>
    change (whole j p (unit K)).1.length = _ ∧ num (whole j p (unit K)).1 (j+2) = _
    rw [short_one a,List.length_append,k,num,List.getElem?_append_right k.le,k,Nat.sub_self]
    exact ⟨rfl,rfl⟩
  | succ n =>
    obtain ⟨b,c,_⟩ := tower_form a n
    change (whole j p (pack j 0 p (tower K j p n))).1.length = _ ∧
      num (whole j p (pack j 0 p (tower K j p n))).1 (j+2) = _
    rw [high a b.short.1 c]
    refine ⟨h,?_⟩
    obtain ⟨r,e⟩ := first b.short
    rw [pack_word a,e,List.map_cons,num,List.getElem?_append_right k.le,k,Nat.sub_self];rfl

theorem examples (K m n : ℕ) : Success (exampleAt K m n) ∧ Refused ports (exampleAt K m n) :=
  ⟨(family (row_roof K m) n).1,(family (row_roof K m) n).2.1⟩

end R5Series.Figure.Gate.Zero

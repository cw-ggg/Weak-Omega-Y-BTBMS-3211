import R5ZSelfWideTracks
/-! 由每个真实相邻峰的三个位给出弱支的 ε 闭性。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZSelfWide
open R5ZSelfWindow (ruler part)
open R5ZSelfPeak (row calibration)
open OmegaY.Expansion.Dynamics OmegaY.Normalization.Scale Table
open R5Series R5ZChain
open OmegaY.PTO (child rho)
open R5Global.Layers
open R5TriProbe (R)
open R5WReselectReview (Cut below)
open OneY.Normalization (rank)
open Ordinal
noncomputable section

theorem zero_text : (child ruler 0).val.val = R5ZSelfWindow.start ++ [24] := by
  change (OmegaY.Expansion.Dynamics.next ruler.val 0).val = _
  rw [next_zero,R5ZSelfWindow.word];rfl

theorem before_zero (m : ℕ) : R (step m) < rank (row 0) := by
  obtain ⟨_,f,_,g,_⟩ := step_read m
  apply (isNormal_mul_right (Figure.Gate.root_positive 0)).strictMono.lt_iff_lt.mp
  rw [←g,←calibration,R5Global.less,f,zero_text,words]
  cases m with
  | zero => decide
  | succ m =>
    rw [List.replicate_succ,List.flatten_cons]
    exact List.Lex.append_left _ (.rel (by decide : 4 < 24)) _

theorem ruler_slice (n : ℕ) : Attached (board (child ruler n)) 0 2 ∧
    (board (child ruler n)).take 2 = R5Series.base 2 := by
  obtain ⟨_,p⟩ := R5ZSelfWindow.rootPeak
  rw [native ruler R5ZSelfPeak.widthR p]
  exact ⟨R5ZSelfPeak.rulerAtt.next p (by decide) _,
    (term_cut p n (by decide : 2 ≤ 6)).trans R5ZSelfPeak.headR⟩

theorem read_weight (n : ℕ) : ω ^ wt 2 (board (child ruler n)) = rank (row n) := by
  obtain ⟨a,h⟩ := ruler_slice n
  have k : wt 0 (R5Series.base 2) = OmegaY.PTO.b 2 := core _
  have f := calibration n
  rw [←core,wt_power (cross_zero _ _) (by decide : 0 < 2) a,h,k] at f
  exact (isNormal_mul_right (Figure.Gate.root_positive 0)).strictMono.injective f

theorem price3 {s : Expr} {x i v : ℕ} (l : 0 < i) (w : x < len s) (e : s.val[x]? = some v)
    (a : code s G 0 x) (b : code s G i x) (c : code s (bare 3 0) i x) : 4 ≤ v := by
  classical
  obtain ⟨W,g⟩ := supply (code s) x
  have f := actual_fee (s:=s) (Table.lt a) w e g le_rfl
  let D : Finset Bit := {(G,0),(G,i),(bare 3 0,i)}
  have three : D.card = 3 := by
    simp [D,Finset.card_insert_of_notMem,l.ne,show G ≠ bare 3 0 by decide]
  have h : D ⊆ pieces (col (code s) x) := by
    intro p u
    rw [pieces_iff ((code s).fits x)]
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at u
    rcases u with rfl|rfl|rfl
    · exact a
    · exact b
    exact c
  have r : (∑ _ ∈ D, 1 : ℕ) ≤ fee W (col (code s) x) := by
    apply le_trans _ (Finset.sum_le_sum_of_subset (f:=W) h)
    apply Finset.sum_le_sum
    intro p u
    have j := Table.lt ((pieces_iff ((code s).fits x)).mp (h u))
    change 1 ≤ W (p.1,p.2);rw [g j];omega
  rw [Finset.sum_const,three] at r
  simp at r;omega

theorem high {k i v : ℕ} (l : i ≤ k) (e : (part k).val.val[6+i]? = some v) : 4 ≤ v := by
  have p := ((R5ZSelfWindow.runIff k _).mp (List.prefix_refl _)).2 i l
  have a : Attached (board (part k)) 0 2 := (ruler_slice _).1
  have t : board (part k) G 0 (5+i) := (a le_rfl (by decide) (by omega : 2 ≤ 5+i) (p.left.trans p.bound)).mpr ⟨rfl,rfl⟩
  exact price3 (s:=(part k).val) (i:=5+i) (by omega) (p.bound.trans_eq (code_n _)) e
    ((a le_rfl (by decide) (by omega) p.bound).mpr ⟨rfl,rfl⟩) (Table.lower p.bit (Loc.of_bit t) (minG p.bit)) p.bit

theorem deep (n : ℕ) : Eps.Deep (child ruler n).val.val := by
  cases n with
  | zero => rw [zero_text];decide
  | succ k =>
    have h (v : ℕ) (g : v ∈ (part k).val.val.drop 3) : 4 ≤ v := by
      obtain ⟨i,l,e⟩ := List.mem_iff_getElem.mp g
      rw [List.getElem_drop] at e
      have a : (part k).val.val.length = 7+k := by
        simpa [R5Series.board,code_n,len] using R5ZSelfWindow.partWidth k
      rw [List.length_drop,a] at l
      have t := (List.getElem?_eq_getElem (show 3+i < (part k).val.val.length by omega)).trans (congrArg some e)
      rcases lt_or_ge i 3 with b|b
      · obtain ⟨u,p⟩ := R5ZSelfWindow.nested (Nat.zero_le k)
        rw [←p,R5ZSelfWindow.partZero,List.getElem?_append_left (by simp [R5ZSelfWindow.start];omega)] at t
        rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
          simp [R5ZSelfWindow.start] at t <;> omega
      rw [show 3+i = 6+(i-3) by omega] at t
      exact high (by omega) t
    exact ⟨fun t => (by decide : ¬4 ≤ 2) (h _ t),fun t => (by decide : ¬4 ≤ 3) (h _ t)⟩

attribute [local instance] R5WEqualityWindow.orderF

theorem row_fixed (n : ℕ) : ω ^ rank (row n) = rank (row n) := by
  let w := wt 2 (board (child ruler n))
  have f : ω ^ w = rank (row n) := read_weight n
  have q : ω < rank (row n) := (omega_small (step_fixed 0)).trans
    ((before_zero 0).trans_le (row_inc.monotone (Nat.zero_le n)))
  have b : 1 < w := by
    rw [←f] at q
    conv at q => lhs;rw [←opow_one ω]
    exact (opow_lt_opow_iff_right one_lt_omega0).mp q
  have h : w < R R5ZSelfRank.dst := ((right_le_opow w one_lt_omega0).trans_eq f).trans_lt
    ((R5ZSelfReverse.branch n).trans_le R5ZSelfPeak.upper)
  have t := h.trans ((R5TriProbe.position _).trans_lt (typein_lt_type below R5ZSelfRank.dst))
  obtain ⟨x,e⟩ := typein_surj below t
  rw [←R5TriProbe.position] at e
  have l : R x < R5Global.Level.J 0 := (e.trans_lt h).trans (R5ZSelfRank.shortBound.trans (Eps.ltJ _))
  have a : R5ZSelfRank.Local x (child ruler n) := Beyond.inner_of
    ⟨_,_,rfl,zero_lt_one.trans (b.trans_eq e.symm),by rw [calibration,e,f]⟩ l
  have g := (Eps.deep a).mp (deep n)
  rw [e] at g
  have r := g.resolve_left b.ne'
  rw [←f,r,r]
end
end R5ZSelfWide

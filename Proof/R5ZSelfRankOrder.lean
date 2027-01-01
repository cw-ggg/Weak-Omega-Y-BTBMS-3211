import R5ZCantorLiftSelfRun
import R5ZTowerBasisOrder
/-! §1.3 在原生两序、实际字母与两族取支中的切口。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfRank
open R5Z.Cantor R5Z.Cantor.Queries.LiftRun
open R5ZSelfReadY (original w)
open R5ZSelfPassBT (B₀ H)
open R5ZYLiftPosition (b weak)
open R5TriProbe (R node child L)
open OmegaY.PTO (rho)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
noncomputable section

def src : GeneratedExpr := ⟨R5ZSelfWriteY.original.choose,R5ZSelfWriteY.original.choose_spec.2.1.1⟩
def dst : Cut := R5ZSelfPassBT.native.choose

theorem left : src.val.val = original := R5ZSelfWriteY.original.choose_spec.1
theorem right : dst.val.val = B₀ := R5ZSelfPassBT.native.choose_spec.symm

theorem equal : R5Translator.EqualRank original B₀ ↔ rho src = R dst :=
  R5ZFullPairRank.eq_iff left right

open OmegaY.Normalization.Scale Table R5ZYLiftPosition in
theorem next_digit : ∃ t, 13 ≤ t ∧ b 3 = [1,3,10,t] := by
  obtain ⟨xs,e⟩ := (nested (show 2 ≤ 3 by decide)).2
  rw [second.2] at e
  have l := (sizes 3).2
  rw [←e,List.length_append] at l
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by simp at l;omega)
  let s := (weak 3).val
  have v : s.val = [1,3,10,t] := e.symm
  have f : (code s).Full (3+1) 1 := saturated 1 3
  have a : Ladder (code s) 3 := fun i h => (f (Nat.succ_lt_succ h)).mpr
    ⟨Nat.lt_succ_self _,Loc.head _ _ _,(bare_mono i).monotone (by decide)⟩
  obtain ⟨W,p⟩ := R5ZChain.supply (code s) 4
  have g := jump p a (j:=2) (by decide)
  norm_num at g
  have u := R5ZChain.actual_fee (s:=s) (x:=2) (by decide) (by unfold len;rw [v];simp)
    (v:=10) (by rw [v];rfl) p (by decide)
  have z := R5ZChain.actual_fee (s:=s) (x:=3) (by decide) (by unfold len;rw [v];simp)
    (v:=t) (by rw [v];rfl) p (by decide)
  exact ⟨t,by omega,v⟩

theorem bracketY : rho (weak 2) < rho src ∧ rho src < rho (weak 3) := by
  obtain ⟨t,l,e⟩ := next_digit
  rw [R5Global.less,R5Global.less,left]
  change b 2 < original ∧ original < b 3
  rw [R5ZYLiftPosition.second.2,e]
  exact ⟨by decide,List.Lex.cons (.cons (.cons (.rel (show 11 < t by omega))))⟩

theorem bracketB : R (Tower.image 2) < R dst ∧ R dst < R (child 1 1) := by
  rw [R5TriProbe.compare,R5TriProbe.compare,Tower.image_word,right]
  change Tower.output 2 < B₀ ∧ B₀ < R5TriProbe.A 1 2
  decide +kernel

theorem cutAt {α : Type*} [LinearOrder α] {a : ℕ → α} {x : α} {k : ℕ}
    (m : StrictMono a) (p : a k < x ∧ x < a (k+1)) (i : ℕ) :
    (a i < x ↔ i ≤ k) ∧ (x < a i ↔ k < i) := by
  rcases le_or_gt i k with h|h
  · have l := (m.monotone h).trans_lt p.1
    exact ⟨iff_of_true l h,iff_of_false l.not_gt h.not_gt⟩
  have l := p.2.trans_le (m.monotone h)
  exact ⟨iff_of_false l.not_gt h.not_ge,iff_of_true l h⟩

theorem cuts (i : ℕ) :
    ((rho (weak i) < rho src ↔ i ≤ 2) ∧ (rho src < rho (weak i) ↔ 2 < i)) ∧
    ((R (Tower.image i) < R dst ↔ i ≤ 2) ∧ (R dst < R (Tower.image i) ↔ 2 < i)) ∧
    ((R (child 1 i) < R dst ↔ i = 0) ∧ (R dst < R (child 1 i) ↔ 0 < i)) := by
  refine ⟨cutAt R5ZYLiftPosition.increasing.2.2.1 bracketY i,
    cutAt Tower.image_inc ⟨bracketB.1,bracketB.2.trans (Tower.split 1).2⟩ i,?_⟩
  simpa using cutAt (R5TriProbe.increasing_A 1) ⟨(Tower.split 0).2.trans bracketB.1,bracketB.2⟩ i

theorem raw (i : ℕ) : ((b i < original ↔ i ≤ 2) ∧ (original < b i ↔ 2 < i)) ∧
    ((Tower.output i < B₀ ↔ i ≤ 2) ∧ (B₀ < Tower.output i ↔ 2 < i)) ∧
    ((R5TriProbe.A 1 (i+1) < B₀ ↔ i = 0) ∧ (B₀ < R5TriProbe.A 1 (i+1) ↔ 0 < i)) := by
  have h := cuts i
  simp only [R5Global.less,R5TriProbe.compare,left,right,Tower.image_word] at h
  exact h

theorem seeds (k : ℕ) : (([1,k+3] < original ↔ k = 0) ∧ (original < [1,k+3] ↔ 0 < k)) ∧
    ((L k < B₀ ↔ k = 0) ∧ (B₀ < L k ↔ 0 < k)) := by
  have u : R dst < R (node 1) := bracketB.2.trans <| (R5TriProbe.compare _ _).mpr
    (R5TriProbe.children 1 1).2
  have v := cutAt R5TriProbe.increasing_L (k:=0)
    ⟨(Tower.image_inc (show 1 < 2 by decide)).trans bracketB.1,u⟩ k
  simp only [R5TriProbe.compare,right,Nat.le_zero] at v
  refine ⟨?_,v⟩
  cases k with
  | zero => decide
  | succ k =>
    have h : original < [1,k+1+3] := List.Lex.cons (.rel (show 3 < k+1+3 by omega))
    exact ⟨iff_of_false h.not_gt (by omega),iff_of_true h (by omega)⟩

theorem headGap : TowerBasis.towerY 0 < w ∧ w < TowerBasis.towerY 1 ∧
    R5ZFullPairRank.headB 0 true < H ∧ H < R5ZFullPairRank.headB 1 true := by
  have a := (TowerBasis.actual 1).1
  have e := (Queries.words.lt _ _ Self.source.fixed a.fixed).mp
  have t : Y.score original < Y.score (b (1+2)) := by
    rw [←left,y_score,b,y_score];exact bracketY.2
  have f := e t
  rw [Self.source.blocks,a.blocks,List.cons_lt_cons_iff] at f
  rw [TowerBasis.zero,R5ZSelfPassBT.encoded]
  exact ⟨by decide,f.resolve_right (fun h => lt_irrefl _ h.2),by decide +kernel,by decide +kernel⟩

theorem heads (i : TowerBasis.Index) :
    ((TowerBasis.y i < w ↔ i ≤ toLex (.inl 2)) ∧ (w < TowerBasis.y i ↔ toLex (.inl 2) < i)) ∧
    ((TowerBasis.b i < H ↔ i ≤ toLex (.inl 2)) ∧ (H < TowerBasis.b i ↔ toLex (.inl 2) < i)) := by
  have gap {α : Type} [LinearOrder α] {a : TowerBasis.Index → α} {x : α}
      (m : StrictMono a) (lo : a (toLex (.inl 2)) < x) (hi : x < a (toLex (.inl 3))) :
      (a i < x ↔ i ≤ toLex (.inl 2)) ∧ (x < a i ↔ toLex (.inl 2) < i) := by
    rcases le_or_gt i (toLex (.inl 2)) with l|l
    · have h := (m.monotone l).trans_lt lo
      exact ⟨iff_of_true h l,iff_of_false h.not_gt l.not_gt⟩
    have g : toLex (Sum.inl 3) ≤ i := by
      change Sum.Lex (· < ·) (· < ·) (Sum.inl 2) (ofLex i) at l
      change Sum.Lex (· ≤ ·) (· ≤ ·) (Sum.inl 3) (ofLex i)
      generalize ofLex i = t at *
      cases l with
      | inl h => exact Sum.Lex.inl h
      | sep => exact Sum.Lex.sep _ _
    have h := hi.trans_le (m.monotone g)
    exact ⟨iff_of_false h.not_gt l.not_ge,iff_of_true h l⟩
  obtain ⟨a,b,c,d⟩ := headGap
  exact ⟨gap TowerBasis.strictY a b,gap TowerBasis.strictB c d⟩
end
end R5ZSelfRank

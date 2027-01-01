import R5ZHZYCutOrder
/-! 若只顾 q ≤ c，可在真实的第一次换父中漏掉动态要求。 -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
namespace R5ZHZYCut.Check
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

def base := Expr.ofColumns [.nil,physical 1 [(0,S)]]
def input := base.snoc (physical 2 [(1,S)])
def tooLow : Row := [(1,d 0),(1,d 0)]
def bad := base.snoc (physical 2 (tooLow ++ [(0,S)]))
def ctrl := base.snoc ((physical 2 tooLow).snoc 2 .nil)

theorem address : walk (limitChild 3) [2,1,1,1,1,0,1,0,0,1,0,2] = some input := by decide +kernel

theorem gen : Generated input := ⟨3,walk_path address⟩

theorem oneS (i : ℕ) : Read (i+1) [(i,S)] := by
  refine ⟨?_,.inr ⟨i,S,[],rfl,rfl,ew.trans ((wd 0).trans (dS 0))⟩⟩
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact ⟨Nat.lt_succ_self _,validS _⟩

theorem shape : Shape input := by
  intro i C hit
  have l := (List.getElem?_eq_some_iff.mp hit).choose
  change i < 3 at l
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact ⟨[],⟨by simp [Good],.inl rfl⟩,(Option.some.inj hit).symm⟩
  · exact ⟨_,oneS 0,(Option.some.inj hit).symm⟩
  · exact ⟨_,oneS 1,(Option.some.inj hit).symm⟩

theorem low_step : Relation.TransGen Raw.Step bad input := by
  have pre : base.columns <+: input.columns := List.prefix_append ..
  have don := donors (pre_shape shape pre) (show base.columns.length = 2 from rfl)
    (by decide) (P:=[]) (p:=1) (a:=S) (oneS 1).front
  have run : R4Prefix.Path ctrl input := write (a:=S) (v:=[d 0,d 0]) don gen (validS 2)
    (by simp [WordPrice.Desc]) (by simp [validD (by decide : 0 < 2),dS])
  exact .head' ⟨by simp [ctrl],1,by decide +kernel⟩ run

theorem readBad : Read 2 (tooLow ++ [(0,S)]) := by
  refine ⟨?_,.inr ⟨1,d 0,_,rfl,rfl,ew.trans (wd _)⟩⟩
  intro z hz
  simp [tooLow] at hz
  rcases hz with rfl|rfl
  · exact ⟨by decide,validD (by decide)⟩
  · exact ⟨by decide,validS _⟩

theorem lost : ¬ Path bad [d 1] 2 1 := by
  intro h
  rcases h.cases_head with eq|⟨z,a,b⟩
  · omega
  have lt := a.lt
  have le := path_le b
  have eq : z = 1 := by omega
  subst z
  obtain ⟨i,hi,hp,hv⟩ := (hit_iff readBad (E:=bad) rfl).mp a
  change i < 3 at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact (show ¬ [d 1] ≤ bound (tooLow ++ [(0,S)]) 1 by decide +kernel) hv
  · exact (show ¬ [d 1] ≤ bound (tooLow ++ [(0,S)]) 2 by decide +kernel) hv
  · exact (show (0 : ℕ) ≠ 1 by decide) hp

theorem control : Path input [S] 2 0 := .head
  ⟨_,oneS 1,rfl,0,by decide,rfl,le_refl [S]⟩ (.single ⟨_,oneS 0,rfl,0,by decide,rfl,le_refl [S]⟩)

theorem wrong : Path input [d 1] 2 1 ∧ Path bad [d 0] 2 1 ∧ Path bad [S] 2 0 ∧
    ¬ Path bad [d 1] 2 1 := by
  refine ⟨.single ⟨_,oneS 1,rfl,0,by decide,rfl,?_⟩,
    .single ⟨_,readBad,rfl,0,by decide,rfl,le_refl [d 0]⟩,
    .single ⟨_,readBad,rfl,2,by decide,rfl,?_⟩,lost⟩ <;> decide +kernel

theorem repaired (n : ℕ) (hn : 0 < n) : ∃ F, Result input 2 0 n [S] F ∧
    ∀ b, b < n → Path F [d (1+b*2)] (2+b*2) (1+b*2) := by
  obtain ⟨F,h⟩ := cut gen shape (x:=2) rfl (by decide) (.inr ⟨1,0,by decide,rfl⟩) control hn
  refine ⟨F,h,fun b hb => ?_⟩
  exact h.low b hb [d 1] (.inl ⟨0,1,0,by decide,rfl⟩) (by decide +kernel) 1 wrong.1
end R5ZHZYCut.Check

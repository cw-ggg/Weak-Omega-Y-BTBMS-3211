import R5HighAuxCode

/-! 顶层同时检查当前阶段确系旧序数前缀和的秩像。 -/
set_option autoImplicit false
namespace R5HighAux.Old
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux Function
open Thin Reduct HeadClock.OldDef
variable {K n : ℕ} {B : Base}

def inputs (v : Keys K (Obj B)) (x z : Obj B) (i : ℕ) :=
  if h : i < K+1 then v ⟨i,h⟩ else if i = K+1 then x else z

def slots (K i : ℕ) := if i < K+1 then 2+i else if i = K+1 then 0 else 1

def Timed (p : Code K n) (f : Form K n) :=
  ∀ {Z O : Type} {B : Base} {M : Z → Z → Prop} {ρ : Z → O}
    {J : Fin n → Lex (Keys K O) → Z → Z → Prop} {j : Obj B → Z},
    Copy K B j M ρ → ∀ (t : Lex (Keys K O)) (x z : Obj B),
    f.eval M ρ J (init (j x) (j z)) (Script.addr (ofLex t)) ↔
      ∃ s : Time K B, clock j ρ s = t ∧ p.eval (pull j ρ J z) (inputs (digits B s) x z)

theorem timed (p : Code K n) : ∃ f, Timed p f := by
  let d := 2+(K+1)
  obtain ⟨f,h⟩ := compile p (slots K) 1 (d+(K+1))
    (fun i => by unfold slots d; split_ifs <;> omega) (by omega)
  obtain ⟨g,b⟩ := stamp n (block K 2) (block K d) (d+(K+1))
    (fun i => by unfold block d; omega) (fun i => by unfold block; omega)
  obtain ⟨r,a⟩ := Script.every (fun i : Fin (K+1) => Script.Form.atRank (K:=K) (d+i.val) i.val)
  refine ⟨vec 2 (vec d (both g (both (embed r) f)) (K+1)) (K+1),?_⟩
  intro Z O B M ρ J j c t x z
  let env (v w : Keys K (Obj B)) := write d (write 2 (init (j x) (j z)) (j ∘ v)) (j ∘ w)
  let τ := Script.addr (ofLex t)
  have left (v w : Keys K (Obj B)) (i : Fin (K+1)) : env v w (2+i.val) = j (v i) := by
    unfold env
    rw [keep (show 2+i.val < d by omega),get]
    rfl
  have right (v w : Keys K (Obj B)) (i : Fin (K+1)) : env v w (d+i.val) = j (w i) :=
    get _ _ _
  have fst (v w : Keys K (Obj B)) : env v w 0 = j x := by
    unfold env
    rw [keep (show 0 < d by omega),keep (by decide : 0 < 2)]
    rfl
  have snd (v w : Keys K (Obj B)) : env v w 1 = j z := by
    unfold env
    rw [keep (show 1 < d by omega),keep (by decide : 1 < 2)]
    rfl
  have link (v w : Keys K (Obj B)) : Script.Links j (slots K) (env v w) (inputs v x z) := by
    intro i
    by_cases e : i < K+1
    · simpa only [slots,inputs,if_pos e,dif_pos e] using left v w ⟨i,e⟩
    simp only [slots,inputs,if_neg e,dif_neg e]
    split <;> [exact fst _ _;exact snd _ _]
  have atKey (v w : Keys K (Obj B)) :
      (embed r).eval M ρ J (env v w) τ ↔ toLex (ρ ∘ j ∘ w) = t := by
    rw [embed_eval,a,← ofLex.injective.eq_iff,funext_iff]
    refine forall_congr' fun i => ?_
    simp only [Script.Form.eval,right,τ,Script.addr,dif_pos i.isLt,ofLex_toLex,comp_apply]
  have test (v w : Keys K (Obj B)) := b (J:=J) (τ:=τ) (σ:=env v w) (x:=v) (y:=w)
    c (left v w) (right v w)
  have eval (v w : Keys K (Obj B)) := h (J:=J) (τ:=τ) c (link v w) (snd v w)
  dsimp only [env,τ] at test atKey eval
  simp only [vec_eval c,both_eval,test,atKey,eval,stamped]
  constructor
  · rintro ⟨v,w,⟨s,rfl,rfl⟩,l,m⟩
    exact ⟨s,l,m⟩
  rintro ⟨s,l,m⟩
  exact ⟨_,_,⟨s,rfl,rfl⟩,l,m⟩

#print axioms timed
end R5HighAux.Old

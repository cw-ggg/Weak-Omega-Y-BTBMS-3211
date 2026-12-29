import R5HighAuxStamp

/-! 任意数据行调用，先验证输入序数并算旧部的前缀和。 -/
set_option autoImplicit false
namespace R5HighAux.Old
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux Function
open Thin Reduct HeadClock.OldDef
variable {K n : ℕ} {Z O : Type} {mem : Z → Z → Prop} {ρ : Z → O}
    {J : Fin n → Lex (Keys K O) → Z → Z → Prop} {σ : ℕ → Z} {τ : ℕ → O}

noncomputable def ords (p : Form K n) : ℕ → Form K n :=
  Nat.rec (motive:=fun _ => Form K n) p (fun i f => .someOrd i f)

theorem ords_succ (p : Form K n) (i : ℕ) :
    (ords p (i+1)).eval mem ρ J σ τ ↔ ∃ o, (ords p i).eval mem ρ J σ (update τ i o) := Iff.rfl

theorem ords_eval (p : Form K n) (m : ℕ) :
    (ords p m).eval mem ρ J σ τ ↔
      ∃ u : ℕ → O, p.eval mem ρ J σ (fun i => if i < m then u i else τ i) := by
  induction m generalizing τ with
  | zero =>
    simp only [ords,Nat.not_lt_zero,if_false]
    exact ⟨fun t => ⟨τ,t⟩,fun ⟨_,t⟩ => t⟩
  | succ n ih =>
    simp only [ords_succ,ih]
    have e (x : O) (u : ℕ → O) : (fun i => if i < n then u i else update τ n x i)
        = (fun i => if i < n+1 then update u n x i else τ i) := by
      funext i
      rcases lt_trichotomy i n with a|rfl|a
      · simp [a,a.ne,Nat.lt_succ_of_lt a]
      · simp
      simp [a.ne',Nat.not_lt.mpr a.le,show ¬i < n+1 by omega]
    simp only [e]
    exact ⟨fun ⟨x,u,h⟩ => ⟨_,h⟩,fun ⟨u,h⟩ => ⟨u n,u,by simpa using h⟩⟩

theorem old_eval (a : Fin n) (u : Keys K ℕ) (x y : ℕ) :
    (Form.old a u x y).eval mem ρ J σ τ ↔ J a (toLex (τ ∘ u)) (σ x) (σ y) := Iff.rfl

theorem consult (a : Fin n) (u : Keys K ℕ) (x y : ℕ) :
    ∃ q : Form K n, ∀ {O Z : Type} {mem : Z → Z → Prop} {ρ : Z → O}
        {J : Fin n → Lex (Keys K O) → Z → Z → Prop} {σ : ℕ → Z} {τ : ℕ → O},
      q.eval mem ρ J σ τ ↔ J a (toLex (ρ ∘ σ ∘ u)) (σ x) (σ y) := by
  obtain ⟨f,h⟩ := Script.every (fun i => Script.Form.atRank (K:=K) (u i) i.val)
  refine ⟨ords (both (embed f) (.old a Fin.val x y)) (K+1),?_⟩
  intro O Z mem ρ J σ τ
  simp only [ords_eval,both_eval,embed_eval,h,Script.Form.eval,old_eval]
  constructor
  · rintro ⟨v,a,b⟩
    have e : (fun i => if i < K+1 then v i else τ i) ∘ (@Fin.val (K+1)) =
        ρ ∘ σ ∘ u := funext fun i => (a i).symm
    rw [e] at b
    exact b
  intro b
  let v := Script.addr (ρ ∘ σ ∘ u)
  have e (i : Fin (K+1)) : (if i.val < K+1 then v i.val else τ i.val) =
      ρ (σ (u i)) := by simp only [if_pos i.isLt,v,Script.addr,dif_pos i.isLt,comp_apply]
  exact ⟨v,fun i => (e i).symm,by
    rw [show (fun i => if i < K+1 then v i else τ i) ∘ (@Fin.val (K+1)) =
        ρ ∘ σ ∘ u from funext e]
    exact b⟩

variable {B : Base}

noncomputable def clock (j : Obj B → Z) (ρ : Z → O) (t : Time K B) :=
  toLex (ρ ∘ j ∘ sums B t)

def block (K d : ℕ) : Keys K ℕ := fun i => d+i.val

theorem probe (a : Fin n) (u : Keys K ℕ) (x y d : ℕ)
    (hu : ∀ i, u i < d) (hx : x < d) (hy : y < d) :
    ∃ f : Form K n, ∀ {Z O : Type} {B : Base} {M : Z → Z → Prop} {ρ : Z → O}
        {J : Fin n → Lex (Keys K O) → Z → Z → Prop} {σ : ℕ → Z} {τ : ℕ → O}
        {j : Obj B → Z} {z : Keys K (Obj B)}, Copy K B j M ρ →
        (∀ i, σ (u i) = j (z i)) → (f.eval M ρ J σ τ ↔
          ∃ t, digits B t = z ∧ J a (clock j ρ t) (σ x) (σ y)) := by
  obtain ⟨p,h⟩ := stamp n u (block K d) (d+(K+1)) (fun i => by have := hu i; omega)
    (fun i => by unfold block; omega)
  obtain ⟨q,l⟩ := consult a (block K d) x y
  refine ⟨vec d (both p q) (K+1),?_⟩
  intro Z O B M ρ J σ τ j z c hz
  rw [vec_eval c]
  have e (v : Keys K (Obj B)) : write d σ (j ∘ v) ∘ block K d = j ∘ v :=
    funext fun i => get d _ i
  have t (v : Keys K (Obj B)) := h (x:=z) (y:=v) (σ:=write d σ (j ∘ v)) (τ:=τ) (J:=J)
    c (fun i => (keep (hu i) _).trans (hz i)) (fun i => congrFun (e v) i)
  simp only [both_eval,t,l,keep hx,keep hy,e,stamped,clock]
  constructor
  · rintro ⟨v,⟨s,k,rfl⟩,m⟩
    exact ⟨s,k,m⟩
  rintro ⟨s,k,m⟩
  exact ⟨_,⟨s,k,rfl⟩,m⟩

#print axioms probe
end R5HighAux.Old

import R5HighEmbedEvents
import R5HighEventsClock

/-! 登记谓词可读时，实际左右切的像、整张事件域及其时钟均可读。 -/
set_option autoImplicit false
namespace R5HighEmbed
open OmegaY.PTO.Gap Thin Reduct HeadClock HullTriangle Function BoundedDef
open HeadClock.OldDef (Base)
open R5HighAux.Old (Time digits digits_inj)
open R5HighEvents R5HighPay
noncomputable section
variable {K n : ℕ} {B : Base} {X : Type} {Γ : Set (X → B.U)}
  {live : Price B.H (n+1) K → Prop}

def Registered (live : Price B.H (n+1) K → Prop) :=
  ∀ {X : Type} {Γ : Set (X → B.U)} (h : Fin (n+2)) (t : X → Time K B),
    (∀ j, Term Γ (fun x => mark (ofLex (t x) j))) →
      Def B.V Γ (fun x => live (toLex (h,t x)))

theorem encode_bound (b : Bool) {v t : X → Time K B}
    (u : ∀ j, Term Γ (fun x => mark (ofLex (v x) j)))
    (w : ∀ j, Term Γ (fun x => mark (ofLex (t x) j))) :
    Def B.V Γ (fun x => t x = encode B K (toLex (v x,b))) := by
  refine (graph_bound (B:=B) b (u:=digits B ∘ v) (w:=digits B ∘ t) u w).congr ?_
  intro x
  simp only [Graph,comp_apply,digits_inj.eq_iff,exists_eq_left]
  exact eq_comm

theorem bare_terms {j : X → Num B.V} (l : Term Γ (fun x => (j x).val)) (a : Fin (K+1)) :
    Term Γ (fun x => mark (ofLex (Grid.bare K B (j x)) a)) := by
  by_cases e : a = Fin.last K
  · simp only [Grid.bare,ofLex_toLex,if_pos e]
    exact l
  simp only [Grid.bare,ofLex_toLex,if_neg e]
  exact Term.const _

theorem ground_bound {t : X → Time K B} (i j : Fin (n+6))
    (w : ∀ k, Term Γ (fun x => mark (ofLex (t x) k))) :
    Def B.V Γ (fun x => toLex (i,t x) = Grid.ground j) := by
  have a := visible i w
  have b : R5HighEvents.Visible Γ (fun _ => Grid.ground j : X → Stage K n B) :=
    fun _ => Term.const _
  exact ((stage_lt a b).neg.and (stage_lt b a).neg).congr fun _ => by
    rw [not_lt,not_lt,and_comm,le_antisymm_iff]

theorem detectable (h : Registered live) : (Grid.actual live).Detectable := by
  intro X Γ i t w
  have blanks : Def B.V Γ (fun x => ∃ j : Num B.V, ∃ b : Bool,
      j ≠ (BareNumbers.numbers B.H).zero ∧ i = 1 ∧ t x = encode B K (toLex (Grid.bare K B j,b))) := by
    refine Def.existsNum B.H ?_
    intro Y Δ π m j a
    refine Def.any B.H.height fun b => Def.and ?_ ((Def.constProp B.H.height _).and
      (encode_bound (v:=Grid.bare K B ∘ j) (t:=t ∘ π) b (bare_terms (j:=j) a) (fun k => m.term (w k))))
    exact (Def.eq a (Term.const (BareNumbers.numbers B.H).zero.val)).neg.congr
      fun _ => not_congr Subtype.val_inj
  have highs : Def B.V Γ (fun x => ∃ j : Fin (n+2), ∃ v : Time K B, ∃ b : Bool,
      live (toLex (j,v)) ∧ i = R5HighUp.priceIndex j ∧ t x = encode B K (toLex (v,b))) := by
    refine Def.any B.H.height fun j => exTime ?_
    intro Y Δ π m v a
    exact Def.any B.H.height fun b => (h j v a).and ((Def.constProp B.H.height _).and
      (encode_bound (v:=v) (t:=t ∘ π) b a (fun k => m.term (w k))))
  refine (ground_bound i 0 w).or ((ground_bound i 2 w).or
    ((ground_bound i (Fin.last (n+5)) w).or ((blanks.or highs).congr ?_)))
  intro x
  constructor
  · rintro (⟨j,b,a,rfl,e⟩|⟨j,v,b,a,rfl,e⟩)
    · exact ⟨toLex (.inl j),b,a,congrArg toLex (Prod.ext rfl e)⟩
    exact ⟨toLex (.inr (toLex (j,v))),b,a,congrArg toLex (Prod.ext rfl e)⟩
  rintro ⟨q,b,a,e⟩
  obtain ⟨j|p,rfl⟩ := toLex.surjective q
  · exact .inl ⟨j,b,a,Prod.mk.inj (toLex.injective e)⟩
  obtain ⟨⟨j,v⟩,rfl⟩ := toLex.surjective p
  exact .inr ⟨j,v,b,a,Prod.mk.inj (toLex.injective e)⟩

open R5HighAux.Old (Code inputs Stored Oracle)

/-- 登记式可用完整表原子。每个顶字数给一条固定旧式，参数与整表一致。 -/
theorem registered_code {r : ℕ} {T : HeadClock.OldDef.Obj B → Oracle K r B}
    (h : Stored B T) (p : Fin (n+2) → Code K r) (z : HeadClock.OldDef.Obj B)
    (spec : ∀ j t, (p j).eval (T z) (inputs (digits B t) z z) ↔ live (toLex (j,t))) :
    Registered live := by
  intro X Γ j v l
  refine ((p j).bounded h (v:=fun x => inputs (digits B (v x)) z z) (z:=fun _ => z)
    ?_ (Term.const _)).congr (fun _ => spec _ _)
  intro k
  unfold inputs
  split_ifs
  · exact l _
  all_goals exact Term.const _

end
end R5HighEmbed

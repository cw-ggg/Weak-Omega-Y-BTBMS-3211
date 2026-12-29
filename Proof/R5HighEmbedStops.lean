import R5HighEmbedPrice
import R5HighEventsScan

/-! 纯空及正高价格图给出首个未付测试的有界定义，R₁ 之前不查询正高价格。 -/
set_option autoImplicit false
namespace R5HighEmbed
open OmegaY.PTO.Gap Thin Reduct HeadClock HullTriangle Function BoundedDef
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old (Time)
open R5HighEvents R5HighPay
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {K n : ℕ} {B : Base} {X : Type} {Γ : Set (X → B.U)}
  {live : Price B.H (n+1) K → Prop}

theorem paid_bound (i : Fin (n+6)) (e : Stage K n B) {t : X → Time K B}
    (l : ∀ j, Term Γ (fun x => mark (ofLex (t x) j))) :
    Def B.V Γ (fun x => toLex (i,encode B K (toLex (t x,true))) ≤ e) := by
  have h : Def B.V Γ (fun x => ∃ v, v = encode B K (toLex (t x,true)) ∧ toLex (i,v) ≤ e) := by
    refine exTime ?_
    intro Y Δ π m v a
    exact (encode_bound (v:=t ∘ π) (t:=v) true (fun j => m.term (l j)) a).and
      ((stage_lt (s:=fun _ => e) (fun _ => Term.const _) (visible i a)).neg.congr fun _ => not_lt)
  exact h.congr fun _ => by simp

theorem blank_paid (e : (Grid.actual live).E) :
    Def B.V {nat} (fun j => (Grid.actual live).bill (toLex (.inl j)) ≤ e.val) := by
  let z := (BareNumbers.numbers B.H).zero
  have u : Term {nat} (nat (V:=B.V)) := .inl rfl
  have a : Def B.V {nat} (fun j => j = z) :=
    (Def.eq u (Term.const z.val)).congr fun _ => Subtype.val_inj
  refine (a.or (paid_bound 1 e.val (t:=Grid.bare K B) (bare_terms (j:=id) u))).congr ?_
  intro j
  by_cases l : j = z
  · subst j
    exact iff_of_true (.inl rfl) ((Grid.actual live).bill_free.le.trans ((Grid.actual live).bounds e).1)
  rw [or_iff_right l,(Grid.actual live).bill_active (q:=toLex (.inl j)) l]
  rfl

local instance : LinearOrder (Num B.V) := numOrder B.H

theorem stops (L : Tariff (Grid.actual live)) (e : (Grid.actual live).E) (x : Obj B)
    (physical : ∀ j, j < L.len x → ∀ i, L.cost x j = toLex (.inl i) → i = j)
    (blank : Def B.V {nat} (fun j => j < L.len x ∧ L.cost x j = toLex (.inl j)))
    (high : (Grid.actual live).mid < e →
      ∀ {X : Type} {Γ : Set (X → B.U)} (j : X → Num B.V), Term Γ (fun y => (j y).val) →
      ∀ (h : Fin (n+2)) (v : X → Time K B), (∀ a, Term Γ (fun y => mark (ofLex (v y) a))) →
        Def B.V Γ (fun y => j y < L.len x ∧ L.cost x (j y) = toLex (.inr (toLex (h,v y))))) :
    Def B.V {nat} (L.Stops e x) := by
  let G := Grid.actual live
  have pos : Def B.V {nat} (fun j => ∃ h : Fin (n+2), ∃ v : Time K B,
      (j < L.len x ∧ L.cost x j = toLex (.inr (toLex (h,v)))) ∧
      G.slot (toLex (.inr (toLex (h,v)))) true ≤ e.val) := by
    by_cases l : G.mid < e
    · refine Def.any B.H.height fun h => exTime ?_
      intro Y Δ π m v p
      exact (high l π (m.term (.inl rfl : Term {nat} (nat (V:=B.V)))) h v p).and
        (paid_bound (R5HighUp.priceIndex h) e.val (t:=v) p)
    refine (Def.constProp B.H.height False).congr fun _ => iff_of_false id ?_
    rintro ⟨h,v,_,p⟩
    exact l ((G.high_gt _ _).trans_le p)
  refine ((blank.and (blank_paid e)).or pos).neg.congr fun j => not_congr ?_
  constructor
  · rintro (⟨⟨l,k⟩,p⟩|⟨h,v,⟨l,k⟩,p⟩)
    · exact ⟨l,by rw [k]; exact p⟩
    exact ⟨l,by rw [k,Grid.bill,Grid.free,if_neg (fun t => Sum.inr_ne_inl (toLex.injective t))]; exact p⟩
  rintro ⟨l,k⟩
  generalize eq : L.cost x j = q at k ⊢
  obtain ⟨i|p,rfl⟩ := toLex.surjective q
  · obtain rfl := physical j l i eq
    exact .inl ⟨⟨l,rfl⟩,k⟩
  obtain ⟨⟨h,v⟩,rfl⟩ := toLex.surjective p
  rw [Grid.bill,Grid.free,if_neg (fun t => Sum.inr_ne_inl (toLex.injective t))] at k
  exact .inr ⟨h,v,⟨l,rfl⟩,k⟩

end
end R5HighEmbed

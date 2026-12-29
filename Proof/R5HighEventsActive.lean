import R5HighEventsRows
import R5HighEmbedDef

/-! 每个实际位置的活性式。只把未改写时刻的实价登记式作为输入。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighEvents.Active
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open R5HighBody R5HighAux.Old
open R5HighUp (priceIndex)
open R5HighEmbed (encode digit_graph)
noncomputable section
variable {B : Base} {K r n : ℕ} {J : Oracle K r B} {z : Obj B} {t : Time K B}

theorem bottom_def (K : ℕ) : Def (Set.range slot) (fun B v =>
    ∀ i : Fin (K+1), v i.val = ordObj B (zero B.H)) :=
  Def.finite fun i => (slot_term i.val).graph.eq (zero_graph _)

def bottom (K r : ℕ) := (pureCode K r (bottom_def K)).choose

theorem bottom_eval : (bottom K r).eval J (R5HighBody.base t z) ↔
    t = toLex (fun _ => zero B.H) := by
  rw [bottom,(pureCode K r (bottom_def K)).choose_spec]
  simp only [R5HighBody.base,inputs,dif_pos (Fin.isLt _),digits,comp_apply,ordObj,(obj_inj B.H).eq_iff]
  exact funext_iff.symm.trans ofLex.injective.eq_iff

theorem bare_def (K : ℕ) (b : Bool) : Def (Set.range slot) (fun B v =>
    ∃ i : Num B.V, i ≠ (BareNumbers.numbers B.H).zero ∧
      digits B (encode B K (toLex (Grid.bare K B i,b))) = v ∘ Fin.val) := by
  apply Def.exNum
  intro Y Δ π m i h
  refine Def.and ((h.graph.eq (origin_graph Δ)).neg.congr ?_) ?_
  · exact fun B y => not_congr (OldInduction.old_inj B.H).eq_iff
  have a (j : Fin (K+1)) : GraphOf Δ (fun B y => digits B (Grid.bare K B (i B y)) j) := by
    by_cases e : j = Fin.last K
    · simp only [digits,Grid.bare,comp_apply,ofLex_toLex,if_pos e]; exact h.graph
    simp only [digits,Grid.bare,comp_apply,ofLex_toLex,if_neg e]; exact zero_graph _
  refine (Def.finite (p:=fun j B y => digits B (encode B K (toLex (Grid.bare K B (i B y),b))) j =
      π B y j.val) (fun j => (digit_graph (t:=fun B y => Grid.bare K B (i B y)) b a j).eq
        (m (slot_term j.val)).graph)).congr ?_
  exact fun _ _ => funext_iff.symm

def bare (K r : ℕ) (b : Bool) := (pureCode K r (bare_def K b)).choose

theorem bare_eval (b : Bool) : (bare K r b).eval J (R5HighBody.base t z) ↔
    ∃ i : Num B.V, i ≠ (BareNumbers.numbers B.H).zero ∧ encode B K (toLex (Grid.bare K B i,b)) = t := by
  rw [bare,(pureCode K r (bare_def K b)).choose_spec]
  have h : R5HighBody.base t z ∘ Fin.val = digits B t := by
    funext j; simp only [comp_apply,R5HighBody.base,inputs,dif_pos j.isLt]
  simp only [h,digits_inj.eq_iff]

def shift (K : ℕ) (i : Fin (K+1)) := K+1+i.val

theorem high_def (K : ℕ) (b : Bool) : Def (Set.range slot) (fun B v =>
    R5HighEmbed.Graph b B (v ∘ Fin.val) (v ∘ shift K)) := R5HighEmbed.graph_def (Γ:=Set.range slot) b
  (u:=fun _ v => v ∘ (Fin.val : Fin (K+1) → ℕ)) (w:=fun _ v => v ∘ shift K)
  (fun _ => slot_term _) (fun _ => slot_term _)

def high (f : Code K r) (b : Bool) : Code K r :=
  (allVec (Code.both (pureCode K r (high_def K b)).choose (reindex f (shiftBase K))).neg (K+1)).neg

theorem high_eval (f : Code K r) (b : Bool) : (high f b).eval J (R5HighBody.base t z) ↔
    ∃ s : Time K B, encode B K (toLex (s,b)) = t ∧ f.eval J (R5HighBody.base s z) := by
  let a := fun v : Time K B => stack (ofLex v) (R5HighBody.base t z)
  have h (v : Time K B) : a v ∘ shiftBase K = R5HighBody.base v z := by
    funext i
    by_cases e : i < K+1
    · simp only [comp_apply,shiftBase,if_pos e,a,stack,dif_pos e,R5HighBody.base,inputs,digits]
    simp [a,stack,shiftBase,e,R5HighBody.base,inputs]; split_ifs <;> first | rfl | omega
  have l (v : Time K B) : a v ∘ Fin.val = digits B v := by
    funext i; simp only [comp_apply,a,stack,dif_pos i.isLt]; rfl
  have u (v : Time K B) : a v ∘ shift K = digits B t := by
    funext i
    simp only [comp_apply,a,stack,shift,dif_neg (show ¬K+1+i.val < K+1 by omega),
      Nat.add_sub_cancel_left,R5HighBody.base,inputs,dif_pos i.isLt]
  let c := (Code.both (pureCode K r (high_def K b)).choose (reindex f (shiftBase K))).neg
  change ¬ (allVec c (K+1)).eval J (R5HighBody.base t z) ↔ _
  rw [allVec_eval]
  rw [not_forall]
  refine exists_congr fun v => ?_
  change (¬¬ ((pureCode K r (high_def K b)).choose.eval J (a (toLex v)) ∧
    (reindex f (shiftBase K)).eval J (a (toLex v)))) ↔ _
  rw [not_not,(pureCode K r (high_def K b)).choose_spec,reindex_eval,h]
  simp only [R5HighEmbed.Graph,l,u,digits_inj.eq_iff,exists_eq_left]
  rfl

abbrev Registry (K n : ℕ) := ∀ i : Fin (n+6), ∀ h : Fin (n+2), i = priceIndex h → Code K (i.val+1)

def gate (q : Prop) [Decidable q] (a : q → Code K r) : Code K r :=
  if h : q then a h else (pureCode K r (Def.top (Set.range slot))).choose.neg

theorem gate_eval (q : Prop) [Decidable q] (a : q → Code K r) (v : Env B) :
    (gate q a).eval J v ↔ ∃ h, (a h).eval J v := by
  unfold gate
  split
  · next h => exact ⟨fun t => ⟨h,t⟩,fun ⟨_,t⟩ => t⟩
  next h =>
    refine iff_of_false ?_ (fun t => h t.choose)
    intro no
    exact no (((pureCode K r (Def.top (Set.range slot))).choose_spec J v).mpr trivial)

def someRow (m : ℕ) (a : Fin m → Code K r) := (allRows m fun j => (a j).neg).neg

theorem someRow_eval (m : ℕ) (a : Fin m → Code K r) (v : Env B) :
    (someRow m a).eval J v ↔ ∃ j, (a j).eval J v := by
  change ¬ (allRows m (fun j => (a j).neg)).eval J v ↔ _
  rw [allRows_eval,not_forall]
  exact exists_congr fun _ => not_not

def stages (f : Registry K n) : Tables K (n+6) := fun i =>
  R5HighBody.alt (gate (i = 0 ∨ i = 2 ∨ i = Fin.last (n+5)) fun _ => bottom K _)
    (R5HighBody.alt (gate (i = 1) fun _ => R5HighBody.alt (bare K _ false) (bare K _ true))
      (someRow (n+2) fun h => gate (i = priceIndex h) fun e =>
        R5HighBody.alt (high (f i h e) false) (high (f i h e) true)))

theorem stages_eval (f : Registry K n) (live : R5HighPay.Price B.H (n+1) K → Prop)
    (i : Fin (n+6)) (t : Time K B) (J : Oracle K (i.val+1) B) (z : Obj B)
    (ok : ∀ h e s, (f i h e).eval J (R5HighBody.base s z) ↔ live (toLex (h,s))) :
    (stages f i).eval J (R5HighBody.base t z) ↔ (Grid.actual live).Valid (toLex (i,t)) := by
  simp only [stages,alt_eval,gate_eval,bottom_eval,bare_eval,someRow_eval,high_eval,ok]
  constructor
  · rintro (⟨rfl|rfl|rfl,rfl⟩|⟨rfl,⟨j,l,rfl⟩|⟨j,l,rfl⟩⟩|⟨h,rfl,⟨s,rfl,l⟩|⟨s,rfl,l⟩⟩)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr ⟨toLex (.inl j),false,l,rfl⟩))
    · exact .inr (.inr (.inr ⟨toLex (.inl j),true,l,rfl⟩))
    · exact .inr (.inr (.inr ⟨toLex (.inr (toLex (h,s))),false,l,rfl⟩))
    exact .inr (.inr (.inr ⟨toLex (.inr (toLex (h,s))),true,l,rfl⟩))
  rintro (a|a|a|⟨q,b,l,e⟩)
  · obtain ⟨u,v⟩ := Prod.mk.inj (toLex.injective a); exact .inl ⟨.inl u,v⟩
  · obtain ⟨u,v⟩ := Prod.mk.inj (toLex.injective a); exact .inl ⟨.inr (.inl u),v⟩
  · obtain ⟨u,v⟩ := Prod.mk.inj (toLex.injective a); exact .inl ⟨.inr (.inr u),v⟩
  obtain ⟨j|p,rfl⟩ := toLex.surjective q
  · obtain ⟨u,v⟩ := Prod.mk.inj (toLex.injective e)
    cases b
    · exact .inr (.inl ⟨u,.inl ⟨j,l,v.symm⟩⟩)
    exact .inr (.inl ⟨u,.inr ⟨j,l,v.symm⟩⟩)
  obtain ⟨⟨h,s⟩,rfl⟩ := toLex.surjective p
  obtain ⟨u,v⟩ := Prod.mk.inj (toLex.injective e)
  cases b
  · exact .inr (.inr ⟨h,u,.inl ⟨s,v.symm,l⟩⟩)
  exact .inr (.inr ⟨h,u,.inr ⟨s,v.symm,l⟩⟩)

end
end R5HighEvents.Active

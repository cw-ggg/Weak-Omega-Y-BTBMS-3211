import R5ZHZYCut
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5ZHZYCut
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WordPrice
open LetterHeight (bump_printed strict_bump)
variable {x u c t p i j k n y z b : ℕ} {a l : Letter} {s q P Q : Row} {v r β : Word} {E F : Expr}
/-! 弱、严格阈值的共同祖先链。 -/
theorem strict_bound (s : Row) (h : i < s.length) : bound s i < bound s (i+1) := by
  rw [bound,bound,List.take_succ_eq_append_getElem h,price,price,letters,letters,List.map_append,
    ν,ν,List.foldl_append]
  exact lt_push ..

theorem valid_cases (h : Valid x a) : a = e ∨ a = w ∨ (∃ q, q < x ∧ a = d q) ∨ a = S := by
  cases a using WithBot.recBotCoe with
  | bot => exact .inl rfl
  | coe b =>
    cases b using WithBot.recBotCoe with
    | bot => exact .inr (.inl rfl)
    | coe z =>
      obtain ⟨i,l,rfl⟩ : ∃ i l, z = toLex (i,l) := ⟨(ofLex z).1,(ofLex z).2,rfl⟩
      have tz : ¬ S < (↑(LetterHeight.atom i l) : Letter) := h.1.not_gt
      rw [S,WithBot.coe_lt_coe,LetterHeight.atom_lt] at tz
      have hi : i = 0 := by omega
      subst i
      cases l using WithTop.recTopCoe with
      | top => exact .inr (.inr (.inr rfl))
      | coe q =>
        have hq : (q : WithTop ℕ) = ⊤ ∨ (q : WithTop ℕ) < x := h.2
        exact .inr (.inr (.inl ⟨q,WithTop.coe_lt_coe.mp (hq.resolve_left WithTop.coe_ne_top),rfl⟩))

theorem chain (g : Generated E) (sh : Shape E) (h : Path E v u c) (l : Path E v u p)
    (le : p ≤ c) : Path E v c p := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rcases h.cases_head with eq|⟨y,f,t⟩
    · rwa [←eq]
    rcases l.cases_head with eq|⟨z,a,b⟩
    · have hc := path_le h;rw [show c = p by omega]
    have ly := f.lt
    have lz := a.lt
    obtain ⟨s,rs,eq,⟨i,hi,rfl,vi⟩⟩ := f
    obtain ⟨j,hj,rfl,vj⟩ := (hit_iff rs eq).mp a
    rcases le_total i j with ij|ji
    · exact ih _ ly t ((along g sh rs eq hi hj ij vi).trans b)
    exact ih _ lz ((along g sh rs eq hj hi ji vj).trans t) b

theorem strict_iff : StrictHop E v u p ↔ Hop E (v ++ [e]) u p := by
  have less : v < v ++ [e] := by
    induction v with
    | nil => exact List.nil_lt_cons ..
    | cons _ _ ih => exact List.cons_lt_cons_self.mpr ih
  constructor
  · rintro ⟨s,rs,eq,i,hi,rfl,l⟩
    exact ⟨s,rs,eq,i,hi,rfl,le_of_not_gt (fun h => l.not_ge (lowerE _ _ h))⟩
  rintro ⟨s,rs,eq,i,hi,rfl,l⟩
  exact ⟨s,rs,eq,i,hi,rfl,less.trans_le l⟩

theorem chain_strict (g : Generated E) (sh : Shape E)
    (h : Relation.ReflTransGen (StrictHop E v) u c) (l : Relation.ReflTransGen (StrictHop E v) u p)
    (le : p ≤ c) : Relation.ReflTransGen (StrictHop E v) c p := by
  have e : StrictHop E v = Hop E (v ++ [e]) := by funext a b;exact propext strict_iff
  rw [e] at h l ⊢
  exact chain g sh h l le
end R5ZHZYCut

import R5ZOYFees

/-! §7.1 非纯私片中的一棵重树。下一层低片按其序型比较，底元代表空低片。
    每片尾随的普通值在这一步保持原样，不在本模块处理普通幂和的编码。 -/
namespace R5Z.OY
namespace Private

abbrev Tree (α β : Type) := Lex (α × β)
abbrev Piece (α β : Type) := List (Tree α β)
abbrev Price (α β : Type) := Lex (α × Piece α β)
variable {α β : Type} [LinearOrder α] [LinearOrder β] [OrderBot β]
    {G F : α} {x y : Tree α β} {V W : Piece α β}

def leaf (β : Type) [LinearOrder β] [OrderBot β] (G : α) : Tree α β := toLex (G,⊥)

/-- 所有低孩子头不高于母头，低片按树非增。 -/
def Good (G : α) (V : Piece α β) : Prop := Desc V ∧ ∀ x ∈ V, (ofLex x).1 ≤ G

def keep (G : α) (x : Tree α β) : Prop := (ofLex x).1 = G ∧ (ofLex x).2 ≠ ⊥

instance keepDecidable (G : α) (x : Tree α β) : Decidable (keep G x) := by
  unfold keep
  infer_instance

def contract (G : α) (V : Piece α β) : Piece α β :=
  match V with
  | [] => [leaf β G]
  | x :: W => if keep G x then x :: W else leaf β G :: x :: W

def bill (x : Tree α β) (V : Piece α β) : Price α β :=
  toLex ((ofLex x).1, if (ofLex x).2 = ⊥ then V else x :: V)

omit [LinearOrder α] in
theorem bill_leaf (G : α) (V : Piece α β) : bill (leaf β G) V = toLex (G,V) := by
  simp [bill,leaf]

theorem bill_contract (G : α) (V : Piece α β) :
    ∃ x W, contract G V = x :: W ∧ bill x W = toLex (G,V) := by
  cases V with
  | nil => exact ⟨_,_,rfl,bill_leaf G []⟩
  | cons x V =>
    rw [contract]
    split
    · rename_i z
      exact ⟨x,V,rfl,by rw [bill,if_neg z.2,z.1]⟩
    exact ⟨_,_,rfl,bill_leaf G _⟩

theorem contract_bill (p : Desc (x :: V)) :
    contract (ofLex (bill x V)).1 (ofLex (bill x V)).2 = x :: V := by
  by_cases h : (ofLex x).2 = ⊥
  · have t : leaf β (ofLex x).1 = x := by
      apply ofLex.injective
      exact Prod.ext rfl h.symm
    simp only [bill,ofLex_toLex,if_pos h]
    cases V with
    | nil => rw [contract,t]
    | cons y V =>
      have z : ¬ keep (ofLex x).1 y := by
        intro e
        have l := p.le (b := y) List.mem_cons_self
        rcases Prod.Lex.le_iff.mp l with b|⟨_,b⟩
        · exact b.ne e.1
        exact e.2 (le_antisymm (b.trans_eq h) bot_le)
      rw [contract,if_neg z,t]
  have t : keep (ofLex x).1 x := ⟨rfl,h⟩
  simp [bill,h,contract,t]

theorem below_leaf (p : Good G (x :: V)) (e : ¬ keep G x) : x ≤ leaf β G := by
  rcases (p.2 x List.mem_cons_self).eq_or_lt with t|t
  · have b : (ofLex x).2 = ⊥ := by_contra fun z => e ⟨t,z⟩
    exact Prod.Lex.le_iff.mpr (.inr ⟨t,b.le⟩)
  exact Prod.Lex.le_iff.mpr (.inl t)

theorem contract_desc (p : Good G V) : Desc (contract G V) := by
  cases V with
  | nil => simp [contract,Desc]
  | cons x V =>
    rw [contract]
    split
    · exact p.1
    rename_i z
    refine List.pairwise_cons.mpr ⟨?_,p.1⟩
    intro y u
    rcases List.mem_cons.mp u with rfl|u
    · exact below_leaf p z
    exact (p.1.le u).trans (below_leaf p z)

theorem keep_gt (e : keep G x) : leaf β G < x :=
  Prod.Lex.lt_iff.mpr (.inr ⟨e.1.symm,lt_of_le_of_ne bot_le e.2.symm⟩)


theorem contract_cases (p : Good G V) :
    (contract G V = leaf β G :: V ∧ ∀ y W, V = y :: W → y ≤ leaf β G) ∨
    (contract G V = V ∧ ∃ x W, V = x :: W ∧ keep G x) := by
  cases V with
  | nil => exact .inl ⟨rfl,by simp⟩
  | cons x V =>
    rw [contract]
    split
    · exact .inr ⟨rfl,x,V,rfl,by assumption⟩
    rename_i z
    exact .inl ⟨rfl,fun y W h => (List.cons.inj h).1.symm.trans_le (below_leaf p z)⟩

theorem same_head_strict (p : Good G V) (q : Good G W) (l : V < W) :
    contract G V < contract G W := by
  rcases contract_cases p with ⟨e,_⟩|⟨e,x,U,rfl,b⟩
  · rcases contract_cases q with ⟨t,_⟩|⟨t,y,T,rfl,h⟩
    · rw [e,t]; exact List.Lex.cons l
    rw [e,t]; exact List.Lex.rel (keep_gt h)
  rcases contract_cases q with ⟨_,t⟩|⟨t,_⟩
  · cases W with
    | nil => exact (List.not_lt_nil _ l).elim
    | cons y W =>
      exact (l.not_ge (consLe.mpr (.inl ((t y W rfl).trans_lt (keep_gt b))))).elim
  rw [e,t];exact l

theorem contract_strict (p : Good G V) (q : Good F W)
    (l : (toLex (G,V) : Price α β) < toLex (F,W)) : contract G V < contract F W := by
  rw [Prod.Lex.lt_iff] at l
  change G < F ∨ G = F ∧ V < W at l
  rcases l with z|⟨rfl,z⟩
  · obtain ⟨x,T,e,b⟩ := bill_contract G V
    obtain ⟨y,S,t,c⟩ := bill_contract F W
    rw [e,t]
    have u : (ofLex x).1 = G := congrArg (fun w => (ofLex w).1) b
    have v : (ofLex y).1 = F := congrArg (fun w => (ofLex w).1) c
    exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl ((u.trans_lt z).trans_eq v.symm)))
  exact same_head_strict p q z

end Private
end R5Z.OY

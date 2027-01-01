import R5ZHZYBare
/-! 固定整个 Q 前缀。由末裸头的父号逐次降到零，得到紧接其所有外列延长的端点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZBareReverse
open R5ZHZYBare R5ZHZYCut
open R5PointAnchor (code gen child)
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5WReselectReview (Cut)
noncomputable section
variable {n i : ℕ}

def baseRow (n : ℕ) : Row := [(n,d n),(n,e)]
def gateCode (n i : ℕ) := (code (A n)).snoc ((R5ZHZYCut.physical (n+1) (baseRow n)).snoc (i+1) .nil)

theorem start (n : ℕ) : R4Prefix.Path (gateCode n n) (code (A (n+1))) := by
  have don := donors (shape n) (len n) (Nat.succ_pos n) (P:=[]) (p:=n) (a:=S)
    (.inr ⟨n,S,[],rfl,rfl,ew.trans ((wd n).trans (dS n))⟩)
  have g := gen (A (n+1))
  rw [code_succ] at g ⊢
  exact write (a:=S) (v:=[d n,e]) don g (validS _)
    (by simp [WordPrice.Desc,show e ≤ d n from bot_le]) (by
      intro z h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨validD (Nat.lt_succ_self _),dS _⟩
      obtain rfl := List.mem_singleton.mp h
      exact ⟨validE _,ew.trans ((wd n).trans (dS n))⟩)

theorem read_base (n : ℕ) : Read (n+1) (baseRow n) := by
  refine ⟨?_,.inr ⟨n,d n,_,rfl,rfl,ew.trans (wd _)⟩⟩
  intro z h
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨Nat.lt_succ_self _,validD (Nat.lt_succ_self _)⟩
  obtain rfl := List.mem_singleton.mp h
  exact ⟨Nat.lt_succ_self _,validE _⟩

theorem contract (n i : ℕ) : R5ZHZYCut.seam (i+1) 0 [(i,S)] (baseRow n) = baseRow n ++ [(i,S)] := by
  have es : e < S := ew.trans ((wd n).trans (dS n))
  simp [R5ZHZYCut.seam,baseRow,survivors,letters,WordPrice.cursor,shift,bump,
    (dS n).not_gt,(dS n).ne',es.not_gt,es.ne']

theorem descend (l : i < n) (h : Generated (gateCode n (i+1))) :
    R4Prefix.Path (gateCode n i) (gateCode n (i+1)) := by
  obtain ⟨F,s,step,p⟩ := spliceRun (shape n) (List.prefix_refl _) (len n) (Nat.succ_lt_succ l)
    (read_base n) 1
  have g := R4Prefix.generated h (.single step)
  have eq : s = [(i,S)] := unique p.rs.good
    (show Good (i+1) [(i,S)] from fun x hx => by
      obtain rfl := List.mem_singleton.mp hx;exact ⟨Nat.lt_succ_self _,validS _⟩)
    (Option.some.inj (p.root.symm.trans (R5ZHZYMountain.array_col (rawA n) l)))
  subst s
  have hit := p.atSeam 0 (by decide)
  rw [Nat.zero_mul,Nat.add_zero,contract,R5ZHZYCut.snoc] at hit
  obtain ⟨hx,t⟩ := List.getElem?_eq_some_iff.mp hit
  have keep : F.columns.take (n+1) = (code (A n)).columns := by
    apply List.ext_getElem?
    intro j
    by_cases b : j < n+1
    · rw [List.getElem?_take_of_lt b,p.keep _ b]
    rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by rw [R5ZHZYBare.len];omega)]
  let G := (code (A n)).snoc ((R5ZHZYCut.physical (n+1) (baseRow n)).snoc (i+1) (height (n+1) S))
  have cut : G.columns <+: F.columns := by
    have eq : F.columns.take (n+1+1) = G.columns := by
      rw [List.take_succ_eq_append_getElem hx,keep,t];rfl
    rw [←eq];exact List.take_prefix ..
  have path := R4Prefix.Archive.atom g (R4Prefix.AtomPrefix.columns (x:=F) (y:=G) cut)
  exact (R4Prefix.to_bare (R4Prefix.generated g path)).trans (path.trans (.single step))

theorem gate_path (n : ℕ) : R4Prefix.Path (gateCode n 0) (code (A (n+1))) := by
  suffices ∀ i, i ≤ n → R4Prefix.Path (gateCode n i) (code (A (n+1))) from this 0 (Nat.zero_le _)
  intro i l
  induction l using Nat.decreasingInduction with
  | self => exact start _
  | of_succ i h ih => exact (descend h (R4Prefix.generated (gen _) ih)).trans ih

def gate (n : ℕ) := tip n [(n,stack n 0 1),(n,.empty),(0,.empty)]

def W (n : ℕ) : Cut := (R5PointAnchor.of_path (x:=A (n+1)) (gate_path n)).choose

theorem codeW (n : ℕ) : code (W n) = gateCode n 0 :=
  (R5PointAnchor.of_path (x:=A (n+1)) (gate_path n)).choose_spec.1

theorem rawW (n : ℕ) : (W n).val.val = gate n := by
  apply R4Validity.enc_injective
  rw [gate,tip_enc]
  change code (W n) = _
  rw [codeW]
  simp only [stack_succ,stack_zero,R4Validity.col,R4Validity.cell,R4Validity.enc_empty,R4Validity.enc_node,
    List.map_cons,List.map_nil];rfl
end
end R5ZBareReverse

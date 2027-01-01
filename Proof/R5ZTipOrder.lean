import R5ZTipOrderRun

namespace R5ZTipOrder
open R5ZTipStruct
open R5ZTipTails (PlainTree PlainTip PlainPacket plain_resolve)
open R5Z.Cantor (Codec)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]

noncomputable def weak (l : List (Tip (List ℕ))) (d : All (Valid Y.weak).tip l) (n : ℕ) :
    Book (List ℕ) := ⟨Y.weak,Codec.words,R5Z.Cantor.Y,[],nativeY,l,d,n⟩

noncomputable def regular (l : List (Tip BTBMS.Forest)) (d : All (Valid ordinary).tip l) (n : ℕ) :
    Book BTBMS.Forest := ⟨ordinary,Codec.forests,R5Z.Cantor.B,.empty,nativeBT,l,d,n⟩

omit [SizeOf X] [SizeOf Z] in
theorem smaller {G : X → Z → Prop} (fn : ∀ ⦃a b c⦄, G a b → G a c → b = c)
    (lt : ∀ ⦃a b c d⦄, G a b → G c d → a < c → b < d) : Preserves (· < ·) (· < ·) G := by
  have reflect : ∀ ⦃a b c d⦄, G a b → G c d → b < d → a < c := by
    intro a b c d h k l
    rcases lt_trichotomy a c with i|rfl|i
    · exact i
    · exact (l.ne (fn h k)).elim
    exact (l.not_gt (lt k h i)).elim
  exact fun _ _ _ _ h k => Same.linear ⟨lt h k,reflect h k⟩ ⟨lt k h,reflect k h⟩

noncomputable def plainScope (A : Book X) : Scope X :=
  ⟨PlainTip A.N,PlainTree A.N,PlainPacket A.N,fun _ => False,tips A.side⟩

theorem plain (A : Book X) (B : Book Z) (f : X → Option Z) (m : ℕ) :
    Local A B (fun _ _ => False) ⟨A.C.changeSmall B.C,f⟩ (plainScope A) m where
  small := rfl
  tail := by rintro _ _ ⟨_,h⟩;exact h
  tree := by rintro _ _ ⟨a,b⟩;exact ⟨a,b⟩
  kids := by rintro _ _ ⟨a,_⟩;exact a
  fees := by intro _ _ _ h;cases h with | odd p _ => exact p
  high := by intro _ _ _ h;cases h with | odd _ p => exact p
  atom := by intro _ _ _ h;cases h
  even := by intro _ _ _ h;cases h

/-- 没有一般偶头时，双宿主、普通尾和任意嵌套收费均直接成立。 -/
theorem plain_pair (A : Book X) (B : Book Z) (f : X → Option Z) (g : Z → Option X)
    (h k : X) (z u : Z) {l t : List (Tree X)} {n r : ℕ}
    (a : All (PlainTree A.N) l) (b : All (PlainTree A.N) t) (i : sizeOf l < n) (j : sizeOf t < r) :
    let F := resolveTrees A.code B.code ⟨A.C.changeSmall B.C,f⟩
    let D := resolveTrees B.code A.code ⟨B.C.changeSmall A.C,g⟩
    ∃ x y, F h n l = some ([],x) ∧ F k r t = some ([],y) ∧ D z n x = some ([],l) ∧
      D u r y = some ([],t) ∧ Same (forestLT A.side) (forestLT B.side) l t x y ∧
      (Desc A.side l ↔ Desc B.side x) ∧ (Desc A.side t ↔ Desc B.side y) := by
  obtain ⟨x,p,q,_⟩ := plain_resolve (a:=A.code) (b:=B.code) A.native.ready B.native.ready rfl rfl f g h z a i
  obtain ⟨y,s,v,_⟩ := plain_resolve (a:=A.code) (b:=B.code) A.native.ready B.native.ready rfl rfl f g k u b j
  have o : Preserves (fun x y : X => x < y) (fun x y : Z => x < y) (fun _ _ => False) :=
    fun _ _ _ _ e => e.elim
  have P := plain A B f (fresh (A.code.headLeaves h))
  have Q := plain A B f (fresh (A.code.headLeaves k))
  exact ⟨x,y,p,s,q,v,forests P Q o a b p s,siblings P o a p,siblings Q o b s⟩
end R5ZTipOrder

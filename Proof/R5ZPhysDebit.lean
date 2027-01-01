import R5ZPhysRates

/-! 逐行试价，只有整价恰取尽本父可见首件，下一实槽才可能已经转父。
    此时检查在场旧列的实际数值窗口。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
open OmegaY.Normalization.Scale (Addr Table Loc)
open R5Z.OY.Physical (Pricing pick tag decode Runs)
variable {E : Forest} {c : ColAddr} {A : Table} {S : Stack} {q p n k : ℕ} {b h : Addr}
  {fee : ℕ → Addr → Key} {ok : Addr → Prop} {a y : Key} {T D C : List (Token Key)}

/-- 单列初态，或经一次实际的最低可用行试收。
    名义价严格较小时，该行被后费吸收，物理槽保持不动。
    相等时消去一件。超过时收剩词并停，不再产生后继。 -/
inductive Seen (A : Table) (fee : ℕ → Addr → Key) (C : List (Token Key)) :
    (Addr → Prop) → List (Token Key) → Prop where
  | start : Seen A fee C (fun _ => True) C
  | lower {q : ℕ} {a : Key} {T : List (Token Key)} {ok : Addr → Prop} {b : Addr} : Seen A fee C ok (tag q a :: T) → pick A q ok = some b → fee q b < a →
      Seen A fee C (fun g => ok g ∧ b < g) (tag q a :: T)
  | exactFee {q : ℕ} {T : List (Token Key)} {ok : Addr → Prop} {b : Addr} : Seen A fee C ok (tag q (fee q b) :: T) → pick A q ok = some b →
      Seen A fee C (fun g => ok g ∧ b < g) T

/-- 从旧价和待译列自己确定的全部局部检验，不指定新父字和新列。 -/
def Checks (A : Table) (fee : ℕ → Addr → Key) (S : Stack) (E : Forest) (c : ColAddr) : Prop :=
  ∀ ⦃ok q b p y T⦄, Seen A fee (tokens (row E c)) ok (tag q (fee q b) :: tag p y :: T) →
    pick A q ok = some b → p < q → LocalTest A fee S E c q p b
      (query E c ((row E c).length - (T.length + 1)))

theorem Seen.suffix (w : Seen A fee C ok D) : D <:+ C := by
  induction w with
  | start => exact List.suffix_refl _
  | lower _ _ _ ih => exact ih
  | exactFee _ _ ih => exact (List.suffix_cons _ _).trans ih

theorem Seen.sorted (w : Seen A fee (tokens (row E c)) ok D) (std : IsStd E) : OY.Desc D :=
  List.Pairwise.sublist w.suffix.sublist (native_order std c)

theorem Seen.next (w : Seen A fee (tokens (row E c)) ok (tag q a :: tag p y :: T))
    (std : IsStd E) : p ≤ q := by
  have le : tag p y ≤ tag q a := (w.sorted std).le List.mem_cons_self
  exact (Prod.Lex.le_iff.mp le).elim le_of_lt (fun e => e.1.le)

theorem switched (w : Seen A fee (tokens (row E c)) ok (tag q (fee q b) :: tag p y :: T))
    (read : pick A q ok = some b) (lt : p < q) (check : Checks A fee S E c) :
    ∃ k, (parents E c)[k]? = some q ∧ (parents E c)[k+1]? = some p ∧
      tokens ((row E c).drop (k+1)) = tag p y :: T ∧ LocalTest A fee S E c q p b (query E c (k+1)) := by
  have z : OY.credit [tag q (fee q b)] (tag p y :: T) <:+ tokens (row E c) := by
    rw [OY.Physical.keep_early (.inr ⟨p,lt,y,T,rfl⟩)];exact w.suffix
  obtain ⟨k,eq,u,v,t⟩ := switch_pos ⟨y,T,rfl⟩ lt z
  exact ⟨k,u,v,t,by rw [← eq];exact check w read lt⟩

/-- 已安放的非空一段，含其后所有各段。 -/
def Charged (A : Table) (fee : ℕ → Addr → Key) (n : ℕ) (ok : Addr → Prop)
    (q : ℕ) (C : List (Token Key)) : Prop :=
  ∃ h L X, ok h ∧ Runs A q h L ∧ decode A n ok (q::X) = some (OY.Physical.fill A q h L) ∧
    Pricing A fee ok (q::X) C

theorem Charged.stop (l : q < n) (r : pick A q ok = some b)
    (z : tag q a :: T ≤ [tag q (fee q b)]) : Charged A fee n ok q (tag q a :: T) := by
  have k := OY.Physical.pick_iff.mp r
  refine ⟨b,[],[],k.2.1,.stop k.1,OY.Physical.decode_cons.mpr ⟨l,b,_,k,rfl,?_⟩,
    .last r ⟨_,_,rfl⟩ z⟩
  apply OmegaY.Normalization.Scale.column_eq
  exact fun _ _ => ⟨Or.inl,fun p => p.elim id False.elim⟩

theorem Charged.same (l : q < n) (r : pick A q ok = some b)
    (d : Charged A fee (q+1) (fun g => ok g ∧ b < g) q D) :
    Charged A fee n ok q (OY.credit [tag q (fee q b)] D) := by
  obtain ⟨h,L,X,k,v,u,g⟩ := d
  exact ⟨h,L,q::X,k.1,v,OY.Physical.decode_cons.mpr ⟨l,b,_,OY.Physical.pick_iff.mp r,u,
    (attach_repeat _ _ _ k.2.le).symm⟩,.step r g⟩

theorem Charged.turn (std : IsStd E) (s : StackAt E c S) (old : Previous A fee S)
    (o : A.Ordered) (l : q < n) (m : Upward ok) (read : pick A q ok = some b)
    (left : (parents E c)[k]? = some q) (right : (parents E c)[k+1]? = some p) (lt : p < q)
    (test : LocalTest A fee S E c q p b (query E c (k+1)))
    (d : Charged A fee (q+1) (fun g => ok g ∧ b < g) p (tokens ((row E c).drop (k+1)))) :
    Charged A fee n ok q (OY.credit [tag q (fee q b)] (tokens ((row E c).drop (k+1)))) := by
  obtain ⟨h,L,X,y,r,u,g⟩ := d
  have z := OY.Physical.pick_iff.mp read
  refine ⟨b,(p,h)::L,p::X,z.2.1,.more z.1 y.2 ?_ r,
    OY.Physical.decode_cons.mpr ⟨l,b,_,z,u,rfl⟩,.step read g⟩
  have e : (fun g => ok g ∧ b < g) = (b < ·) := funext fun _ => propext
    ⟨And.right,fun k => ⟨m z.2.1 k,k⟩⟩
  have t := (OY.Physical.decode_sound u).2
  rw [e] at t g
  apply local_turn std s old left right lt test (r.core o (Nat.lt_succ_self _)).1 r.first _ g
  exact OY.Physical.shrink t (Nat.succ_le_succ lt.le) (fun ⦃_ _⦄ _ _ w => Nat.lt_succ_of_le (r.first.last w))

end R5Z.Phys

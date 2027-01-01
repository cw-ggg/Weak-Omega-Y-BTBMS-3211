import R5ZPhysDigit

/-! 单列真实行的分配。只沿父字读取旧表最低行并记末笔，在真换父时核对旧价窗口。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan R5Z.BT R5Z.PhysBT
open OmegaY.Normalization.Scale (Addr Table Loc)
open R5Z.OY.Physical (tag Starts pick Pricing Window decode)
variable {E : Forest} {c : ColAddr} {A : Table} {S : Stack} {q p n : ℕ} {b h : Addr}
  {fee : ℕ → Addr → Key} {ok : Addr → Prop} {X Y : List ℕ} {C D : List (Token Key)}

/-- `last` 允许末笔不满。`step` 的 D 是此后实际付费串，先接上本笔，再作同父消去。
    若换父，D 的长度唯一确定本次查询的物理位置。 -/
inductive Allocation (A : Table) (fee : ℕ → Addr → Key) (S : Stack) (E : Forest) (c : ColAddr) :
    ℕ → (Addr → Prop) → List ℕ → List (Token Key) → Prop where
  | last {q n : ℕ} {b : Addr} {ok : Addr → Prop} {C : List (Token Key)} :
      q < n → pick A q ok = some b → Starts q C → C ≤ [tag q (fee q b)] →
      Allocation A fee S E c n ok [q] C
  | step {q p n : ℕ} {b : Addr} {ok : Addr → Prop} {X : List ℕ} {D : List (Token Key)} :
      q < n → pick A q ok = some b →
      Allocation A fee S E c (q+1) (fun g => ok g ∧ b < g) (p::X) D →
      (p < q → Window A b (prices S) (whereLive S) (query E c ((row E c).length-D.length)) fee) →
      Allocation A fee S E c n ok (q::p::X) (OY.credit [tag q (fee q b)] D)

theorem Allocation.pricing (r : Allocation A fee S E c n ok X C) : Pricing A fee ok X C := by
  induction r with
  | last _ read starts l => exact .last read starts l
  | step _ read _ _ ih => exact .step read ih

theorem Allocation.first (r : Allocation A fee S E c n ok (q::X) C) : q < n ∧ Starts q C := by
  generalize u : q::X = Y at r
  induction r generalizing q X with
  | last l _ starts _ => cases u; exact ⟨l,starts⟩
  | @step i j n b ok X D l _ _ _ ih =>
    cases u
    obtain ⟨k,s⟩ := ih rfl
    exact ⟨l,OY.Physical.first_credit s (Nat.le_of_lt_succ k)⟩

theorem tail_credit (a : Token Key) (D : List (Token Key)) : D <:+ OY.credit [a] D := by
  cases D with
  | nil => exact List.nil_suffix
  | cons d D =>
    rw [OY.credit]
    split
    · exact List.suffix_refl _
    exact ⟨[a],rfl⟩

theorem switch_pos {a : Key} (z : Starts p D) (lt : p < q)
    (suf : OY.credit [tag q a] D <:+ tokens (row E c)) :
    ∃ k, (row E c).length-D.length = k+1 ∧ (parents E c)[k]? = some q ∧
      (parents E c)[k+1]? = some p ∧ tokens ((row E c).drop (k+1)) = D := by
  obtain ⟨b,T,rfl⟩ := z
  have l : tag p b < tag q a := Prod.Lex.lt_iff.mpr (.inl lt)
  rw [OY.credit,if_neg l.not_gt,OY.nil_credit] at suf
  obtain ⟨Z,y⟩ := suf
  let P := Z.map ofLex
  have data : row E c = P ++ (q,a) :: (p,b) :: T.map ofLex := by
    apply tokens_inj
    rw [← y]
    simp [P,tokens,tag,Function.comp_def]
  refine ⟨P.length,?_,?_,?_,?_⟩
  · simp only [data,List.length_append,List.length_cons,List.length_map];omega
  · rw [← parent_row,data,PhysBT.parent,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  · rw [← parent_row,data,PhysBT.parent,List.getElem?_append_right (Nat.le_succ _),
      show P.length.succ-P.length = 1 by omega];rfl
  rw [data,List.drop_length_add_append]
  simp [tokens,tag,Function.comp_def]

theorem attach_repeat (A : Table) (q : ℕ) (L : OY.Physical.Marks) (l : b ≤ h) :
    OY.Physical.attach A q b (OY.Physical.fill A q h L) = OY.Physical.fill A q h L := by
  apply OmegaY.Normalization.Scale.column_eq
  intro g i
  refine ⟨?_,Or.inr⟩
  rintro (⟨f,t⟩|v)
  · cases L with
    | nil => exact ⟨f,t.trans l⟩
    | cons u L => cases u; rw [OY.Physical.fill];exact .inl ⟨f,t.trans l⟩
  exact v

theorem Allocation.placed (r : Allocation A fee S E c n ok X C)
    (mono : ∀ ⦃b g⦄, ok b → b < g → ok g) (suf : C <:+ tokens (row E c))
    (e : X = q :: Y) : ∃ h L, ok h ∧ Placed A fee S E c q h L ∧
      decode A n ok X = some (OY.Physical.fill A q h L) := by
  induction r generalizing q Y with
  | @last j n b ok C l read _ _ =>
    cases e
    have z := OY.Physical.pick_iff.mp read
    refine ⟨b,[],z.2.1,.stop z.1,OY.Physical.decode_cons.mpr ⟨l,b,_,z,rfl,?_⟩⟩
    apply OmegaY.Normalization.Scale.column_eq
    exact fun _ _ => ⟨Or.inl,fun p => p.elim id False.elim⟩
  | @step j p n b ok X D l read rest win ih =>
    cases e
    have z := OY.Physical.pick_iff.mp read
    have sub : D <:+ tokens (row E c) := (tail_credit _ _).trans suf
    obtain ⟨h,L,allow,d,dec⟩ := ih (fun ⦃a g⦄ k l => ⟨mono k.1 l,k.2.trans l⟩) sub rfl
    obtain ⟨low,starts⟩ := rest.first
    rcases (Nat.le_of_lt_succ low).eq_or_lt with eq|lt
    · subst p
      exact ⟨h,L,allow.1,d,OY.Physical.decode_cons.mpr
        ⟨l,b,_,z,dec,(attach_repeat _ _ _ allow.2.le).symm⟩⟩
    refine ⟨b,(p,h)::L,z.2.1,.more z.1 allow.2 ?_ d,OY.Physical.decode_cons.mpr ⟨l,b,_,z,dec,rfl⟩⟩
    obtain ⟨k,atK,u,v,due⟩ := switch_pos starts lt suf
    have window := win lt
    rw [atK] at window
    refine ⟨k,p::X,u,v,lt,window,?_,?_⟩
    · have t := (OY.Physical.decode_sound dec).2
      have eq : (fun g => ok g ∧ b < g) = (b < ·) := funext fun g => propext
        ⟨And.right,fun k => ⟨mono z.2.1 k,k⟩⟩
      rw [eq] at t
      apply OY.Physical.shrink t (Nat.succ_le_succ lt.le)
      cases t with
      | cons y _ => exact fun ⦃_ _⦄ i k w => Nat.lt_succ_of_le (y.last i k w)
    · rw [due,show (b < ·) = (fun g => ok g ∧ b < g) from funext fun _ => propext
        ⟨fun k => ⟨mono z.2.1 k,k⟩,And.right⟩]
      exact rest.pricing

end R5Z.Phys

import R5ZStableProtectBTStage
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

def LiftSlots (A : Stack) (b c : Column) := b.map Prod.fst = c.map Prod.fst ∧
  ∀ (i p : ℕ) (H K : Forest), b[i]? = some (p,H) → c[i]? = some (p,K) → LowPost A H.cols K.cols

theorem LiftSlots.total (h : ∀ (e : ℕ × Forest), e ∈ b → ∃ T, LowPost A e.2.cols T) :
    ∃ c, LiftSlots A b c := by
  induction b with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons v b ih =>
    obtain ⟨p,H⟩ := v
    obtain ⟨T,y⟩ := h _ List.mem_cons_self
    obtain ⟨c,g,f⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    refine ⟨(p,forest T)::c,by rw [List.map_cons,List.map_cons,g],?_⟩
    intro i q F G a k
    cases i with
    | zero =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj a)
      obtain rfl := (Prod.mk.inj (Option.some.inj k)).2
      exact y
    | succ i => exact f i q F G a k

theorem stays_empty (h : LowPost A R T) : R = [] ↔ T = [] := by cases h <;> simp

theorem LiftSlots.send (h : LiftSlots A b c) (z : ℕ) (l : Column) :
    PhysBT.send (priceRow z (l ++ b)) two = PhysBT.send (priceRow z (l ++ c)) two := by
  induction b generalizing l c with
  | nil =>
    have e := h.1;cases c with
    | nil => rfl
    | cons => contradiction
  | cons v b ih =>
    obtain ⟨p,H⟩ := v
    obtain ⟨K,a⟩ := match_slot (i:=0) (p:=p) (H:=H) h.1 rfl
    obtain ⟨T,rfl⟩ := List.head?_eq_some_iff.mp (show c.head? = some (p,K) by rw [List.head?_eq_getElem?];exact a)
    have next := h.2 0 p H K rfl rfl
    by_cases zero : H = Tree.empty
    · subst H
      have e : K = Tree.empty := cols_inj ((stays_empty next).mp rfl)
      subst K
      have u := ih (c:=T)
        ⟨(List.cons.inj h.1).2,fun i => h.2 (i+1)⟩ (l ++ [(p,Tree.empty)])
      rw [List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append] at u;exact u
    have nz : K ≠ Tree.empty := fun f => zero (cols_inj ((stays_empty next).mpr (by rw [f];rfl)))
    exact low_common (by simp [two,Noninc]) le_rfl z p l b T zero nz

/-- n 是该层首列的实号。只在正价首父处限制对层外费用的依赖。 -/
inductive CanLow : ℕ → Stack → Stack → Prop where
  | nil {n : ℕ} {A : Stack} : CanLow n A []
  | cons {n : ℕ} {A R : Stack} {b : Column} :
      (∀ e ∈ b, CanLow (A.length+1) (A ++ [b]) e.2.cols) →
      (∀ c, LiftSlots (A ++ [b]) b c → CanLow n (A ++ [c]) R) →
      (∀ c, LiftSlots (A ++ [b]) b c → LocalParent n c ∧
        ∀ T, LowPost (A ++ [c]) R T → ∀ force, Flag A c force →
          Fit (A.length+1) (forest T) ∧ Borders A.length (forest T) ∧ LowBound A.length c T) →
      CanLow n A (b::R)

variable {n : ℕ}

theorem CanLow.total (h : CanLow n A R) : ∃ U, LowPost A R U := by
  induction h with
  | nil => exact ⟨[],.nil⟩
  | @cons n A R b _ _ test ih tail =>
    obtain ⟨c,g⟩ := LiftSlots.total ih
    obtain ⟨T,k⟩ := tail _ g
    by_cases gate : ∃ v, Flag A c v
    · obtain ⟨v,flag⟩ := gate
      obtain ⟨f,r,_⟩ := (test c g).2 T k v flag
      obtain ⟨U,y,_⟩ := wrap_total f r c v
      exact ⟨_,.cons g.1 g.2 k (.inr ⟨v,flag,y⟩)⟩
    exact ⟨_,.cons g.1 g.2 k (.inl ⟨gate,rfl⟩)⟩
end R5ZStableProtectBT

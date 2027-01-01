import R5ZStableProtectBTPass
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

def LowAction (r : ℕ → Column → Bool → Stack → Stack → Prop) (A : Stack) (b : Column) (R T : Stack) :=
  ((¬∃ v, Flag A b v) ∧ T = R) ∨ ∃ v, Flag A b v ∧ r A.length b v R T

abbrev PutLow : Step := LowAction Wrap
abbrev ReadLow : Step := LowAction Unwrap

theorem low_single {r : ℕ → Column → Bool → Stack → Stack → Prop}
    (u : ∀ {x b v R T U}, r x b v R T → r x b v R U → T = U) : Single (LowAction r) := by
  rintro A b R T U (⟨no,rfl⟩|⟨v,f,e⟩) (⟨off,rfl⟩|⟨w,g,k⟩)
  · rfl
  · exact (no ⟨_,g⟩).elim
  · exact (off ⟨_,f⟩).elim
  obtain rfl := f.same g;exact u e k

theorem put_low_single : Single PutLow := low_single (r:=Wrap) (fun a b => wrap_unique a b)
theorem read_low_single : Single ReadLow := low_single (r:=Unwrap) (fun a b => unwrap_unique a b)

/-- 只有内层正价的首父用到其父的费用，且须在本层内。 -/
def LocalParent (n : ℕ) (c : Column) :=
  ∀ p H l, c = (p,H)::l → H ≠ Tree.empty → n ≤ p

theorem local_flag {n : ℕ} (h : Agree A B) (e : A.drop n = B.drop n)
    (parent : LocalParent n c) : Flag A c force ↔ Flag B c force := by
  have u := h.append [c]
  have pub : Public (A ++ [c]) A.length ↔ Public (B ++ [c]) B.length := by
    constructor
    · intro p;rw [← h.size];simpa using u.public_tail (by simp) p []
    intro p
    have r : Agree (B ++ [c]) (A ++ [c]) := ⟨u.size.symm,fun _ l => (u.common _ (l.trans_eq u.size.symm)).symm⟩
    rw [h.size];simpa using r.public_tail (by simp) p []
  rw [Flag,Flag,pub,h.size]
  cases c with
  | nil => rfl
  | cons v l =>
    obtain ⟨p,H⟩ := v
    by_cases z : H = Tree.empty
    · simp [z,priceRow,show relKey B.length Tree.empty = Tree.empty from rfl,no_low_bare]
    have le := parent _ _ _ rfl z
    have k := congrArg (fun R : Stack => R[p-n]?) e
    simp only [List.getElem?_drop,Nat.add_sub_of_le le] at k
    simp only [List.head?_cons,Option.map_some,Option.getD_some,k];rfl

/-- 子表调用时用宿主的入场行。逆遍正文用未还原附件的父栈。 -/
inductive LowPost : Stack → Stack → Stack → Prop where
  | nil {A : Stack} : LowPost A [] []
  | cons {A R T U : Stack} {b c : Column} : b.map Prod.fst = c.map Prod.fst →
      (∀ (i p : ℕ) (H K : Forest), b[i]? = some (p,H) → c[i]? = some (p,K) → LowPost (A ++ [b]) H.cols K.cols) →
      LowPost (A ++ [c]) R T → PutLow A c T U → LowPost A (b::R) (c::U)

inductive LowPre : Stack → Stack → Stack → Prop where
  | nil {A : Stack} : LowPre A [] []
  | cons {A R T U : Stack} {b c : Column} : ReadLow A c U T → c.map Prod.fst = b.map Prod.fst →
      (∀ (i p : ℕ) (H K : Forest), c[i]? = some (p,K) → b[i]? = some (p,H) → LowPre (A ++ [c]) K.cols H.cols) →
      LowPre (A ++ [c]) T R → LowPre A (c::U) (b::R)

theorem match_slot (e : b.map Prod.fst = c.map Prod.fst) (m : b[i]? = some (p,H)) :
    ∃ K, c[i]? = some (p,K) := by
  have q := congrArg (fun l : List ℕ => l[i]?) e
  simp only [List.getElem?_map,m,Option.map_some] at q
  obtain ⟨⟨r,K⟩,j,h⟩ := Option.map_eq_some_iff.mp q.symm
  obtain rfl : r=p := h;exact ⟨K,j⟩

theorem slot_eq (e : b.map Prod.fst = c.map Prod.fst) (f : b.map Prod.fst = a.map Prod.fst)
    (same : ∀ (i p : ℕ) (H K V : Forest), b[i]? = some (p,H) → c[i]? = some (p,K) →
      a[i]? = some (p,V) → K.cols = V.cols) : c = a := by
  apply List.ext_getElem?
  intro i
  cases y : c[i]? with
  | none =>
    cases g : a[i]? with
    | none => rfl
    | some t =>
      obtain ⟨p,H⟩ := t
      obtain ⟨K,h⟩ := match_slot (f.symm.trans e) g;rw [h] at y;contradiction
  | some t =>
    obtain ⟨p,K⟩ := t
    obtain ⟨H,h⟩ := match_slot e.symm y
    obtain ⟨V,v⟩ := match_slot f h
    rw [v,cols_inj (same _ _ _ _ _ h y v)]

theorem low_post_unique (a : LowPost A R T) (b : LowPost A R U) : T = U := by
  induction a generalizing U with
  | nil => cases b;rfl
  | cons f _ _ e ih tail =>
    cases b with
    | cons g j t k =>
      obtain rfl := slot_eq f g (fun i p H K V h v w => ih i p H K h v (j i p H V h w))
      obtain rfl := tail t
      rw [put_low_single e k]

theorem low_pre_unique (a : LowPre A R T) (b : LowPre A R U) : T = U := by
  induction a generalizing U with
  | nil => cases b;rfl
  | cons e f _ _ ih tail =>
    cases b with
    | cons k g j t =>
      obtain rfl := slot_eq f g (fun i p H K V h v w => ih i p K H h v (j i p V H h w))
      obtain rfl := read_low_single e k
      rw [tail t]
end R5ZStableProtectBT

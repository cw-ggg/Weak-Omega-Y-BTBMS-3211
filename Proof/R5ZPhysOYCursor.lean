import R5ZPhysOYRoute
import R5ZOYAllocate

/-! §9.1 用实际带父槽的累计游标验证插回条件。 -/
namespace R5Z.OY.Physical
open OmegaY.Normalization.Scale
noncomputable section
variable {α : Type} [LinearOrder α] {P T Z : List (Token α)} {W R : List α}
  {a : α} {i j q : ℕ} {A : Table} {b : Addr} {fee : ℕ → Addr → α}

def cost (s : Token α) := (ofLex s).2

def amount (P : List (Token α)) := walk [] (P.map cost)

noncomputable def scan (W R : List α) : List (Token α) → List (Token α)
  | [] => []
  | s :: T => if credit R [cost s] ≤ W then scan W (credit R [cost s]) T else s :: T

theorem scan_prefix (h : walk R (P.map cost) ≤ W) (T : List (Token α)) :
    scan W R (P ++ T) = scan W (walk R (P.map cost)) T := by
  induction P generalizing R with
  | nil => rfl
  | cons s P ih =>
    change walk (credit R [cost s]) (P.map cost) ≤ W at h
    rw [List.cons_append,scan,if_pos ((walk_ge _ _).trans h),ih h]
    rfl

theorem absorb (d : Desc R) (t : ∀ s ∈ P, cost s < a) :
    credit (walk R (P.map cost)) [a] = credit R [a] := by
  induction P generalizing R with
  | nil => rfl
  | cons s P ih =>
    change credit (walk (credit R [cost s]) (P.map cost)) [a] = _
    rw [ih (credit_desc d (by simp [Desc])) (fun _ k => t _ (List.mem_cons_of_mem _ k)),
      credit_assoc d,credit,if_pos (t _ List.mem_cons_self)]

/-- 把同父合并中抹掉的低尾取消，保留第一未读件的真实累计。 -/
theorem retained (d : Desc P) (early : ∀ s ∈ P, i ≤ (ofLex s).1) (T : List (Token α)) (a : α) :
    ∃ Z K, P = Z ++ K ∧ credit P (tag i a :: T) = Z ++ tag i a :: T ∧
      ∀ s ∈ K, cost s < a := by
  induction P with
  | nil => exact ⟨[],[],rfl,rfl,by simp⟩
  | cons s P ih =>
    rw [credit]
    split
    next h =>
      refine ⟨[],s::P,rfl,rfl,?_⟩
      intro y k
      have l : y ≤ s := (List.mem_cons.mp k).elim Eq.le (fun z => d.le z)
      have e := Prod.Lex.lt_iff.mp (l.trans_lt h)
      exact e.elim (fun z => (z.not_ge (early y k)).elim) And.right
    next =>
      obtain ⟨Z,K,z,r,f⟩ := ih d.tail (fun _ k => early _ (List.mem_cons_of_mem _ k))
      exact ⟨s::Z,K,congrArg (s :: ·) z,congrArg (s :: ·) r,f⟩

theorem amount_append (Z K : List (Token α)) :
    amount (Z ++ K) = walk (amount Z) (K.map cost) := by
  simp [amount,walk,List.foldl_append]

theorem scan_start (d : Desc P) (e : ∀ s ∈ P, i ≤ (ofLex s).1) (l : amount P ≤ W)
    (k : W ≤ credit (amount P) [a]) (T : List (Token α)) :
    let S := credit P (tag i a :: T)
    scan W [] S = tag i a :: T ∨
      (scan W [] S = T ∧ ∃ Z, S = Z ++ tag i a :: T ∧ amount (Z ++ [tag i a]) = W) := by
  dsimp only
  obtain ⟨Z,K,z,r,f⟩ := retained d e T a
  have dz : Desc (amount Z) := by
    rw [amount,walk_credit (by simp [Desc]),nil_credit]
    exact reduce_desc _
  rw [z,amount_append] at l k
  have m := (walk_ge _ _).trans l
  rw [absorb dz f] at k
  rw [r,scan_prefix m]
  change scan W (amount Z) _ = _ ∨ (scan W (amount Z) _ = _ ∧ _)
  rcases k.eq_or_lt with eq|u
  · refine .inr ⟨?_,Z,rfl,?_⟩
    · rw [scan,show cost (tag i a) = a from rfl,if_pos eq.ge,← eq]
      cases T with
      | nil => rfl
      | cons t T => rw [scan,if_neg (credit_pos _ _).not_ge]
    rw [amount_append]
    exact eq.symm
  left
  rw [scan,show cost (tag i a) = a from rfl,if_neg u.not_ge]

theorem tail_le {s : Token α} (d : Desc (s::T)) : T ≤ s::T := by
  induction T generalizing s with
  | nil => exact (List.nil_lt_cons _ _).le
  | cons y T ih =>
    rcases (d.le (b := y) List.mem_cons_self).eq_or_lt with rfl|l
    · exact List.cons_le_cons _ (ih d.tail)
    exact le_of_lt (List.Lex.rel l)

def query (raw : ℕ → List (Token α)) (active : ℕ → Prop) (W : List α) : Replies α :=
  ⟨fun q => scan W [] (raw q),active⟩

/-- 分配记录。若还没有付空，则有真实余字和当前实笔的累计窗口。
    前段 P 及真余段各自归约，连接时同父低尾还可以继续被吸收。 -/
def Window (A : Table) (b : Addr) (raw : ℕ → List (Token α)) (active : ℕ → Prop)
    (W : List α) (fee : ℕ → Addr → α) : Prop :=
  ∀ ⦃q⦄, active q → amount (raw q) ≤ W ∨ ∃ m X P a T,
    Trace (col A q) q (b < ·) (m::X) ∧ Pricing A fee (b < ·) (m::X) (tag m a :: T) ∧
    raw q = credit P (tag m a :: T) ∧ Desc P ∧ Desc (tag m a :: T) ∧
    (∀ s ∈ P, m ≤ (ofLex s).1) ∧ amount P ≤ W ∧ W ≤ credit (amount P) [a]

/-- 只在旧实列的实际相邻换父处使用 B。 -/
def Bypass (raw : ℕ → List (Token α)) (active : ℕ → Prop) (W : List α) : Prop :=
  ∀ ⦃q m i Z a c T⦄, active q → raw q = Z ++ tag m a :: tag i c :: T → i < m →
    amount (Z ++ [tag m a]) = W → (query raw active W).bound m i (tag i c :: T)

variable {raw : ℕ → List (Token α)} {active : ℕ → Prop}

theorem Window.inspect (k : Window A b raw active W fee)
    (s : (query raw active W).step q i) :
    ∃ m Y, Next (col A q) b m ∧ Trace (col A q) q (b < ·) Y ∧
      scan W [] (raw q) ≤ gross A fee (b < ·) Y ∧
      (i = m ∨ (i < m ∧ ∃ Z a, raw q = Z ++ tag m a :: scan W [] (raw q) ∧
        amount (Z ++ [tag m a]) = W)) := by
  obtain ⟨c,D,h⟩ := s.2
  change scan W [] (raw q) = tag i c :: D at h
  rcases k s.1 with z|⟨m,X,P,a,T,t,p,e,d,r,l,k,z⟩
  · have f := scan_prefix (P := raw q) (R := []) z []
    rw [List.append_nil,h,scan] at f
    contradiction
  have n : Next (col A q) b m := by
    cases t with
    | cons w _ => exact ⟨⟨_,w.allow,w.bit⟩,fun ⦃_ _⦄ u y => w.last (Table.lt y) u y⟩
  refine ⟨m,m::X,n,t,?_⟩
  have y := scan_start d l k z T
  dsimp only at y
  rw [← e] at y
  rcases y with f|⟨f,Z,v,o⟩
  · exact ⟨f.le.trans p.upper,.inl (congrArg (fun x => (ofLex x).1)
      (List.cons.inj (h.symm.trans f)).1)⟩
  refine ⟨f.le.trans ((tail_le r).trans p.upper),?_⟩
  rw [← f,h] at r
  have le : i ≤ m := by
    have y := r.le (b := tag i c) List.mem_cons_self
    rcases y.eq_or_lt with u|u
    · exact (congrArg (fun x => (ofLex x).1) u).le
    exact (Prod.Lex.lt_iff.mp u).elim le_of_lt (fun w => w.1.le)
  rcases le.eq_or_lt with w|w
  · exact .inl w
  exact .inr ⟨w,Z,a,by rw [f];exact v,o⟩

theorem Window.coupled (k : Window A b raw active W fee) (r : Bypass raw active W) :
    Coupled A b (query raw active W) := by
  intro q i s
  obtain ⟨m,_,n,_,_,u⟩ := k.inspect s
  refine ⟨m,n,?_⟩
  rcases u with e|⟨l,Z,a,z,d⟩
  · exact .inl e
  obtain ⟨c,D,f⟩ := s.2
  change scan W [] (raw q) = tag i c :: D at f
  rw [f] at z
  right
  refine ⟨l,?_⟩
  change (query raw active W).bound m i (scan W [] (raw q))
  rw [f]
  exact r s.1 z l d

theorem Window.ceiling (k : Window A b raw active W fee) :
    Ceiling A b (query raw active W) fee := by
  intro q i s _
  obtain ⟨_,Y,_,t,y,_⟩ := k.inspect s
  exact ⟨Y,t,y⟩

theorem Window.payment {V : Column} {C : List (Token α)} {X : List ℕ}
    (k : Window A b raw active W fee) (r : Bypass raw active W)
    (t : Trace V (i+1) (b < ·) X) (p : Pricing A fee (b < ·) X C)
    (y : (query raw active W).bound q i C) :
    PaidTurn A q b i V (query raw active W) fee C :=
  ⟨k.coupled r,k.ceiling,⟨X,t,p,y⟩⟩

/-- 此入口只比较旧实列相邻转交与新实付余串，真父路径及其末发送者界都是结论。 -/
theorem Window.turn {m : ℕ} {h : Addr} {V : Column} {C : List (Token α)} {X : List ℕ}
    (k : Window A b raw active W fee) (r : Bypass raw active W)
    (v : Fits A m V) (f : First V i h) (t : Trace V (i+1) (b < ·) X)
    (p : Pricing A fee (b < ·) X C) (y : (query raw active W).bound q i C) :
    Turn A q b i V :=
  (k.payment r t p y).turn v f

end
end R5Z.OY.Physical

import R5ZPhysBoard

/-! 在一棵直接高树以前的停止。用与首段 s 相比的真实首差检验，
    在高段域上恰好排除 s 是第一直接付款段的前缀。 -/
set_option autoImplicit false
namespace R5Z.Phys.Protect
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT R5Z.Guard
variable {α : Type} [LinearOrder α] {g : Port} {m : Scope} {P R : List Key} {k : Key}
    {Y Z : Fees Forest} {a : Token Forest}

def Later (D Y : List α) := D < Y ∧ ¬ D <+: Y

theorem Later.up {D Y Z : List α} (l : Later D Y) (le : Y ≤ Z) : Later D Z :=
  ⟨l.1.trans_le le,fun p => l.2 (before_prefix D Y Z l.1 le p)⟩

theorem Later.left {a b : α} (l : a < b) (D Y : List α) : Later (a::D) (b::Y) :=
  ⟨List.Lex.rel l,fun e => l.ne (List.cons_prefix_cons.mp e).1⟩

theorem Later.right {D Y : List α} (l : Later D Y) (a : α) : Later (a::D) (a::Y) :=
  ⟨List.cons_lt_cons_iff.mpr (.inr ⟨rfl,l.1⟩),fun e => l.2 (List.cons_prefix_cons.mp e).2⟩

def receipt (g : Port) (m : Scope) (P : List Key) := rebuild m.z (bill g.x P)

def slip (g : Port) (m : Scope) (k : Key) : Token Forest := fee g.x (mount m.z k)

theorem receipt_tag : tokens (receipt g m (k::R)) = slip g m k :: tokens (receipt g m R) := rfl

theorem receipt_snoc : receipt g m (P ++ [k]) = receipt g m P ++ [ofLex (slip g m k)] := by
  rw [receipt,bill,List.map_append,rebuild,List.map_append];rfl

theorem receipt_row (h : m.good g.x) (t : P <+: g.s) : priceRow m.z (receipt g m P) = bill g.x P := by
  apply remount h.1.le
  rw [keys_bill]; exact fun k y => g.early _ (t.sublist.subset y)

theorem before_end (eq : g.s = P ++ k::R) (ne : R ≠ []) : P ++ [k] < g.front ++ [g.lo] := by
  have pre : P ++ [k] <+: g.front := by
    cases R using List.reverseRecOn with
    | nil => contradiction
    | append_singleton L a _ =>
      rw [Port.s,← List.cons_append,← List.append_assoc,List.append_singleton_inj] at eq
      rw [eq.1]
      exact ⟨L,by simp⟩
  obtain ⟨u,w⟩ := pre
  rw [← w,List.append_assoc]
  have l : [] < u ++ [g.lo] := by cases u <;> exact List.Lex.nil
  simpa using List.Lex.append_left (· < ·) l (P ++ [k])

theorem skip_next (n : ℕ) (h : m.good g.x) (eq : g.s = P ++ k::R) (ne : R ≠ []) :
    (payment g m (protect g n m.inner) (receipt g m P)).cut (slip g m k) = none := by
  have v : k ∈ g.s := by rw [eq];simp
  have u : P ++ [k] <+: g.s := ⟨R,by rw [eq];simp⟩
  have quiet := shield n (Scope.deeper h) (silent_price h 0 v)
  have pass : (g.gate m).test (priceRow m.z (receipt g m P)) (fee g.x k) = false := by
    apply Bool.eq_false_iff.mpr
    intro t
    simp only [Gate.test,Bool.and_eq_true,decide_eq_true_eq] at t
    have z := t.2.2.1
    rw [receipt_row h (show P <+: g.s from ⟨_,eq.symm⟩)] at z
    change g.front ++ [g.lo] ≤ amount (bill g.x P ++ [(g.x,k)]) at z
    have rep : bill g.x P ++ [(g.x,k)] = bill g.x (P ++ [k]) := by rw [bill,bill,List.map_append];rfl
    have k' : Noninc (P ++ [k]) := List.Pairwise.sublist u.sublist g.sorted
    rw [rep,amount,keys_bill,nu_of_noninc k'] at z
    exact (before_end eq ne).not_ge z
  change ((inside g m _ (receipt g m P) g.x).cut (mount m.z k)).map (fee g.x) = none
  rw [paid n h,remounted h.1.le (g.early _ v),pass,quiet];rfl

theorem pass_greater (n : ℕ) (h : m.good g.x) (v : k ∈ g.s)
    (c : Column) (t : slip g m k < a) :
    slip g m k < finish (payment g m (protect g n m.inner) c).cut a := by
  change _ < finish (Stop.liftFee (inside g m (protect g n m.inner) c)) a
  rw [Stop.lifted]
  apply Prod.Lex.lt_iff.mpr
  rcases Prod.Lex.lt_iff.mp t with e|⟨e,l⟩
  · exact .inl e
  refine .inr ⟨e,?_⟩
  let H := (ofLex a).2
  change mount m.z k < H at l
  have z := (protect g n m.inner).above (shield n (Scope.deeper h) (silent_price h 0 v)) l
  have cap : g.upper ≤ k := by
    rcases List.mem_append.mp v with y|y
    · exact (List.pairwise_append.mp g.sorted).2.2 k y _ List.mem_cons_self
    exact (List.mem_singleton.mp y).ge
  have lt : g.upper < relKey m.z H := by
    have b := (relKey_lt_iff m.z _ _).mpr l
    rw [remounted h.1.le (g.early _ v)] at b
    exact cap.trans_lt b
  have no : (g.gate m).test (priceRow m.z c) (fee (ofLex a).1 (relKey m.z H)) ≠ true :=
    fun y => lt.not_ge (Gate.at_slot.mp y).2.2.2
  change mount m.z k < finish (inside g m (protect g n m.inner) c (ofLex a).1).cut H
  rw [finish,paid n h,if_neg no];exact z

theorem stay_above (n : ℕ) (h : m.good g.x) (eq : g.s = P ++ R)
    (l : Later (tokens (receipt g m R)) Y) :
    Later (tokens (receipt g m R))
      (finish (Pass.scan (payment g m (protect g n m.inner)) (receipt g m P)) Y) := by
  induction R generalizing P Y with
  | nil => exact (l.2 List.nil_prefix).elim
  | cons k R ih =>
    rw [receipt_tag] at l ⊢
    cases Y with
    | nil => exact (List.not_lt_nil _ l.1).elim
    | cons a Y =>
      rcases List.cons_lt_cons_iff.mp l.1 with t|⟨rfl,t⟩
      · have u := pass_greater n h (k := k) (by rw [eq];simp) (receipt g m P) t
        cases e : (payment g m (protect g n m.inner) (receipt g m P)).cut a with
        | none => rw [Pass.keep e];exact Later.left t _ _
        | some b =>
          rw [Pass.drop e]
          rw [finish,e,Option.getD_some] at u
          exact Later.left u _ _
      have m' : Later (tokens (receipt g m R)) Y :=
        ⟨t,fun v => l.2 (List.cons_prefix_cons.mpr ⟨rfl,v⟩)⟩
      have ne : R ≠ [] := by rintro rfl;exact m'.2 List.nil_prefix
      rw [Pass.keep (skip_next n h eq ne),← receipt_snoc]
      exact (ih (by rw [eq,List.append_assoc];rfl) m').right _

theorem line_high (n : ℕ) (h : m.good g.x) (l : Later (tokens (receipt g m g.s)) Y) :
    Later (tokens (receipt g m g.s)) (finish (line g m (protect g n m.inner)).cut Y) :=
  stay_above n h (P := []) rfl l

end R5Z.Phys.Protect

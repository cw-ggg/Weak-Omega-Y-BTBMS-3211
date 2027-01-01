import R5ZFrontBookRead

/-! 逐次偶头账目。两侧物料可按原向或转置拼接，按并池重新计秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontBook
open R5ZTipOrder (Book Valid All)
open R5ZTipStruct (Tip Tree Packet Grade Scope collect batch stage grows read_even)
open R5ZTipCompress (demand Separate)
open R5ZTipRoom (pass)
open R5ZFrontTipRoom (Bounds code)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {a : Tip X → ℕ} {b : Tip Z → ℕ} {f : X → Option Z} {m n : ℕ}

abbrev Row (X : Type) := List (Tip X) × ℕ
abbrev Items (X Z : Type) := List (Row X × Row Z)

def Good (A : Book X) (B : Book Z) (e : Row X × Row Z) :=
  All (Valid A.side).tip e.1.1 ∧ All (Valid B.side).tip e.2.1

def Test (A : Book X) (a : Tip X → ℕ) (b : Tip Z → ℕ) (e : Row X × Row Z) :=
  Sorted A.side a e.1.1 ∧ Separate b e.2.1

/-- 基准书只提供原生侧和机器深度。比较书另取有限池和预算。 -/
structure Stock (A : Book X) where
  pool : List (Tip X)
  good : All (Valid A.side).tip pool
  fuel : ℕ

namespace Stock
variable {I : Stock A} {K : Stock B}
noncomputable def book (I : Stock A) : Book X :=
  { A with pool := I.pool, good := I.good, fuel := I.fuel }

def Holds (I : Stock A) (r : Row X) := r.1 ⊆ I.pool ∧ r.2 ≤ I.fuel

def Has (I : Stock A) (K : Stock B) (e : Row X × Row Z) := I.Holds e.1 ∧ K.Holds e.2

theorem finite {l : List (Row X)} (h : ∀ r ∈ l, All (Valid A.side).tip r.1) :
    ∃ I : Stock A, All I.Holds l := by
  refine ⟨⟨l.flatMap Prod.fst,?_,(l.map Prod.snd).foldl max 0⟩,?_⟩
  · intro t i
    obtain ⟨r,u,j⟩ := List.mem_flatMap.mp i
    exact h _ u _ j
  exact fun r i => ⟨fun _ u => List.mem_flatMap.mpr ⟨_,i,u⟩,
    R5Z.Cantor.Named.fold_bound _ (List.mem_map_of_mem (f:=Prod.snd) i)⟩

theorem pair {l : Items X Z} (h : All (Good A B) l) :
    ∃ (I : Stock A) (K : Stock B), All (Has I K) l := by
  obtain ⟨I,p⟩ := finite (A:=A) (l:=l.map Prod.fst) (by
    intro r i;obtain ⟨_,j,rfl⟩ := List.mem_map.mp i;exact (h _ j).1)
  obtain ⟨K,q⟩ := finite (A:=B) (l:=l.map Prod.snd) (by
    intro r i;obtain ⟨_,j,rfl⟩ := List.mem_map.mp i;exact (h _ j).2)
  exact ⟨I,K,fun _ i => ⟨p _ (List.mem_map_of_mem i),q _ (List.mem_map_of_mem i)⟩⟩

theorem same {l r : Items X Z} (h : All (Good A B) l) (g : All (Good A B) r) :
    ∃ (I : Stock A) (K : Stock B), All (Has I K) l ∧ All (Has I K) r := by
  obtain ⟨I,K,t⟩ := pair (l:=l ++ r) (A:=A) (B:=B) (List.forall_mem_append.mpr ⟨h,g⟩)
  exact ⟨I,K,List.forall_mem_append.mp t⟩

theorem mixed {l : Items X Z} {r : Items Z X} (h : All (Good A B) l) (g : All (Good B A) r) :
    ∃ (I : Stock A) (K : Stock B), All (Has I K) l ∧ All (Has K I) r := by
  obtain ⟨I,K,p,q⟩ := same (r:=r.map Prod.swap) h (by
    intro e i;obtain ⟨_,u,rfl⟩ := List.mem_map.mp i;exact (g _ u).symm)
  exact ⟨I,K,p,fun _ i => (q _ (List.mem_map_of_mem (f:=Prod.swap) i)).symm⟩
end Stock

/-- 已成功的整次偶头换算。保留一次成功预算便可推出 Bounds 中所有预算的结论。 -/
def Done (A : Book X) (B : Book Z) (f : X → Option Z) (m : ℕ) : Rule X := fun j x w =>
  A.Admits m x w ∧ ∃ n log y t z bs u as,
    A.code.compressTip m j x w = some (u,as) ∧
    batch (stage A.code B.code (pass A B f) m n).convertTip as = some (log,bs) ∧ f u = some z ∧
    B.code.expandTip m j z bs = some (y,t) ∧ bs ⊆ B.pool ∧
    demand B.C (B.side.F.values z) ≤ B.fuel ∧ sizeOf t < B.fuel

theorem unique {j : Grade} {x u : X} {w : List (Packet X)} {as : List (Tip X)} {z : Z}
    {log : List (X × Z)} {bs : List (Tip Z)}
    (h : ReadTip A (Done A B f m) (.even j x w))
    (read : A.code.compressTip m j x w = some (u,as))
    (go : batch (stage A.code B.code (pass A B f) m n).convertTip as = some (log,bs))
    (run : f u = some z) : bs ⊆ B.pool ∧ demand B.C (B.side.F.values z) ≤ B.fuel ∧
      ∀ y t, B.code.expandTip m j z bs = some (y,t) → sizeOf t < B.fuel := by
  cases h with
  | even e _ =>
    obtain ⟨_,i,_,_,_,_,_,_,_,p,q,r,s,b,d,l⟩ := e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (p.symm.trans read))
    obtain rfl := Option.some.inj (r.symm.trans run)
    have v := (grows (le_max_left i n)).tip.batch _ _ q
    have k := (grows (le_max_right i n)).tip.batch _ _ go
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj (v.symm.trans k))
    refine ⟨b,d,fun y t g => ?_⟩
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj (s.symm.trans g))
    exact l

theorem bounds (A : Book X) (B : Book Z) (f : X → Option Z) (m : ℕ) :
    Bounds A B f (scope A (Done A B f m)) m where
  tail := by rintro _ _ ⟨_,i⟩;exact i
  tree := by rintro _ _ ⟨i,j⟩;exact ⟨i,j⟩
  kids := by rintro _ _ ⟨i,_⟩;exact i
  fees := by intro _ _ _ r;cases r with | odd p _ => exact p
  high := by intro _ _ _ r;cases r with | odd _ p => exact p
  atom := by intro _ _ _ r;cases r with | even _ p => exact p
  src := by intro _ _ _ r;cases r with | even p _ => exact p.1
  pool := by intro _ _ _ i _ _ _ _ _ _ r g u;exact (unique i r g u).1
  cost := by
    intro _ _ _ i _ _ _ _ _ _ _ _ r g u e
    have k := unique i r g u
    exact ⟨k.2.1,fun _ => k.2.2 _ _ e⟩
end R5ZFrontBook

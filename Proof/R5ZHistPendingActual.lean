import R5ZHistPendingDomain
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

variable {o : ColAddr}

theorem Bill.first (u : Bill x s P c) :
    keys ((priceRow (x+1+P.length) c).takeWhile (fun v => v.1 == x)) = s := by
  obtain ⟨L,e,l⟩ := u
  have k : ∀ v ∈ bill x s, (v.1 == x) = true := by
    intro v m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m;exact beq_self_eq_true _
  rw [e,List.takeWhile_append_of_pos k]
  cases L with
  | nil => simp [keys_bill]
  | cons v L => rw [List.takeWhile_cons,if_neg (by simpa using (l v List.mem_cons_self).ne),
      List.append_nil,keys_bill]

/-- 只用地址上的实际表体，不读取任何中间表。 -/
def AtAddress (E : Forest) (o : ColAddr) (A : Stack) (b : Column) (s : List Key) : Prop :=
  ∀ B x P y c, (A ++ [b] ++ B).length = x+1 → StackAt E y (A ++ [b] ++ B ++ P) →
    E.colAt y = some c → y.resolve 0 A.length = some o →
    B ++ P ++ [c] <+: (Phys.body E o).cols → Scanned x s P →
    keys ((priceRow (x+1+P.length) c).takeWhile (fun v => v.1 == x)) = s →
    Pair (A ++ [b] ++ B) x s P (Phys.body E y).cols

theorem addressTable (st : StackAt E o A) (get : E.colAt o = some b)
    (fit : Fit (A.length+1) (Phys.body E o)) (old : AtAddress E o A b s) :
    Table (A ++ [b]) (Phys.body E o) s := by
  intro B x P c R len eq sc bill _
  rw [← List.append_assoc] at eq
  have prefixBody : B ++ P ++ [c] <+: (Phys.body E o).cols := ⟨R,by rw [List.append_assoc];exact eq.symm⟩
  obtain ⟨T,t⟩ := show (Phys.body E o).cols <+: follow E o from List.takeWhile_prefix _
  rw [eq,List.append_assoc,List.cons_append] at t
  obtain ⟨y,path,a,r,body⟩ := follow_place st get t.symm
  rw [← List.append_assoc] at path
  obtain ⟨fixed,cap⟩ := old _ _ _ _ _ len path a r prefixBody sc bill.first
  refine ⟨fixed,?_⟩
  intro j pos same
  have u := cap j pos same
  have z : (A ++ [b]).length+(B ++ P).length = j.x := by
    rw [List.length_append] at len
    simp only [List.length_append] at len ⊢;omega
  rw [body,z,HistRun.unpack] at u
  rw [← HistRun.unpack (Phys.body E o),eq,← show (A ++ [b]).length = A.length+1 by simp] at fit
  have rows := (fit_cons.mp (fit_append.mp fit).2).2.2
  rw [z] at rows
  rw [betaTop j rows]
  exact (beta_mono j ((forest_prefix (D := forest _) (high_prefix _ _ R)).trans (body_prefix _ _ T))).trans u

theorem actualTotal (path : InL E) (st : StackAt E o A) (get : E.colAt o = some b)
    (start : Start A b (Phys.body E o)) (en : Entrance A b (Phys.body E o))
    (rank : Ranked (A.length+1) (Phys.body E o).cols)
    (old : ∀ s ∈ menu A.length (Phys.body E o), AtAddress E o A b s) :
    ∃ L, execute A b (Phys.body E o) = some L ∧ Finished A b (Phys.body E o) L :=
  tableTotal start en rank (path_order path st get) (fun _ m => addressTable st get start.entry.fit (old _ m))
end R5Z.HistPending

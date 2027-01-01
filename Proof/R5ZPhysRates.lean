import R5ZPhysLocal

/-! 对每枚可见价格，按真实 Loc 枚举直到兑现或越过。高位只用纯次费。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
open OmegaY.Normalization.Scale (Addr Table Loc)
open R5Z.OY.Physical (pick tag)
variable {E : Forest} {c : ColAddr} {A : Table} {S : Stack} {q p k i : ℕ} {b h : Addr}
  {fee : ℕ → Addr → Key} {ok : Addr → Prop} {a : Key} {T : List (Token Key)}

/-- 本名组的每一正次均按纯费登记。低位及内组不受此条约束。 -/
def FullHigh (fee : ℕ → Addr → Key) : Prop :=
  ∀ q j, fee q (Table.bare q (j+1)) = pureFee (j+1)

def nominal (low : ℕ → Addr → Key) (q : ℕ) (h : Addr) :=
  if h.deg = 0 then low q h else pureFee h.deg

theorem nominal_full (low : ℕ → Addr → Key) : FullHigh (nominal low) := by
  intro q j
  simp [nominal,Table.bare,Addr.deg]

def Graded (E : Forest) (c : ColAddr) : Prop :=
  ∀ a ∈ keys (row E c), ∃ j, a < pureFee j

theorem pure_mono : StrictMono pureFee := by
  apply strictMono_nat_of_lt_succ
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pureFee,pureFee,List.replicate_succ,List.replicate_succ (n := i+1)]
    change Tree.cmpCols _ _ _ = .lt
    rw [Tree.cmpCols,Tree.cmpCol_self];exact ih

def Upward (ok : Addr → Prop) := ∀ ⦃b g⦄, ok b → b < g → ok g

theorem Upward.above (m : Upward ok) (b : Addr) : Upward (fun g => ok g ∧ b < g) :=
  fun ⦃_ _⦄ v t => ⟨m v.1 t,v.2.trans t⟩

theorem ceiling_row (full : FullHigh fee) (graded : Graded E c)
    (suf : tag q a :: T <:+ tokens (row E c)) (m : Upward ok)
    (start : ∃ g, Loc A q g ∧ ok g) : ∃ g, Loc A q g ∧ ok g ∧ a < fee q g := by
  obtain ⟨b,l,y⟩ := start
  have mem := suf.sublist.subset (List.mem_cons_self (a := tag q a) (l := T))
  obtain ⟨u,z,e⟩ := List.mem_map.mp mem
  obtain rfl := toLex.injective e
  obtain ⟨j,k⟩ := graded a (List.mem_map.mpr ⟨(q,a),z,rfl⟩)
  let d := b.deg + j
  have gt : b < Table.bare q (d+1) := lt_of_not_ge fun t => by
    have := Table.bare_bound l.valid l.size l.pos t
    unfold d at this;omega
  exact ⟨Table.bare q (d+1),Loc.head q (d+1) _,m y gt,by rw [full];exact k.trans_le (pure_mono.monotone (by unfold d;omega))⟩

/-- 迟早找到第一条整价不低于 a 的行，此前低整价全部被 a 吸收。 -/
theorem reach_charge {P : (Addr → Prop) → Prop} (m : Upward ok)
    (stop : ∃ g, Loc A q g ∧ ok g ∧ a < fee q g)
    (finish : ∀ u, Upward u → ∀ b, pick A q u = some b → a ≤ fee q b → P u)
    (again : ∀ u, Upward u → ∀ b, pick A q u = some b → fee q b < a →
      P (fun g => u g ∧ b < g) → P u) : P ok := by
  classical
  obtain ⟨g,l,y,k⟩ := stop
  suffices ∀ F : Finset Addr, (∀ z, Loc A q z → ok z → z ≤ g → z ∈ F) → P ok from
    this (Table.local_finite l).toFinset fun _ v _ f => (Table.local_finite l).mem_toFinset.mpr ⟨v,f⟩
  intro F
  induction F using Finset.strongInductionOn generalizing ok with
  | _ F ih =>
    intro cover
    obtain ⟨b,z⟩ := OY.Physical.least_exists (A := A) (i := q) (ok := ok) ⟨_,l,y⟩
    have r := OY.Physical.pick_iff.mpr z
    rcases le_or_gt a (fee q b) with s|s
    · exact finish _ m _ r s
    have e := z.2.2 l y
    have lt : b < g := e.lt_of_ne (fun h => by subst g;exact (s.trans k).false)
    apply again _ m _ r s
    exact ih _ (Finset.erase_ssubset (cover b z.1 z.2.1 e)) (m.above b) ⟨y,lt⟩
      (fun t a v b => Finset.mem_erase.mpr ⟨v.2.ne',cover t a v.1 b⟩)

end R5Z.Phys

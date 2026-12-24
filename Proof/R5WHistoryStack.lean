import R5WHistoryReply

/-! A visible stack supplies all earlier physical columns to the query. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WHistory
open R5WInternal R5WCode Encodable Denumerable OneY.PairPTO.ACA
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank
noncomputable section

def Visible (E : Forest) (x : Nat) (a : ColAddr) :=
  ∀ i o, a.resolve 0 i = some o → (cells x).getD i 0 = encode (col ((E.colAt o).getD []))

variable {E : Forest} {x : Nat} {a : ColAddr}

theorem Visible.edge (v : Visible E x a) (q : Col) (k : Nat) {i : Nat} (l : i < a.num 0) (j : Nat) :
    reply StdM (encode (request x (a.num 0) q k)) i = StdM.S j ↔
    Edge E (actualKeys E) a (asks (a.num 0) q k) i j := by
  obtain ⟨o,h⟩ := Option.isSome_iff_exists.mp
    ((ColAddr.resolve_isSome_iff 0 a i).mpr ⟨Nat.zero_le _,l⟩)
  rw [reply_eq,reply_std (ColAddr.resolve_num h) l.le (v i o h)]
  change encode _ = encode (some j) ↔ _
  simp only [encode_injective.eq_iff,Edge,h,Option.some.injEq,exists_eq_left']

theorem Visible.path (v : Visible E x a) (src : InL E) (q : Col) (k : Nat) {i : Nat}
    (l : i < a.num 0) (p : Nat) :
    Reaches StdM (encode (request x (a.num 0) q k)) i p ↔
    Path E (actualKeys E) a (asks (a.num 0) q k) i p := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [flag_step]
    constructor
    · rintro (rfl | ⟨j,h,e,r⟩)
      · exact .refl
      exact .head ((v.edge q k l j).mp e) ((ih j h (h.trans l)).mp r)
    intro h
    rcases Relation.ReflTransGen.cases_head h with e | ⟨j,h,r⟩
    · exact .inl e
    have hj := edge_lt src.1 h
    exact .inr ⟨j,hj,(v.edge q k l j).mpr h,(ih j hj (hj.trans l)).mpr r⟩

def single : Col := [(0,Tree.empty)]

theorem asks_one (t : Nat) : asks t single 1 = one := by
  rw [asks,cutQuery,nu_of_noninc]
  · simp [keys,single,one,relKey,Tree.empty,Tree.map,Tree.mapCols]
  simp [keys,single,Noninc]

theorem asks_none (t : Nat) : asks t [] 0 = [] := by rw [asks,cutQuery_zero]

theorem asks_cut {c : Col} (hc : E.colAt a = some c) (k : Nat) :
    asks (a.num 0) c k = cutQuery (actualKeys E a) k := by
  simp only [asks,keys,List.map_map,Function.comp_def,actualKeys,hc,Option.getD_some]

/-- The same underlying natural can occur on many distinct stacks. -/
theorem Visible.restrict {i : Nat} {o : ColAddr} (v : Visible E x a)
    (h : a.resolve 0 i = some o) : Visible E x o := by
  intro j u e
  have l := ColAddr.resolve_lt e
  rw [ColAddr.resolve_num h] at l
  exact v j u ((ColAddr.resolve_of_resolve_lt h l).symm.trans e)

theorem Visible.upper (v : Visible E x a) (src : InL E) {p : Nat} (l : p < a.num 0) :
    (∃ y < a.num 0, (parents E a)[0]? = some y ∧
      Reaches StdM (encode (request x (a.num 0) [] 0)) y p) ↔
      ∃ o, a.resolve 0 p = some o ∧ Under E o a := by
  constructor
  · rintro ⟨y,hy,hp,r⟩
    have path := (v.path src _ _ hy p).mp r
    rw [asks_none] at path
    exact under_path src path (under_slot src (mem_colAddrs_of_parents hp) hp)
  rintro ⟨o,res,u⟩
  have aux {z : ColAddr} (h : Under E o z) (e : a.resolve 0 (z.num 0) = some z) :
      Path E (actualKeys E) a [] (z.num 0) (o.num 0) := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head c b step _ ih =>
      obtain ⟨j,hj,r⟩ := Option.bind_eq_some_iff.mp step
      rw [← ColAddr.resolve_num r] at hj r
      have r' := r
      rw [ColAddr.resolve_of_resolve_lt e (ColAddr.resolve_lt r)] at r'
      refine .head ⟨c,e,?_⟩ (ih r')
      rw [Scan.resp_eq_parents,cursor_nil_right];exact hj
  rcases Relation.ReflTransGen.cases_head u with eq | ⟨b,step,h⟩
  · rw [eq,ColAddr.resolve_num res] at l; exact (lt_irrefl _ l).elim
  obtain ⟨j,hj,r⟩ := Option.bind_eq_some_iff.mp step
  have lj := ColAddr.resolve_lt r
  refine ⟨j,lj,hj,(v.path src _ _ lj p).mpr ?_⟩
  rw [asks_none,← ColAddr.resolve_num res,← ColAddr.resolve_num r]
  exact aux h (by rw [ColAddr.resolve_num r];exact r)
end
end R5WHistory

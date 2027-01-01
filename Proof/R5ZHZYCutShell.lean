import R5ZHZYCutPrice
import R5ZHZYCutWrite
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5ZHZYCut
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WordPrice
open LetterHeight (bump_printed strict_bump)
variable {x u c t p i j k n y z b : ℕ} {a l : Letter} {s q P Q : Row} {v r β : Word} {E F : Expr}
variable {B : Expr}

def Via (E : Expr) (x : ℕ) (Q : Row) (v : Word) (p : ℕ) :=
  ∃ z, z < x ∧ Hit Q v z ∧ Path E v z p

structure Shell (E B : Expr) (x y : ℕ) (β : Word) (Q : Row) : Prop where
  read : Read x Q
  run : R4Prefix.Path (B.snoc ((physical x Q).snoc (y+1) .nil)) E
  lt : price Q < β
  paid : Via E x Q (price Q) y
  low : ∀ v, Key x v → v < β → ∀ p, p < x → Path E v x p → Via E x Q v p

theorem Hit.ext (h : Hit P v p) (pre : P <+: Q) : Hit Q v p := by
  obtain ⟨i,hi,rfl,l⟩ := h
  obtain ⟨s,rfl⟩ := pre
  refine ⟨i,by simp;omega,by rw [List.getElem_append_left hi],?_⟩
  rwa [bound,List.take_append_of_le_length hi]
theorem via_weaken (h : Via E x Q v p) (l : r ≤ v) : Via E x Q r p := by
  obtain ⟨z,hz,⟨i,hi,hp,ht⟩,path⟩ := h
  exact ⟨z,hz,⟨i,hi,hp,l.trans ht⟩,weaken path l⟩

theorem via_of (g : Generated E) (sh : Shape E) (rs : Read x s)
    (eq : E.columns[x]? = some (physical x s)) (hi : i < s.length)
    (pre : s.take i <+: Q) (paid : Via E x Q (price Q) s[i].1)
    (le : price Q ≤ bound s (i+1)) (hv : v ≤ price Q)
    (hp : p < x) (path : Path E v x p) : Via E x Q v p := by
  rcases path.cases_head with h|⟨z,h,tail⟩
  · omega
  obtain ⟨j,hj,rfl,ok⟩ := (hit_iff rs eq).mp h
  rcases lt_or_ge j i with l|l
  · refine ⟨_,h.lt,Hit.ext ?_ pre,tail⟩
    refine ⟨j,by simp;omega,by rw [List.getElem_take],?_⟩
    rwa [bound,List.take_take,min_eq_left l]
  obtain ⟨z,hz,hit,rest⟩ := via_weaken paid hv
  exact ⟨z,hz,hit,rest.trans ((along g sh rs eq hi hj l (hv.trans le)).trans tail)⟩

theorem paid_of (g : Generated E) (sh : Shape E) (rs : Read x s)
    (eq : E.columns[x]? = some (physical x s)) (hi : i < s.length)
    (big : [w] ≤ bound s i) : Via E x (s.take i) (bound s i) s[i].1 := by
  cases i with
  | zero => exact (big.not_gt (List.nil_lt_cons ..)).elim
  | succ i =>
    refine ⟨_,(rs.good _ (List.getElem_mem (show i < s.length by omega))).1,
      ⟨i,by simp;omega,by rw [List.getElem_take],?_⟩,along g sh rs eq (by omega) hi (by omega) le_rfl⟩
    rw [bound,bound,List.take_take,min_self]
theorem paid_write (hy : y < x) (ne : v ≠ []) (P : Row) :
    Via E x (P ++ v.map (Prod.mk y)) (price (P ++ v.map (Prod.mk y))) y := by
  rcases List.eq_nil_or_concat v with h|⟨t,a,rfl⟩
  · contradiction
  rw [List.concat_eq_append,List.map_append,←List.append_assoc,List.map_singleton]
  generalize P ++ t.map (Prod.mk y) = q
  refine ⟨y,hy,⟨q.length,by simp,by simp,?_⟩,.refl⟩
  rw [bound,List.take_of_length_le (by simp)]

theorem read_write (rs : Read x (P ++ [(y,a)])) (hd : Desc v)
    (ok : ∀ z ∈ v, Valid x z ∧ z < a) (big : [w] ≤ v.foldl push (price P)) :
    Read x (P ++ v.map (Prod.mk y)) := by
  refine ⟨?_,?_⟩
  · intro h hh
    rcases List.mem_append.mp hh with hm|hm
    · exact rs.good _ (List.mem_append_left _ hm)
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    exact ⟨(rs.good (y,a) (by simp)).1,(ok z hz).1⟩
  rcases rs.front with rfl|⟨p,l,t,eq,hp,hl⟩
  · left;rfl
  right
  cases P with
  | cons b P => exact ⟨p,l,_,by rw [(List.cons.inj eq).1];rfl,hp,hl⟩
  | nil =>
    have hv : [w] ≤ v := big.trans_eq (ν_of_desc hd)
    cases v with
    | nil => exact (hv.not_gt (List.nil_lt_cons ..)).elim
    | cons z v =>
      have wz : w ≤ z := (consLE.mp hv).elim le_of_lt fun h => h.1.le
      exact ⟨y,z,_,rfl,by simp at eq;omega,ew.trans_le wz⟩
theorem pre_shape (sh : Shape E) (h : B.columns <+: E.columns) : Shape B := by
  obtain ⟨s,he⟩ := h
  intro i C hi
  exact sh i C (by rw [←he,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose,hi])

theorem read_pre (rs : Read x s) (pre : P <+: s) (ne : P ≠ []) : Read x P := by
  refine ⟨fun z hz => rs.good _ (pre.subset hz),?_⟩
  obtain ⟨t,rfl⟩ := pre
  obtain ⟨b,u,rfl⟩ := List.exists_cons_of_ne_nil ne
  rcases rs.front with rfl|⟨p,a,v,h,hp,ha⟩
  · left;rfl
  exact .inr ⟨p,a,u,by rw [(List.cons.inj h).1],hp,ha⟩

theorem shell (g : Generated E) (sh : Shape E) (rs : Read x s)
    (eq : E = B.snoc (physical x s)) (len : B.columns.length = x) (h : Key x β)
    (f : First s β i) : ∃ Q, Shell E B x (s[i]'f.lt).1 β Q := by
  let a := (s[i]'f.lt).2
  let y := (s[i]'f.lt).1
  let P := s.take i
  have pre : P ++ [(y,a)] <+: s := by
    simpa only [P,y,a,Prod.mk.eta,List.take_succ_eq_append_getElem f.lt] using List.take_prefix (i+1) s
  have rp := read_pre rs pre (by simp)
  have par : y < x ∧ Valid x a := rs.good _ (List.getElem_mem f.lt)
  have hx : 0 < x := by omega
  have hit : E.columns[x]? = some (physical x s) := by
    rw [eq,Expr.columns,←len,List.getElem?_concat_length]
  have ep : bound s (i+1) = push (price P) a := by
    rw [bound,List.take_succ_eq_append_getElem f.lt,price,letters,List.map_append,ν,List.foldl_append];rfl
  obtain ⟨v,hd,ok,big,lt,cover⟩ := pay hx h f.before (a:=a) (f.atHead.trans_eq ep)
  let Q := P ++ v.map (Prod.mk y)
  have eqQ : price Q = v.foldl push (bound s i) := by
    simp [price,Q,letters,List.map_map,Function.comp_def,ν,bound,P]
  rw [←eqQ] at lt cover
  have paid : Via E x Q (price Q) y := by
    rcases eq_or_ne v [] with rfl|ne
    · simpa only [Q,P,bound,y,List.map_nil,List.append_nil] using paid_of g sh rs hit f.lt big
    exact paid_write par.1 ne P
  refine ⟨Q,read_write rp hd ok big,?_,lt,paid,fun v kv lv p hp path =>
    via_of g sh rs hit f.lt (List.prefix_append P _) paid (lt.le.trans f.atHead) (cover v kv lv) hp path⟩
  have clip : R4Prefix.Path (B.snoc (physical x (P ++ [(y,a)]))) E := by
    rw [eq] at g ⊢
    exact R4Prefix.Archive.atom g (.heads (by rw [snoc];simp)
      (by rw [entries_physical,entries_physical];exact pre.map _))
  rw [snoc] at clip
  have don := donors (pre_shape sh (by rw [eq,Expr.columns];exact List.prefix_append ..)) len hx rp.front
  unfold Q;rw [phys_put]
  exact (write don (R4Prefix.generated g clip) par.2 hd ok).trans clip
end R5ZHZYCut

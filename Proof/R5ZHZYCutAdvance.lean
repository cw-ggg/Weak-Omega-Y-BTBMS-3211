import R5ZHZYCutSplice
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5ZHZYCut
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WordPrice
open LetterHeight (bump_printed strict_bump)
variable {x u c t p i j k n y z b : ℕ} {a l : Letter} {s q P Q : Row} {v r β : Word} {E F : Expr}
variable {B G : Expr}

structure Reduced (E G : Expr) (x : ℕ) (β : Word) : Prop where
  down : R4Prefix.Path G E
  keep : Shared E G x
  low : ∀ v, Key x v → v < β → ∀ p, Path E v x p → Path G v x p

theorem Reduced.pull (h : Reduced E G x β) (r : Result G x c n β F) : Result E x c n β F := by
  refine ⟨?_,r.shape,r.len,fun b hb u hu v p path => r.copy b hb u hu v p (h.keep.path hu path),
    fun b hb v key lt p path => r.low b hb v key lt p (h.low v key lt p path)⟩
  have d := h.down
  clear h
  induction d with
  | refl => exact r.down
  | tail _ st ih => exact ih.tail st

theorem advance (g : Generated E) (sh : Shape E) (pre : B.columns <+: E.columns)
    (len : B.columns.length = x) (left : y < x) (lt : c < y)
    (ready : Shell E B x y β Q) (tail : Path E β y c) :
    ∃ s, let G := B.snoc (physical x s)
         Reduced E G x β ∧ Shape G ∧ Read x s ∧ Path G β x c ∧ (∀ p, Hit s β p → p < y) := by
  obtain ⟨F,s,step,sp⟩ := spliceRun sh pre len left ready.read 1
  have at0 := sp.atSeam 0 (by decide)
  rw [Nat.zero_mul,Nat.add_zero] at at0
  let T := seam y 0 s Q
  let G := B.snoc (physical x T)
  have rt : Read x T := sp.rs.seam sp.rq left 0
  have hit : G.columns[x]? = some (physical x T) := by
    rw [show G.columns = B.columns ++ [physical x T] from rfl,←len,List.getElem?_concat_length]
  have keep : Shared E G x := by
    intro i hi
    obtain ⟨t,he⟩ := pre
    rw [show G.columns = B.columns ++ [physical x T] from rfl,←he,
      List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
  have cut : G.columns <+: F.columns := by
    have prefixEq : B.columns = F.columns.take x := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < x
      · rw [List.getElem?_take_of_lt hi,sp.keep i hi,←keep i hi,
          show G.columns = B.columns ++ [physical x T] from rfl,List.getElem?_append_left (by omega)]
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp;omega)]
    obtain ⟨hx,e⟩ := List.getElem?_eq_some_iff.mp at0
    have eq : G.columns = F.columns.take (x+1) := by
      rw [show G.columns = B.columns ++ [physical x T] from rfl,prefixEq,
        List.take_succ_eq_append_getElem hx,e]
    rw [eq];exact List.take_prefix ..
  have run := Relation.ReflTransGen.head step ready.run
  have path := R4Prefix.Archive.atom (R4Prefix.generated g run) (R4Prefix.AtomPrefix.columns (x:=F) (y:=G) cut)
  refine ⟨T,⟨path.trans run,keep,?_⟩,pre_shape (sp.shape sh) cut,rt,?_,
    fun _ h => seam_parent sp.rs.good ready.lt h⟩
  · intro v key l p h
    rcases (path_le h).eq_or_lt with rfl|hp
    · exact .refl
    obtain ⟨z,hz,a,b⟩ := ready.low _ key l _ hp h
    have preQ : Q <+: T := by
      have eq : shift y 0 = id := by funext z;simp [shift,bump]
      unfold T;rw [seam,eq,List.map_id];exact List.prefix_append ..
    exact .head ⟨_,rt,hit,a.ext preQ⟩ (keep.path hz b)
  · rcases tail.cases_head with he|⟨z,a,b⟩
    · omega
    have ok := (donor sp.rs.good Q 0 ((hit_iff sp.rs sp.root).mp a)).resolve_right ready.lt.not_ge
    exact .head ⟨_,rt,hit,ok⟩ (keep.path (a.lt.trans left) b)

theorem chase (g : Generated E) (sh : Shape E) (eq : E = B.snoc (physical x s))
    (len : B.columns.length = x) (rs : Read x s) (left : c < x) (key : Key x β)
    (f : First s β i) (tail : Path E β (s[i]'f.lt).1 c) (k : ℕ) (bound : (s[i]'f.lt).1 < k)
    (n : ℕ) : ∃ F, Result E x c n β F := by
  induction k generalizing E s i with
  | zero => omega
  | succ k ih =>
    have pre : B.columns <+: E.columns := by rw [eq,Expr.columns];exact List.prefix_append ..
    have l := (rs.good _ (List.getElem_mem f.lt)).1
    obtain ⟨Q,ready⟩ := shell g sh rs eq len key f
    rcases (path_le tail).eq_or_lt with h|lt
    · rw [h];exact finish sh pre len l ready n
    obtain ⟨t,red,shape,rt,path,limit⟩ := advance g sh pre len l lt ready tail
    have gen := R4Prefix.generated g red.down
    have hit : (B.snoc (physical x t)).columns[x]? = some (physical x t) := by
      rw [Expr.columns,←len,List.getElem?_concat_length]
    obtain ⟨j,first,rest⟩ := greedy gen shape rt hit key.ne left path
    have z := limit _ ⟨j,first.lt,rfl,first.atHead⟩
    obtain ⟨F,result⟩ := ih gen shape rfl rt first rest (by omega)
    exact ⟨F,red.pull result⟩

theorem cut (g : Generated E) (sh : Shape E) (len : E.columns.length = x+1) (left : c < x)
    (key : Key x β) (h : Path E β x c) (_hn : 0 < n) : ∃ F, Result E x c n β F := by
  cases E with
  | nil => simp [Expr.columns] at len
  | snoc B C =>
    rw [Expr.columns,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at len
    have hit : (B.snoc C).columns[x]? = some C := by rw [Expr.columns,←len,List.getElem?_concat_length]
    obtain ⟨s,rs,rfl⟩ := sh _ _ hit
    obtain ⟨i,f,t⟩ := greedy g sh rs hit key.ne left h
    exact chase g sh rfl len rs left key f t x (rs.good _ (List.getElem_mem f.lt)).1 n
end R5ZHZYCut

import R5ZHZYCutMove
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5ZHZYCut
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw WordPrice
open LetterHeight (bump_printed strict_bump)
variable {x u c t p i j k n y z b : ℕ} {a l : Letter} {s q P Q : Row} {v r β : Word} {E F : Expr}
variable {B : Expr}

structure Splice (E F : Expr) (x c n : ℕ) (s Q : Row) : Prop where
  rs : Read c s
  rq : Read x Q
  left : c < x
  len : F.columns.length = x+n*(x-c)
  keep : ∀ i, i < x → F.columns[i]? = E.columns[i]?
  root : E.columns[c]? = some (physical c s)
  atSeam : ∀ b, b < n → F.columns[x+b*(x-c)]? = some (physical (x+b*(x-c)) (seam c (b*(x-c)) s Q))
  inside : ∀ b, b < n → ∀ i, c < i → i < x → F.columns[slide x c (b+1) i]? =
    (E.columns[i]?).map (raiseColumn (c+1) ((b+1)*(x-c)))

/-- 普通展开式在控制头处严格下降。 -/
theorem spliceRun (sh : Shape E) (pre : B.columns <+: E.columns) (width : B.columns.length = x)
    (left : c < x) (rq : Read x Q) (n : ℕ) :
    ∃ F s, Raw.Step F (B.snoc ((physical x Q).snoc (c+1) .nil)) ∧ Splice E F x c n s Q := by
  have old (i : ℕ) (hi : i < x) : E.columns[i]? = B.columns[i]? := by
    obtain ⟨t,e⟩ := pre
    rw [←e,List.getElem?_append_left (by omega)]
  have hc : c < B.columns.length := by omega
  have eq : E.columns[c]? = some B.columns[c] := by rw [old c left,List.getElem?_eq_getElem hc]
  obtain ⟨s,rs,e⟩ := sh _ _ eq
  let past := B.columns.take c
  let body := B.columns.drop (c+1)
  have decomp : B.columns = past ++ physical c s :: body :=
    (List.take_append_drop c B.columns).symm.trans (by rw [List.drop_eq_getElem_cons hc,e])
  have pos : past.length = c := List.length_take_of_le hc.le
  have gap : body.length+1 = x-c := by unfold body;rw [List.length_drop];omega
  have span : c + (x-c) = x := by omega
  let F := Expr.ofColumns (B.columns ++ copies c (x-c) Q (survivors s Q) body 0 n)
  have cols : F.columns = B.columns ++ copies c (x-c) Q (survivors s Q) body 0 n :=
    TBMSY.Band.list_columns _
  have run := fs_blocks past body decomp pos gap rs.good (q:=Q) (by rw [span];exact rq.good) n
  rw [span] at run
  refine ⟨F,s,⟨by simp,n,run⟩,rs,rq,left,by rw [cols,List.length_append,copies_length gap,width],
    ?_,by rw [eq,e],fun b hb => seam_get width span gap hb cols,?_⟩
  · intro i hi
    rw [cols,List.getElem?_append_left (by omega),old i hi]
  intro b hb i hci hi
  let k := i-c-1
  have idx : i-c = k+1 := by unfold k;omega
  have addr : slide x c (b+1) i = x + (b*(x-c) + (k+1)) := by
    rw [slide,bump,if_neg (by omega),Nat.succ_mul];omega
  rw [cols,addr,List.getElem?_append_right (by omega),width,Nat.add_sub_cancel_left,
    copies_get gap hb (by omega),block,List.getElem?_cons_succ,List.getElem?_map,
    old i hi,decomp,List.getElem?_append_right (by omega),pos,idx,List.getElem?_cons_succ]

theorem Splice.shape (sp : Splice E F x c n s Q) (sh : Shape E) : Shape F := by
  intro i C h
  rcases lt_or_ge i x with a|a
  · rw [sp.keep i a] at h;exact sh _ _ h
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  rw [sp.len] at hi
  obtain ⟨b,hb,rfl | ⟨k,hk,hx,rfl⟩⟩ := position sp.left a hi
  · rw [sp.atSeam b hb] at h
    exact ⟨_,sp.rs.seam sp.rq sp.left _,(Option.some.inj h).symm⟩
  rw [sp.inside b hb k hk hx] at h
  obtain ⟨D,eq,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨q,r,rfl⟩ := sh _ _ eq
  exact ⟨_,r.shifted hk _,raise_physical ..⟩

def Shared (E F : Expr) (x : ℕ) := ∀ i, i < x → F.columns[i]? = E.columns[i]?

theorem Shared.path (h : Shared E F x) (l : u < x) (path : Path E v u p) : Path F v u p := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head a _ ih =>
    refine .head ?_ (ih (a.lt.trans l))
    obtain ⟨q,r,eq,hit⟩ := a
    exact ⟨q,r,(h _ l).trans eq,hit⟩

def Copy (E F : Expr) (x c b : ℕ) : Prop := ∀ u, u < x → ∀ v p, Path E v u p →
  Path F (rename x c b v) (slide x c b u) (slide x c b p)

theorem Splice.via (sp : Splice E F x c n s Q) (hb : b < n) (copy : Copy E F x c b)
    (h : Via E x Q v p) : Path F (rename x c b v) (slide x c b x) (slide x c b p) := by
  obtain ⟨z,hz,hit,path⟩ := h
  rw [slide_x sp.left]
  exact .head ⟨_,sp.rs.seam sp.rq sp.left _,sp.atSeam _ hb,(hit.shifted c _).ext
    (List.prefix_append ..)⟩ (copy _ hz _ _ path)

theorem Splice.rootStep (sp : Splice E F x c n s Q) (hb : b < n) (copy : Copy E F x c b)
    (pay : Via E x Q (price Q) c) (h : Hop E v c p) :
    Path F (rename x c (b+1) v) (slide x c (b+1) c) (slide x c (b+1) p) := by
  have hp := h.lt
  obtain ⟨i,hi,par,l⟩ := (hit_iff sp.rs sp.root).mp h
  have fix (t : ℕ) : rename x c t v ≤ bound s (i+1) :=
    (map_mono c _ l).trans_eq (bound_fixed sp.rs.good le_rfl _ _)
  have hh : Hop E (bound s (i+1)) c p := (hit_iff sp.rs sp.root).mpr ⟨_,hi,par,le_rfl⟩
  rw [slide_root sp.left,show slide x c (b+1) p = p from if_pos hp]
  rcases donor sp.rs.good Q (b*(x-c)) ((hit_iff sp.rs sp.root).mp hh) with hit|le
  · exact weaken (.single ⟨_,sp.rs.seam sp.rq sp.left _,sp.atSeam b hb,hit⟩) (fix _)
  have path := (sp.via hb copy (via_weaken pay le)).trans (copy c sp.left _ _ (.single hh))
  rw [slide_x sp.left,show slide x c b p = p from if_pos hp,rename,bound_fixed sp.rs.good le_rfl] at path
  exact weaken path (fix _)

theorem Splice.step (sp : Splice E F x c n s Q) (hb : b < n) (copy : Copy E F x c b)
    (pay : Via E x Q (price Q) c) (lt : u < x) (h : Hop E v u p) :
    Path F (rename x c (b+1) v) (slide x c (b+1) u) (slide x c (b+1) p) := by
  rcases lt_trichotomy u c with l|rfl|l
  · have hp := h.lt.trans l
    obtain ⟨q,r,eq,hit⟩ := h
    rw [show slide x c (b+1) u = u from if_pos l,show slide x c (b+1) p = p from if_pos hp]
    have k := hit.shifted c ((b+1)*(x-c))
    rw [fixed r.good l.le,bump,if_pos hp] at k
    exact .single ⟨q,r,(sp.keep u lt).trans eq,k⟩
  · exact sp.rootStep hb copy pay h
  obtain ⟨q,r,eq,hit⟩ := h
  refine .single ⟨_,r.shifted l _,?_,hit.shifted c _⟩
  rw [sp.inside b hb u l lt,eq,Option.map_some,raise_physical];rfl

theorem Splice.copy (sp : Splice E F x c n s Q) (pay : Via E x Q (price Q) c)
    (b : ℕ) (hb : b ≤ n) : Copy E F x c b := by
  induction b with
  | zero =>
    intro u lt v p h
    rw [rename_zero,slide_zero,slide_zero]
    exact Shared.path sp.keep lt h
  | succ b ih =>
    have prev := ih (by omega)
    intro u lt v p h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head a _ ih => exact (sp.step hb prev pay lt a).trans (ih (a.lt.trans lt))

theorem finish (sh : Shape E) (pre : B.columns <+: E.columns) (len : B.columns.length = x)
    (left : c < x) (ready : Shell E B x c β Q) (n : ℕ) : ∃ F, Result E x c n β F := by
  obtain ⟨F,s,step,sp⟩ := spliceRun sh pre len left ready.read n
  refine ⟨F,.head' step ready.run,sp.shape sh,sp.len,sp.copy ready.paid,?_⟩
  intro b hb v key lt p path
  rcases (path_le path).eq_or_lt with rfl|l
  · exact .refl
  exact sp.via hb (sp.copy ready.paid _ hb.le) (ready.low v key lt p l path)
end R5ZHZYCut

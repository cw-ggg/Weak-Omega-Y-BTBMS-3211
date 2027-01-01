import R5ZFrontBTGateNative

/-! 外根一裸。普通片只需按原名装配。未用总头的许可或正位返回。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun (Forward Link Live supportLeaves start_link)
open R5ZRaisedBT hiding outer
open R5ZBTMaterial (paintAll unitQ bare_query inside_ne)
open R5ZRenameBTFull (past past_num past_cols drop_col next_cols height_cols col_mem paint_mem)
open R5ZRaiseNativeBT (internal_all zone_bound bare_bound up_end)
open R5Z.Cantor R5Z.Cantor.Queries R5ZFrontBTGate
open R5ZStableBT (decodeHead Original)
variable {s t : Forward} {f : ℕ → ℕ} {n p k : ℕ} {cs ds : List Column}
  {F H Y : Forest} {c z w : ColAddr}

theorem richer (a : Shape H) (i : ℕ) : R5ZFan.finite i < decodeHead H := by
  obtain ⟨C,T,g⟩ := List.exists_cons_of_ne_nil a.nonempty
  have h := a.tall C (by rw [g];exact .head _)
  rw [tall,decide_eq_true_eq] at h
  change R5ZFan.finite i < Tree.node ([] :: (decodeHead H).cols.tail)
  rw [R5ZFan.finite,g,List.replicate_succ,board_lt]
  exact List.Lex.cons (List.Lex.rel h)

theorem prices (a : Shape H) (t : Tagged Codec.forests (supportLeaves H)) :
    R5ZRaiseNativeBT.Prices (Original H) (decodeHead H) := by
  rintro _ y ⟨rfl,m⟩
  have sub := (width_iff t).mp (le_refl _)
  have h : ∀ y ∈ R5ZZoneBTRun.values H,
      leaves (Codec.forests.read y).term ⊆ R5ZFrontBTGate.old (width H) := by
    intro v j x u
    exact sub (Table.inside.mpr ⟨_,List.mem_map_of_mem j,u⟩)
  have key := plain_price (f:=Tree.empty) (a.standard _ (by rw [← R5ZZoneBTRun.values_eq];exact m)) (h _ m)
  obtain ⟨x,e,i,l⟩ := R5ZRaiseNativeBT.price_bound (key (by exact List.Pairwise.nil))
  exact ⟨x,e,l.trans (richer a i)⟩

def OneAt (F : Forest) (z : ColAddr) := ∀ ⦃k w⦄, IsUpward F z k 0 → Along F z k 0 →
    z.resolve 0 0 = some w → query F z k = unitQ →
    suffix F z k ≤ shift 0 (z.num 0-0) (suffix F w (pos (row F w) (query F z k)))

-- 与 R5ZRaiseNativeBTCover 的地址分解相同，此处只传播一裸的断言。
def Ones (F : Forest) (z : ColAddr) (ds : List Column) :=
  ∀ w ∈ (Tree.node ds : Forest).colAddrs, OneAt F (underCol z w)

theorem append_cover (l : Ones F z cs) (h : Ones F (past z cs.length) ds) : Ones F z (cs ++ ds) := by
  rintro ⟨π,i⟩ m
  rw [Tree.mem_colAddrs_iff] at m
  cases π with
  | nil =>
    change (cs ++ ds)[i]?.isSome at m
    rcases lt_or_ge i cs.length with k|k
    · rw [List.getElem?_append_left k] at m
      exact l (outer i) ((Tree.mem_colAddrs_iff _ _).mpr m)
    rw [List.getElem?_append_right k] at m
    have a := h (outer (i-cs.length)) ((Tree.mem_colAddrs_iff _ _).mpr m)
    rw [past,underCol_assoc_D7] at a
    simp only [underCol,Nat.add_sub_of_le k] at a;exact a
  | cons u π =>
    obtain ⟨j,k⟩ := u
    rw [colAt_node_cons] at m
    rcases lt_or_ge j cs.length with t|t
    · rw [List.getElem?_append_left t] at m
      exact l ⟨(j,k)::π,i⟩ (by rw [Tree.mem_colAddrs_iff,colAt_node_cons];exact m)
    rw [List.getElem?_append_right t] at m
    have a := h ⟨(j-cs.length,k)::π,i⟩ (by rw [Tree.mem_colAddrs_iff,colAt_node_cons];exact m)
    rw [past,underCol_assoc_D7] at a
    simp only [underCol,Nat.add_sub_of_le t] at a;exact a

theorem nil_cover (F : Forest) (z : ColAddr) : Ones F z [] := by
  intro w m;rw [Tree.mem_colAddrs_iff,show (Tree.node [] : Forest) = .empty from rfl,spx_colAt_empty] at m
  contradiction

theorem single_cover {C : Column} (a : OneAt F z)
    (h : ∀ i e, C[i]? = some e → Ones F (underCol z (R5ZRenameBTFull.down i)) e.2.cols) : Ones F z [C] := by
  rintro ⟨π,i⟩ m
  rw [Tree.mem_colAddrs_iff] at m
  cases π with
  | nil =>
    change [C][i]?.isSome at m
    cases i with
    | zero => exact a
    | succ => simp at m
  | cons v π =>
    obtain ⟨j,k⟩ := v
    rw [colAt_node_cons] at m
    cases j with
    | succ => simp at m
    | zero =>
      change (C[k]?.bind (fun x => x.2.colAt ⟨π,i⟩)).isSome at m
      obtain ⟨_,t⟩ := Option.isSome_iff_exists.mp m
      obtain ⟨e,g,d⟩ := Option.bind_eq_some_iff.mp t
      have y := h k _ g ⟨π,i⟩ (by rw [R5ZPaste.node_cols];exact col_mem d)
      rw [underCol_assoc_D7] at y
      cases π with
      | nil => simpa [underCol,R5ZRenameBTFull.down] using y
      | cons x π => cases x;simpa [underCol,R5ZRenameBTFull.down] using y

theorem gap_one (v : CondV F) (first : F.colAt (outer 0) = some []) (sF : Strong F)
    (u : p < z.num 0) (ey : R5ZZoneBTRun.Exit p ds)
    (y : (localSuffix F z).cols = paintAll (z.num 0) p Y.cols ++ ds)
    (real : ∃ x : R5WReselectReview.Cut, Y = x.val.val ∧ Y < F) :
    Ones F z (paintAll (z.num 0) p Y.cols) := by
  obtain ⟨x,rfl,lt⟩ := real
  have std := x.val.property
  have h : R5ZBTMaterial.Frame F z p x.val.val := ⟨u,by rw [y];exact (R5ZZoneBTRun.split_paint u _ ey).1⟩
  intro w m k o up path r _
  have vm := paint_mem _ _ m
  by_cases n : R5Z.Phys.raw x.val.val w = []
  · obtain ⟨C,b⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp vm)
    rw [R5Z.Phys.raw,b,Option.getD_some] at n;subst C
    have d : w.path = [] := by_contra fun t => inside_ne (std_inL std).2.1 b t rfl
    obtain ⟨π,j⟩ := w;change π = [] at d;subst π
    exact bare_bound first (h.outer (i:=j) b) (zone_bound sF lt u y ey (j:=j) b) up r
  exact (internal_all h std vm n).zero v up path r

theorem cover_one (a : Provisional H) (tag : Tagged Codec.forests (supportLeaves H))
    (l : Align (Original H) s t f n cs ds) (link : Link s t f) (size : z.num 0 = t.length)
    (y : (localSuffix (decodeHead H) z).cols = ds) : Ones (decodeHead H) z ds := by
  induction l generalizing z with
  | nil => exact nil_cover _ _
  | @keep s t f n cs ds es _ off _ _ _ ir it =>
    apply append_cover (cs:=[dst f es]) (ds:=ds)
    · apply single_cover
      · intro k w up _ _ q
        have pos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl;contradiction)
        obtain ⟨rfl,p,v,g⟩ := bare_query pos (up_end up).le q
        have e := up_end up
        rw [parents,g] at e
        obtain rfl : v = [] := by simpa using e.symm
        rw [Option.some.inj ((drop_col y).symm.trans g)] at off;contradiction
      intro i u r
      rw [dst,List.getElem?_map] at r
      obtain ⟨w,g,rfl⟩ := Option.map_eq_some_iff.mp r
      apply ir w (List.mem_of_getElem? g) (link.push _)
      · rw [num_underCol,size,List.length_append,List.length_singleton];rfl
      exact height_cols (p:=f w.1) (by rw [Tree.entryAt,drop_col y,Option.bind_some,dst,List.getElem?_map,g];rfl)
    exact it (link.push _) (by rw [past_num,size,List.length_append];rfl) (next_cols y)
  | @gap s t f n cs ds p C as bs w live _ _ rel _ ey _ it =>
    let X : Forest := .node ([]::bs)
    have y' : (localSuffix (decodeHead H) z).cols = paintAll (z.num 0) (f p) X.cols ++ ds := by rw [size,y];rfl
    have g := gap_one a.legal.1 rfl a.toShape.strong ((link.live live).lt.trans_eq size.symm) ey y' (prices a.toShape tag rel)
    rw [size] at g
    apply append_cover g
    apply it (link.skip _ _)
    · simp [past_num,size,paintAll,X,Tree.cols,R5ZZoneBTRun.skip]
    rw [past_cols,y',size,List.drop_left]

theorem one (a : Provisional H) (tag : Tagged Codec.forests (supportLeaves H))
    (up : IsUpward (decodeHead H) c k 0) (path : Along (decodeHead H) c k 0)
    (r : c.resolve 0 0 = some w) (q : query (decodeHead H) c k = unitQ) :
    suffix (decodeHead H) c k ≤ shift 0 (c.num 0-0)
      (suffix (decodeHead H) w (pos (row (decodeHead H) w) (query (decodeHead H) c k))) := by
  have g := cover_one (z:=outer 1) a tag (original a.toShape).2.1 start_link rfl (by rw [←List.drop_one];rfl)
  have root : OneAt (decodeHead H) (outer 0) := by
    intro _ _ _ _ h;have j := ColAddr.resolve_lt h;rw [outer_num] at j;omega
  have all : Ones (decodeHead H) (outer 0) ([]::(decodeHead H).cols.tail) :=
    append_cover (cs:=[[]]) (ds:=(decodeHead H).cols.tail) (single_cover root (by simp)) g
  have v := all c (isUpward_iff_parents_D7.mp up).1
  have eq : underCol (outer 0) c = c := by
    obtain ⟨π,i⟩ := c;cases π with
    | nil => simp [underCol]
    | cons b π => cases b;simp [underCol]
  rw [eq] at v;exact v up path r q
end R5ZFrontBTReturn

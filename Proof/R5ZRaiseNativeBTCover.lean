import R5ZRaiseNativeBTGap
set_option maxHeartbeats 2200000
namespace R5ZRaiseNativeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRenameBTFull (Head past drop_col Law col_mem paint_mem next_cols height_cols)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

/-- 装入这段的所有相对地址均满足列规则，包括任意深度附高。 -/
def Cover (F : Forest) (z : ColAddr) (ds : List Column) :=
  ∀ w ∈ (Tree.node ds : Forest).colAddrs, Total F (underCol z w)

theorem append_cover (l : Cover F z cs) (h : Cover F (past z cs.length) ds) : Cover F z (cs ++ ds) := by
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

theorem nil_cover (F : Forest) (z : ColAddr) : Cover F z [] := by
  intro w m;rw [Tree.mem_colAddrs_iff,show (Tree.node [] : Forest) = .empty from rfl,spx_colAt_empty] at m
  contradiction

theorem single_cover {C : Column} (a : Total F z)
    (h : ∀ i e, C[i]? = some e → Cover F (underCol z (R5ZRenameBTFull.down i)) e.2.cols) : Cover F z [C] := by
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

open R5WReselectReview (Cut)

theorem zone_cover (a : Law E) (e : Entry R E F c z s t f) (l : Live s p)
    (x : Head E c p) (ey : Exit (f p) ds)
    (y : (localSuffix F z).cols = paintAll (z.num 0) (f p) Y.cols ++ ds)
    (sF : Strong F) (real : ∃ v : Cut, Y = v.val.val ∧ Y < F) : Cover F z (paintAll (z.num 0) (f p) Y.cols) := by
  obtain ⟨v,rfl,lt⟩ := real
  have std := v.val.property
  have u := (e.link.live l).lt.trans_eq e.new.symm
  have h : R5ZBTMaterial.Frame F z (f p) v.val.val := ⟨u,by rw [y];exact (split_paint u _ ey).1⟩
  intro w m
  have vm := paint_mem _ _ m
  by_cases n : R5Z.Phys.raw v.val.val w = []
  · obtain ⟨C,b⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp vm)
    rw [R5Z.Phys.raw,b,Option.getD_some] at n;subst C
    have d : w.path = [] := by_contra fun t => inside_ne (std_inL std).2.1 b t rfl
    obtain ⟨π,j⟩ := w;change π = [] at d;subst π
    refine ⟨root_rule a e l x h y std (j:=j) b,?_⟩
    exact fun _ _ _ up _ r => bare_bound e.anchor.newcol (h.outer (i:=j) b)
      (zone_bound sF lt u y ey (j:=j) b) up r
  exact internal_all h std vm n

def Prices (R : Layer → Forest → Prop) (F : Forest) :=
  ∀ ⦃w Y⦄, R w Y → ∃ v : Cut, Y = v.val.val ∧ Y < F

theorem cover (ord : Preserves R) (real : Prices R F) (sF : Strong F) (a : Law E) (l : Align R s t f n cs ds)
    (e : Entry R E F c z s t f) (x : (localSuffix E c).cols = cs) (y : (localSuffix F z).cols = ds) :
    Cover F z ds := by
  induction l generalizing c z with
  | nil => exact nil_cover _ _
  | @keep s t f n cs ds es _ k live high tail ir it =>
    have h : Place R E F c z s t f n es := ⟨⟨(Nat.zero_lt_one.trans e.anchor.one.lt),e.link,live,high⟩,e.old,e.new,drop_col x,drop_col y,
      by rw [next_cols x,next_cols y];exact tail⟩
    apply append_cover (cs:=[dst f es]) (ds:=ds)
    · apply single_cover (keep_rule h ord a e k)
      intro i u v
      rw [dst,List.getElem?_map] at v
      obtain ⟨w,r,rfl⟩ := Option.map_eq_some_iff.mp v
      refine ir w (List.mem_of_getElem? r) (e.push a.legal h k (.inr ⟨i,rfl⟩))
        (height_cols (p:=w.1) ?_) (height_cols (p:=f w.1) ?_)
      · rw [Tree.entryAt,h.source,Option.bind_some,src,List.getElem?_map,r];rfl
      rw [Tree.entryAt,h.target,Option.bind_some,dst,List.getElem?_map,r];rfl
    exact it (e.push a.legal h k (.inl rfl)) (next_cols x) (next_cols y)
  | @gap s t f n cs ds p C as bs w live trig put rel ex ey _ it =>
    have x' : (localSuffix E c).cols = (C::as) ++ cs := x
    have y' : (localSuffix F z).cols = paintAll (z.num 0) (f p) ([]::bs) ++ ds := by rw [e.new,y];rfl
    have heads := (ord.ready rel).shape.blocks
    rw [(ord.ready rel).back] at heads
    have hs := put_heads live.lt heads
    rw [put,← e.old] at hs
    have fst : Head E c p := by
      rw [Head,parents,drop_col x];rcases trigger_iff.mp trig with rfl|⟨_,rfl⟩ <;> rfl
    have head := zone_cover (Y:=.node ([]::bs)) a e live fst ey y' sF (real rel)
    obtain ⟨v,eq,_⟩ := real rel
    have std : IsStd (.node ([]::bs)) := eq.symm ▸ v.val.property
    obtain ⟨g,o,b⟩ := e.skip live a.legal (std_inL std) x' hs y' (Nat.succ_pos _) (Nat.succ_pos _) ex ey
    have j := it g o b
    rw [e.new] at head
    have h := append_cover (ds:=ds) head (by rw [paintAll,List.length_map];exact j)
    exact h
end R5ZRaiseNativeBT

import R5ZRaiseImageBTLayer
set_option maxHeartbeats 2300000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRaiseNativeBT (Place Height Bank key_cmp forest_cmp cursor_at suffix_cmp)
open R5ZRenameBTFull (Before cursorAt Trail Ticket Rule Law Head Lead Above Cover past past_num col_mem in_height in_return high_ticket base_step)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r a p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}
open R5ZBTAdmit (spot ren off Present spot_col spot_resolve spot_mem spot_eq first_col first_spot)
open R5ZTreeBT (rem width)
open R5ZRenameBTFull (next_cols past_cols past_slot drop_col)
open R5WReselectReview (Cut)
variable {A d D : Forest} {x : Cut} {b u0 : ColAddr} {C : Column}
variable {ls : List Forest} {l : Layer} {e : Forest}
open R5ZRenameBTFull (height_cols root_table append_cover single_cover nil_cover)

structure Checked (D : Forest) (s : Forward) (n : ℕ) (cs : List Column) : Prop where
  zero : NoZero s
  pos : 0 < s.length
  safe : R5ZZoneBTRun.Safe true s n cs
  good : ∀ l ∈ (R5ZZoneBTRun.read true s n cs).2, R5ZGraftBT.Prepared l ∧ ∀ e ∈ l.kids, e < D

theorem Checked.keep (h : Checked D s n (C::cs)) (g : trigger true C = none) :
    (∀ e ∈ C, 0 < e.1 ∧ Checked D (s ++ [some n]) (n+1) e.2.cols) ∧ Checked D (s ++ [some n]) (n+1) cs := by
  have z := h.good;rw [read_cons,g] at z;dsimp only at z
  cases h.safe with
  | gap e _ _ _ => rw [g] at e; contradiction
  | keep _ a b c =>
    refine ⟨fun e m => ⟨Nat.pos_of_ne_zero (fun j => h.zero (j ▸ a e m)),h.zero.push h.pos,
      by simp,b _ m,?_⟩,h.zero.push h.pos,by simp,c,fun _ k => z _ (List.mem_append_right _ k)⟩
    exact fun _ k => z _ (List.mem_append_left _ (R5ZRaiseDescBT.rowMember m k))

theorem Checked.gap (h : Checked D s n (C::(as ++ cs))) (g : trigger true C = some p) (j : p < s.length)
    (put : putLayer s.length p l = C::as) (bl : R5ZTreeBT.Blocks l) (ex : Exit p cs) :
    0 < p ∧ (R5ZGraftBT.Prepared l ∧ ∀ e ∈ l.kids, e < D) ∧ Checked D (skip s (as.length+1)) n cs := by
  have z := h.good;rw [read_cons,g] at z;dsimp only at z
  have hi := R5ZTreeBT.put_high j bl;rw [put] at hi
  obtain ⟨cut,tail⟩ := split_segment (List.forall_mem_cons.mp hi).2 ex
  rw [cut,tail,← put,readLayer,if_pos rfl,R5ZTreeBT.peel_put j bl,put] at z
  cases h.safe with
  | keep e _ _ _ => rw [g] at e; contradiction
  | gap e v _ s' =>
    obtain rfl := Option.some.inj (e.symm.trans g)
    rw [cut,tail] at s'
    exact ⟨Nat.pos_of_ne_zero (fun j => h.zero (j ▸ v)),z _ (.head _),fun u => h.zero (unskip u),
      by simp [R5ZZoneBTRun.skip],s',fun _ k => z _ (.tail _ k)⟩

variable {book : Book}

theorem cover (ord : Preserves (Charged book)) (a : Law F) (block : DoubleBlock D)
    (root : E.colAt (outer 0) = some []) (head : follow E (outer 1) = (rem 1 D).cols)
    (anchor : E.colAt (outer 1) = some doubleRoot)
    (l : Align (Charged book) s t f n cs ds) (e : Route (Charged book) E F c z s t f)
    (first : c.resolve 0 1 = some (outer 1)) (h : Checked D u m cs) (len : u.length = s.length)
    (x : (localSuffix E c).cols = cs) (y : (localSuffix F z).cols = ds) : Cover E c cs := by
  induction l generalizing c z u m with
  | nil => exact nil_cover _ _
  | @keep s t f n cs ds es g k live high tail ir it =>
    have v : Place (Charged book) E F c z s t f n es := ⟨⟨(Nat.zero_lt_one.trans e.one.lt),e.link,live,high⟩,e.old,e.new,drop_col x,drop_col y,
      by rw [next_cols x,next_cols y];exact tail⟩
    obtain ⟨left,right⟩ := h.keep g
    have gc := And.intro g (show ∀ a ∈ es, 0 < a.1 from fun _ j => (left _ (List.mem_map_of_mem j)).1)
    apply append_cover (cs:=[src es]) (ds:=cs)
    · apply single_cover (left_rule v ord a e root)
      intro i j r
      rw [src,List.getElem?_map] at r
      obtain ⟨w,wr,rfl⟩ := Option.map_eq_some_iff.mp r
      refine ir w (List.mem_of_getElem? wr) (e.push a.legal v k gc (.inr ⟨i,rfl⟩))
        (resolve_after first _) (left _ (List.mem_map_of_mem (List.mem_of_getElem? wr))).2 (by simp [len])
        (height_cols (p:=w.1) ?_) (height_cols (p:=f w.1) ?_)
      · rw [Tree.entryAt,v.source,Option.bind_some,src,List.getElem?_map,wr];rfl
      rw [Tree.entryAt,v.target,Option.bind_some,dst,List.getElem?_map,wr];rfl
    exact it (e.push a.legal v k gc (.inl rfl)) (resolve_after first _) right (by simp [len]) (next_cols x) (next_cols y)
  | @gap s t f n cs ds p C as bs l live trig put rel ex ey _ it =>
    have x' : (localSuffix E c).cols = (C::as) ++ cs := x
    have y' : (localSuffix F z).cols = paintAll (z.num 0) (f p) ([]::bs) ++ ds := by rw [e.new,y];rfl
    have bl := (ord.ready rel).shape.blocks
    rw [(ord.ready rel).back] at bl
    obtain ⟨pos,⟨v,lt⟩,h'⟩ := h.gap trig (by rw [len];exact live.lt) (by rw [len];exact put) bl ex
    have hs := layer_heads v live.lt;rw [put,← e.old] at hs
    have act := e.active a first anchor
    have fst : Head F z (f p) := by rw [Head,parents,drop_col y];rfl
    have ok := layer_cover root head block v lt live pos (live.lt.trans_eq e.old.symm) act
      (fun _ => e.start_piece a act live pos fst (drop_col x) trig) (by rw [e.old,put];exact x') ex
    rw [e.old,put] at ok
    obtain ⟨v,eq,_⟩ := R5ZRaiseNativeBT.price_bound rel
    have std : IsStd (.node ([]::bs)) := eq.symm ▸ v.val.property
    obtain ⟨g,o,b⟩ := e.skip live (std_inL std) x' hs y' (Nat.succ_pos _) (Nat.succ_pos _) ex ey ok
    exact append_cover ok (it g (resolve_after first _) h' (by simp [R5ZZoneBTRun.skip,len]) o b)
end R5ZRaiseImageBT

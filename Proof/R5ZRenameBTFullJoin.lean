import R5ZRenameBTFullCover
set_option maxHeartbeats 2000000
namespace R5ZRenameBTFull
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun R5ZRenameBT
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

theorem zone_cover (a : Law E) (e : Entry R E F c z s t f) (l : Live s p)
    (x : E.colAt c = some (bare p)) (ey : Exit (f p) ds)
    (y : (localSuffix F z).cols = paintAll (z.num 0) (f p) Y.cols ++ ds)
    (std : IsStd Y) : Cover F z (paintAll (z.num 0) (f p) Y.cols) := by
  have u := (e.link.live l).lt.trans_eq e.new.symm
  have h : R5ZBTMaterial.Frame F z (f p) Y := ⟨u,by rw [y];exact (split_paint u _ ey).1⟩
  intro w m
  have v := paint_mem _ _ m
  by_cases n : R5Z.Phys.raw Y w = []
  · obtain ⟨C,b⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp v)
    rw [R5Z.Phys.raw,b,Option.getD_some] at n;subst C
    have d : w.path = [] := by_contra fun t => inside_ne (std_inL std).2.1 b t rfl
    obtain ⟨π,j⟩ := w;change π = [] at d;subst π
    exact root_rule a e l x h y std (j:=j) b
  exact internal h std v n

theorem next_cols {C : Column} (h : (localSuffix E c).cols = C::cs) : follow E c = cs := by
  have t := congrArg (List.drop 1) h
  rw [localSuffix,Tree.cols,List.drop_drop] at t;exact t

theorem height_cols (h : E.entryAt ⟨c,i⟩ = some (p,X)) :
    (localSuffix E (underCol c (down i))).cols = X.cols := by
  rw [Tree.entryAt,Tree.colAt] at h
  obtain ⟨_,t,d⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,x,y⟩ := Option.bind_eq_some_iff.mp t
  change ((E.forestAt (c.path ++ [(c.col,i)])).getD Tree.empty).cols.drop 0 = _
  rw [Tree.forestAt_append,x,Option.bind_some,ker_forestAt_cons,y,Option.bind_some,d];rfl

def Genuine (R : Forest → Forest → Prop) := ∀ ⦃X Y⦄, R X Y → IsStd X ∧ IsStd Y

theorem cover (ord : Preserves R) (real : Genuine R) (a : Law E) (l : Align R s t f n cs ds)
    (e : Entry R E F c z s t f) (x : (localSuffix E c).cols = cs) (y : (localSuffix F z).cols = ds) :
    Cover F z ds := by
  induction l generalizing c z with
  | nil => exact nil_cover _ _
  | @keep s t f n cs ds es _ k live high tail ir it =>
    have h : Place R E F c z s t f n es := ⟨⟨e.link,live,high⟩,e.old,e.new,drop_col x,drop_col y,
      by rw [next_cols x,next_cols y];exact tail⟩
    apply append_cover (cs:=[dst f es]) (ds:=ds)
    · apply single_cover (keep_rule h ord a e)
      intro i u v
      rw [dst,List.getElem?_map] at v
      obtain ⟨w,r,rfl⟩ := Option.map_eq_some_iff.mp v
      refine ir w (List.mem_of_getElem? r) (e.push a.legal h k (.inr ⟨i,rfl⟩))
        (height_cols (p:=w.1) ?_) (height_cols (p:=f w.1) ?_)
      · rw [Tree.entryAt,h.source,Option.bind_some,src,List.getElem?_map,r];rfl
      rw [Tree.entryAt,h.target,Option.bind_some,dst,List.getElem?_map,r];rfl
    exact it (e.push a.legal h k (.inl rfl)) (next_cols x) (next_cols y)
  | @gap s t f n cs ds p as bs live rel ex ey _ it =>
    have x' : (localSuffix E c).cols = paintAll (c.num 0) p ([]::as) ++ cs := by rw [e.old,x];rfl
    have y' : (localSuffix F z).cols = paintAll (z.num 0) (f p) ([]::bs) ++ ds := by rw [e.new,y];rfl
    obtain ⟨v,w⟩ := real rel
    have head := zone_cover (Y:=.node ([]::bs)) a e live (drop_col x) ey y' w
    obtain ⟨g,o,b⟩ := e.skip live (std_inL v) (std_inL w) x' y' (Nat.succ_pos _) (Nat.succ_pos _) ex ey
    have j := it g o b
    rw [e.new] at head
    have h := append_cover (ds:=ds) head (by rw [paintAll,List.length_map];exact j)
    exact h
end R5ZRenameBTFull

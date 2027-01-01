import R5ZRenameBTActual

/-! 首双裸和外层实头形状在换名下保持。 -/
set_option maxHeartbeats 1800000
namespace R5ZRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial R5ZZoneBTRun

variable {R : Forest → Forest → Prop} {s t : Forward} {f : ℕ → ℕ} {n : ℕ}
  {cs ds : List Column} {vs : List Forest} {c : Column} {z : Back}





def Tall (cs : List Column) := bare 1 ∉ cs ∧ R5ZZoneBTRun.pair 1 ∉ cs

theorem fixed_slot {k : ℕ} {p : ℕ} {x y : Forest} (w : Link s t f) (l : Live s k)
    (e : f k = k) (r : Live s p) (m : Same (extend s t f) x.cols y.cols) :
    (p,x) = (k,Tree.empty) ↔ (f p,y) = (k,Tree.empty) := by
  have a := (live_cmp w r l).eq
  rw [e] at a
  cases x; cases y
  simp only [Prod.mk.injEq,Tree.empty,Tree.node.injEq,a]
  exact and_congr Iff.rfl m.empty.symm

theorem literal {es : Slots} (w : Link s t f) (l : ∀ e ∈ es, Live s e.1)
    (i : ∀ e ∈ es, Same (extend s t f) e.2.1.cols e.2.2.cols)
    (ks : List ℕ) (fix : ∀ k ∈ ks, Live s k ∧ f k = k) :
    src es = ks.map (fun k => (k,Tree.empty)) ↔ dst f es = ks.map (fun k => (k,Tree.empty)) := by
  induction es generalizing ks with
  | nil => cases ks <;> simp [src,dst]
  | cons e es ih =>
    cases ks with
    | nil => simp [src,dst]
    | cons k ks =>
      have j := fix k (.head _)
      exact (List.cons.injEq ..).to_iff.trans ((and_congr (fixed_slot w j.1 j.2 (l _ (.head _))
        (i _ (.head _))) (ih (fun _ b => l _ (.tail _ b)) (fun _ b => i _ (.tail _ b)) ks
          (fun _ b => fix _ (.tail _ b)))).trans (List.cons.injEq ..).to_iff.symm)

def Outer (b : Prop) (c : Column) := stays 1 c = true ∧ (b → c ≠ bare 1 ∧ c ≠ R5ZZoneBTRun.pair 1)

theorem outer_ok {b : Prop} (g : Align R s t f n cs ds) (w : Link s t f)
    (fix : ∀ k ≤ 1, Live s k ∧ f k = k) (a : ∀ c ∈ cs, Outer b c) : ∀ c ∈ ds, Outer b c := by
  induction g with
  | nil => simp
  | @keep s t f n cs ds es h k l j _ _ it =>
    have v := (List.forall_mem_cons.mp a).1
    rw [List.forall_mem_cons]
    refine ⟨⟨?_,?_⟩,it (w.push _) (fun k m => ⟨(fix k m).1.append _,by rw [extend,if_pos (fix k m).1.lt,(fix k m).2]⟩)
      (List.forall_mem_cons.mp a).2⟩
    · cases es with
      | nil => exact v.1
      | cons e es =>
        have z : 1 ≤ e.1 := of_decide_eq_true v.1
        have o := (fix 0 (by decide))
        exact decide_eq_true (show 1 ≤ f e.1 from o.2.symm.trans_lt (w.lt _ _ o.1 (l _ (.head _)) z))
    intro m
    refine ⟨fun eq => ?_,fun eq => ?_⟩
    · rw [eq] at k;contradiction
    exact (v.2 m).2 ((literal w l (fun _ m => (j _ m).same) [1,0]
      (by intro k u;apply fix;simp at u;omega)).mpr eq)
  | @gap s t f n cs ds p xs ys l _ _ _ _ it =>
    rw [List.forall_mem_cons,List.forall_mem_append] at a ⊢
    have pos : 1 ≤ p := of_decide_eq_true a.1.1
    have z := fix 0 (by decide)
    have lt : 0 < f p := z.2.symm.trans_lt (w.lt _ _ z.1 l pos)
    have high (m : b) : 1 < f p := by
      have y := fix 1 le_rfl
      have ne : 1 ≠ p := fun e => (a.1.2 m).1 (by rw [e])
      exact y.2.symm.trans_lt (w.lt _ _ y.1 l (pos.lt_of_ne ne))
    refine ⟨⟨decide_eq_true lt,fun m => ⟨fun e => (high m).ne' (congrArg (fun c => c.head!.1) e),by simp [bare,R5ZZoneBTRun.pair,lowRoot]⟩⟩,
      ?_,it (w.skip _ _) (fun k r => ⟨(fix k r).1.append _,(fix k r).2⟩) a.2.2⟩
    intro c e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp e
    have h := paint_high (w.live l).lt u
    generalize paint _ _ _ = c at h ⊢
    cases c with
    | nil => contradiction
    | cons x c =>
      have k : f p ≤ x.1 := of_decide_eq_true h
      refine ⟨decide_eq_true (lt.trans_le k),fun m => ?_⟩
      have j := (high m).trans_le k
      exact ⟨fun e => j.ne' (congrArg Prod.fst (List.cons.inj e).1),
        fun e => j.ne' (congrArg Prod.fst (List.cons.inj e).1)⟩

theorem shape {x y : Forest} {S : List Forest} {g : Map} (r : Result S g x y) (u : DoubleBlock x) :
    DoubleBlock y ∧ (Tall x.cols.tail → Tall y.cols.tail) := by
  obtain ⟨xs,e⟩ := u.start
  have h := r.aligned
  have ax : ∀ c ∈ xs, Outer (Tall xs) c := by
    intro c m
    refine ⟨u.2 c (by rw [e];exact m),fun a => ⟨fun z => a.1 (z ▸ m),fun z => a.2 (z ▸ m)⟩⟩
  unfold DoubleBlock isDouble
  rw [e]
  generalize x.cols = us at h e
  generalize y.cols = ys at h ⊢
  cases h with
  | nil => contradiction
  | gap => simp [bare,doubleRoot,lowRoot] at e
  | keep es _ _ l j t =>
    obtain ⟨k,rfl⟩ := List.cons.inj e
    have d : dst id es = doubleRoot := (literal root_link l (fun _ m => (j _ m).same) [0,0]
      (by intro a m;simp at m;subst a;exact ⟨⟨0,rfl⟩,rfl⟩)).mp k
    have w := outer_ok t (root_link.push 1) (by
      intro i m;rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact ⟨⟨0,rfl⟩,rfl⟩
      exact ⟨⟨1,rfl⟩,rfl⟩) ax
    rw [d,List.tail_cons,List.tail_cons]
    exact ⟨⟨by simp,fun _ m => (w _ m).1⟩,fun a =>
      ⟨fun m => ((w _ m).2 a).1 rfl,fun m => ((w _ m).2 a).2 rfl⟩⟩

end R5ZRenameBT

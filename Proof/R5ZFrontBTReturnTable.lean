import R5ZFrontBTReturnPacket
import R5ZFrontBTReturnNames

/-! 由实付表的逐列装配给来源。只对写入的偶头检查实片，调用的存在从计算提取。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
open R5ZStableProtectBT (Deflate CanLow LowPost Seed VisitCheck low_post_unique low_pre_unique low_round root_low)
open R5ZStableBT (decodeHead)
open R5ZSupportBT (removeBase remove_shift word_remove shrink)
open R5ZFrontBTGate (Provisional)
open R5ZTipStruct (Grade fresh)
open R5ZTipDepth (Machine)
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open Weak (Word)
variable {R S T : Stack} {z p u : ℕ} {F G H D J X Y f : Forest} {c : Column}

open R5Z.HistRun (execute finalBody Patch)
open R5ZStableProtectBT (Pre ReadGuard Visits)
open R5ZStableCrownBT (UndoRoot)

def Prepared (H J : Forest) := ∃ (D K : Forest) (L : List Patch),
  Seed [] [] D ∧ VisitCheck [] [] D ∧ CanLow 0 [[]] D.cols ∧ LowPost [] ([]::D.cols) J.cols ∧
  execute [] [] D = some L ∧ Pre ReadGuard [[]] (finalBody 0 D L).cols K.cols ∧
  UndoRoot (forest ([]::K.cols)) (decodeHead H)

theorem Prepared.of_deflate (h : Deflate J (decodeHead H)) (s : Seed [] [] D)
    (v : VisitCheck [] [] D) (t : CanLow 0 [[]] D.cols) (j : LowPost [] ([]::D.cols) J.cols) :
    Prepared H J := by
  obtain ⟨F,K,L,pre,e,g,_,r⟩ := h
  obtain ⟨_,⟨fw,bw⟩,_⟩ := low_round (root_low t) le_rfl
  obtain rfl := low_post_unique fw j
  have fd : F = D := HistRun.cols_inj (List.cons.inj (low_pre_unique pre ((bw _).mpr rfl))).2
  subst F
  exact ⟨D,K,L,s,v,t,j,e,g,r⟩

theorem seed_body (s : Seed [] [] D) : PhysBT.body 0 D.cols = D := by
    have a := R5ZStableManyBT.root_all s.start.entry.fit.1
    have y : stays 0 = PhysBT.below 0 := by
      funext b;cases b with
      | nil => rfl
      | cons b _ => cases b;rfl
    change forest (D.cols.takeWhile (stays 0)) = D at a
    rw [y] at a;exact a

theorem Prepared.contains (h : Prepared H J) (p : Provisional H) : Contains 1 (tail (decodeHead H)) (tail J) := by
  obtain ⟨D,_,_,s,v,t,j,e,g,r⟩ := h
  have a := low_root t j
  rw [HistRun.unpack] at a
  exact (guarded_from p s (seed_body s) v e g r).trans a

/-- 真实行末在第一外父落笔时，允许其后的物理余段任意延长。 -/
inductive Portion (z : ℕ) (X : Forest) : Stack → Prop where
  | put {R S : Stack} : Before (forest R) (shift 0 z X) → cutBody z (forest S) = Tree.empty →
      Portion z X (R ++ S)
  | exit {P S : List Atom} {a b : Atom} {p : ℕ} {R : Stack} : p < z → R5Z.BT.parent a = ↑p →
      GAtom.map (·-z) a = GAtom.map (·-z) b → P ++ [b] <+: gword (shift 0 z X) →
      gword (forest R) = P ++ a::S → Portion z X R

theorem Portion.before (h : Portion z X R) : Before (cutBody z (forest R)) X := by
  cases h with
  | put p e =>
    rw [cut_low e]
    have u := p.cut z
    rw [cutBody,cutBody,remove_shift] at u
    exact u.trans (top_before _)
  | @exit P S a b p R l k e g t =>
    refine (top_before _).trans ?_
    rw [Before,word_remove,t,saturated l k]
    have m := (List.IsPrefix.map (GAtom.map (·-z)) g)
    rw [List.map_append,List.map_singleton,←e,←gword_map,shift,treeMap_map] at m
    have d : (fun i => i-z) ∘ shiftVal 0 z = id := by ext i;simp [shiftVal]
    rw [d,treeMap_id] at m
    apply List.IsPrefix.trans _ m
    rw [←List.map_singleton,←List.map_append]
    exact (List.take_prefix _ _).map _

/-- 一枚实头的实际出口。退冠读物本身，或在首个高叶片改写成末双裸。 -/
def Source (H f X : Forest) := ∃ Y, Reading H f Y ∧ (X = Y ∨ Switch H 1 X.cols Y.cols)


/-- 实付表的逐列条件。从价和低片递入时保持同一个输出森林。 -/
inductive Layout (H : Forest) (b : R5ZTipStruct.Codec Forest) (m : ℕ) (ts : List TreeB) : ℕ → Stack → Prop where
  | nil {z : ℕ} : Layout H b m ts z []
  | row {z : ℕ} {c : Column} {R : Stack} : (∀ i j, c ≠ duo i j) →
      (∀ e ∈ c, Layout H b m ts (z+1) e.2.cols) → Layout H b m ts (z+1) R → Layout H b m ts z (c::R)
  | stop {z u p : ℕ} {R : Stack} : (∀ c T, R = c::T → below z c = false) →
      Layout H b m ts (z+1) R → Layout H b m ts z (duo u p::R)
  | even {z u p : ℕ} {R : Stack} {k : Grade} {d : Forest} {w : List Pack} :
      Occurs (.even k d w) ts → (∀ f ns, R5ZZoneBTRun.RealHead f → b.expandTip m k f ns = some (d,w) →
        ∃ Y, Source H f Y ∧ Portion z Y R) →
      Layout H b m ts (z+1) R → Layout H b m ts z (duo u p::R)

variable {b : R5ZTipStruct.Codec Forest} {m : ℕ} {ts : List TreeB}

theorem Layout.pad {Y : Column} (a : R5ZStableCrownBT.Pad u c p Y)
    (f : ∀ e ∈ Y, Layout H b m ts (z+1) e.2.cols) (r : Layout H b m ts (z+1) R) :
    Layout H b m ts z (c::R) := by
  refine .row (pad_ne a) ?_ r
  rintro ⟨i,F⟩ g
  by_cases h : F = Tree.empty
  · subst F;exact .nil
  exact f _ (pad_mem a g h)

theorem Layout.flat (g : FlatFee z F) (v : 0 < z) : Layout H b m ts z F.cols := by
  obtain ⟨n,S,y,rfl⟩ := g
  suffices ∀ n i, z ≤ i → Layout H b m ts i (List.replicate n (duo (z-1) (z-1)) ++ S) from this n _ le_rfl
  intro n i l
  induction n generalizing i with
  | zero =>
    rcases y with rfl|rfl
    · exact .nil
    exact .row (by simp [R5Z.HistStart.Bare.bar,List.replicate_succ,duo]) (by
      intro e g;obtain rfl := List.mem_singleton.mp g;exact .nil) .nil
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    refine .stop ?_ (ih _ (by omega))
    intro c T e
    cases n with
    | zero =>
      rcases y with rfl|rfl
      · contradiction
      obtain ⟨rfl,_⟩ := List.cons.inj e
      change decide (i ≤ z-1) = false;simp;omega
    | succ n =>
      rw [List.replicate_succ,List.cons_append] at e
      obtain ⟨rfl,_⟩ := List.cons.inj e
      change decide (i ≤ z-1) = false;simp;omega

theorem Layout.rows {D : ℕ → Forest → Prop} (h : PaidRows D z R)
    (fees : ∀ i F, z < i → D i F → Layout H b m ts i F.cols) : Layout H b m ts z R := by
  induction R generalizing z with
  | nil => exact .nil
  | cons c R ih =>
    obtain ⟨n,d⟩ := h [] c R rfl
    refine .row n ?_ (ih ?_ (fun _ _ a => fees _ _ (by omega)))
    · rintro ⟨q,F⟩ w
      by_cases v : F = Tree.empty
      · subst F;exact .nil
      exact fees _ _ (Nat.lt_succ_self _) (d q F w v)
    intro P a S e
    rw [show z+1+P.length = z+(c::P).length by simp;omega]
    exact h (c::P) a S (by rw [e];rfl)

theorem Layout.locate (h : Layout H b m ts z R) (v : At z (forest R) X) (ne : X ≠ Tree.empty) :
    ∃ k d w, Occurs (.even k d w) ts ∧ ∀ f ns, R5ZZoneBTRun.RealHead f →
      b.expandTip m k f ns = some (d,w) → ∃ Y, Source H f Y ∧ Before X Y := by
  induction h with
  | nil => exact (no_empty v).elim
  | row n _ _ ih it =>
    rcases at_cons.mp v with ⟨u,p,e,_⟩|⟨q,F,i,w⟩|a
    · exact (n u p e).elim
    · exact ih (q,F) i (by rw [show (q,F).2 = F from rfl,HistRun.unpack];exact w)
    exact it a
  | stop a _ ih =>
    rcases at_cons.mp v with ⟨_,_,_,rfl⟩|⟨_,F,m,w⟩|t
    · exact (ne (remove_exit a)).elim
    · simp [duo] at m;rcases m with m|m <;> rw [m.2] at w <;> exact (no_empty w).elim
    exact ih t
  | even a k _ ih =>
    rcases at_cons.mp v with ⟨_,_,_,rfl⟩|⟨_,F,m,w⟩|t
    · refine ⟨_,_,_,a,?_⟩
      intro f ns r e
      obtain ⟨_,s,u⟩ := k _ _ r e
      exact ⟨_,s,u.before⟩
    · simp [duo] at m;rcases m with m|m <;> rw [m.2] at w <;> exact (no_empty w).elim
    exact ih t

/-- 从根实际原料生成三遍及唯一实付表。核对最高逆遍后即可应用出口传递。 -/
theorem prepare (s : Seed [] [] D) (v : VisitCheck [] [] D) (t : CanLow 0 [[]] D.cols) :
    ∃! L, execute [] [] D = some L ∧ (Visits (finalBody 0 D L).cols →
      ∃! K : Forest, Pre ReadGuard [[]] (finalBody 0 D L).cols K.cols ∧
        ∃! J : Forest, LowPost [] ([]::D.cols) J.cols ∧ ∀ H,
          UndoRoot (forest ([]::K.cols)) (decodeHead H) → Prepared H J) := by
  obtain ⟨L,⟨e,_,_,_,k⟩,_⟩ := R5ZStableProtectBT.three (seed_body s) s v t
  refine ⟨L,⟨e,?_⟩,fun _ h => Option.some.inj (h.1.symm.trans e)⟩
  intro visits
  obtain ⟨K,⟨g,_,J,⟨j,_⟩,_⟩,_⟩ := k visits
  refine ⟨K,⟨g,J,⟨j,fun H r => ⟨D,K,L,s,v,t,j,e,g,r⟩⟩,?_⟩,?_⟩
  · exact fun _ a => HistRun.cols_inj (low_post_unique a.1 j)
  exact fun _ a => HistRun.cols_inj (R5ZStableProtectBT.pre_unique (r:=ReadGuard)
    R5ZStableProtectBT.read_single a.1 g)
end R5ZFrontBTReturn

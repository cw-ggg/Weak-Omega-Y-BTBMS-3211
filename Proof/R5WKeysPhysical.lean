import R5WKeysLive
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WKeys
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B]
open R5WChart (Event Scan)
variable {K : Type} [LinearOrder K] {n : ℕ} {P : R5WChart.Source H n X}
  {D : Five H (n+2)} {L : Scan P D} {C : Events V (Event P)} {S : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {adm : Admissible H u}
  {k : Keys V K} {p : Parts H A B} {x y : Old V} {i j : Num V}
open R5WHistory (Parent)
variable {m : ℕ} {D₀ : R5WCode.Decoder m} {g : U} {z : Num V}
open R5WTerminal (Has prior readLive rooted)
open R5WHistory (Prior Listed Attached once Simple Correct)
variable {R} {f y₀ : Old V} {w p₀ q : Num V} {d : Num V → Num V}
  (a : Matches R names adm L k S) (h : R5WFreeze.Physical R L) (run : S.run g)
  (src : Source R D₀ d) (pool : ∀ i, R5WBlocks.member H R d (u i))
open R5WBlocks (Walk node number_fn induction_num Occurs)
open R5KProgram OneY.PairPTO.ACA.Geo
variable {T : BitTest (good m)}

theorem walk_at {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (M : RawModel W)
    {v e l : N} (ok : Audit M D₀ T v) (walk : Walk M v e l) :
    R5WInternal.At M T v (level M e l) (M.left (node M e l)) := by
  have b : Fn M.M (level M e) := by
    unfold level
    rw [M.p]
    exact (number_fn M levels_pr).comp ((M.M.K e).pair M.M.idFn)
  have c : Fn M.M (fun k => M.left (node M e k)) := by
    unfold node
    simp only [M.get,M.fl]
    exact (show Fn M.M M.M.left from M.M.left_fn).comp ((M.M.K _).idx M.M.idFn)
  suffices ∀ i, i ≤ l → R5WInternal.At M T v (level M e i) (M.left (node M e i)) from this _ le_rfl
  apply induction_num M ((M.M.idFn.le (M.M.K l)).imp (at_bin M T v b c))
  · intro _;rw [level_zero,walk.1];exact ok.2.1
  intro i ih h
  have lt := (R5WBlocks.next M).mp h
  obtain ⟨a,b,e⟩ := walk.2 _ lt
  rw [level_step,e]
  have p := ih lt.le
  exact (ok.2.2 _ p.1 _ p.2.1 p _ a _ b).1.2.2.2.2.2

theorem pool_at {v e : Num V} (ok : Audit R D₀ T v) (hit : R.left e = v) (occ : Occurs R e) :
    R5WInternal.At R T v (R5WBranches.base R e) (word R e) := by
  obtain ⟨t,rfl⟩ : ∃ t, e = R.pair v t := ⟨_,by rw [← hit,R.pair_unpair]⟩
  simp only [R5WBlocks.Occurs,R.left_pair,R.right_pair] at occ
  rcases occ with c|⟨v',h⟩
  · simp only [R5WBranches.base,word,layer,R5WPool.bottom,loc_top R c.1,site,R.left_pair,R.right_pair];exact ok.2.1
  have eq : t = R.pair v (R.pair (R.left (R.right t))
      (R.pair (R.left (R.right (R.right t))) (R.right (R.right (R.right t))))) := by
    rw [R.pair_unpair,R.pair_unpair,← v',R.pair_unpair]
  generalize R.left (R.right t) = n at eq
  generalize R.left (R.right (R.right t)) = u at eq
  generalize R.right (R.right (R.right t)) = i at eq
  subst t
  simp only [R5WBlocks.Interior,R.left_pair,R.right_pair] at h
  have le := (ok.1 v le_rfl).1.1
  simp only [R5WBranches.base,word,layer,R5WPool.bottom,loc_inner R le,site,R.left_pair,R.right_pair]
  exact walk_at R ok h.2.1

variable (cert : Certified D₀ T)
include a h run src pool cert

theorem physical_at (mem : Live S g x) (load : Load R H x z f) :
    ∃ j, R5WInternal.At R T (d j) (R5WBranches.base R z) (word R z) := by
  obtain ⟨c,r,reg,p,q,st,child⟩ := readLive a h mem
  have eq : q = z := by
    rcases child with ⟨_,_,rfl⟩|⟨_,_,l,rfl⟩
    · exact (Load.unique R (zero_load R st) load).1
    exact (Load.unique R (push_load R l st) load).1
  subst q
  have prev : ∃ y i, u i = numeral H y ∧ R5WChanges.same R y p := by
    rcases child with ⟨rfl,rfl,_⟩|⟨pos,t,sl,_⟩
    · obtain ⟨_,i,e⟩ := reg.1.resolve_right fun n => lt_irrefl _ n.1
      exact ⟨_,i,e,rfl,rfl⟩
    obtain ⟨i,y,e,w⟩ := R5WTerminal.anchor a h run src pool ((origin R names adm).chosen S run pos reg).1 sl
    exact ⟨y,i,e,R5WTerminal.anchor_same w (rooted src pool e).2⟩
  obtain ⟨y,i,e,w⟩ := prev
  obtain ⟨⟨j,t,o⟩,_⟩ := rooted src pool e
  have v := pool_at (cert R _ (src.marked j).1) t o
  rw [w.1,w.2,(same_step st).1,(same_step st).2] at v
  exact ⟨_,v⟩

theorem physical_row (mem : Live S g x) (load : Load R H x z f) :
    ∃ j, R5WInternal.Row R D₀ T (d j) (phys R z) (head R z) := by
  obtain ⟨j,t⟩ := physical_at a h run src pool cert mem load
  exact ⟨j,(cert R _ (src.marked j).1).2.2 _ t.1 _ t.2.1 t _ (layer_of a h run src pool mem load).1⟩

theorem row (mem : Live S g x) (load : Load R H x z f) : Row R D₀ H x z := by
  obtain ⟨_,w⟩ := physical_row a h run src pool cert mem load
  have l (i) (e : R.S i < len R (head R z)) :=
    (w i (((R5WBlocks.lt_next R).mpr le_rfl).trans e)).2 e
  refine ⟨fun _ => live_logged a h run src pool mem load,fun i _ e => le_of_not_gt ?_,fun i _ e eq v => ?_⟩
  · exact fun t => l i e (.inl t)
  exact l i e (.inr ⟨eq.symm,v⟩)

theorem valid_live (bound : ∀ x, L.len x ≤ lengthAt R H x)
    (read : ∀ x, Live S g x → R5WPrices.Reads R D₀ (head R (address R H x)) (p.height x) (lengthAt R H x)) :
    Valid R L p (S.actual (view V g)) := by
  apply valid a h run bound (D₀ := D₀)
  intro x mem z f load
  have t := read x mem
  rw [lengthAt,address_eq R load] at t
  exact ⟨row a h run src pool cert mem load,t⟩
end
end R5WKeys

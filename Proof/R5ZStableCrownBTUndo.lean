import R5ZStableCrownBTBound
set_option maxHeartbeats 1800000
namespace R5ZStableCrownBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5ZStableInflate
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d D W V J H K : Forest} {s : List Key} {R P T B : Stack} {a c l : Column} {z p q x : ℕ}
open R5ZStableBT (decodeHead stable decode_std)

/-- 在收到的根后从头取高、核冠、再取高并上取。复算相同才切除整棵。 -/
def UndoShift (s : List Key) (J D : Forest) : Prop :=
  top 0 s J.cols = [] ∧
  if J.cols.head? = some (headColumn 0 1 [] s) then
    let T := J.cols.tail
    let G := project 0 (forest (top 1 s T))
    if G = Tree.empty then D = J else ∃ V W,
      Drops 0 s 2 (shift 0 1 G) V ∧
      (if V = PhysBT.body 1 T then
         T = V.cols ++ (shift 1 (V.cols.length+1) W).cols
       else W = J) ∧
      D = forest (G.cols ++ (shift 1 G.cols.length W).cols)
  else D = J

def UndoRoot (E F : Forest) : Prop :=
  E.cols.head? = some [] ∧ mark (priceRow 0 []) = none ∧
  match pureTop 0 [] (forest E.cols.tail) with
  | none => F = E
  | some s => ∃ D, UndoShift s (forest E.cols.tail) D ∧ F = forest ([]::D.cols)

theorem undo_single (r : UndoShift s J D) (t : UndoShift s J W) : D = W := by
  have a := r.2
  have b := t.2
  by_cases hit : J.cols.head? = some (headColumn 0 1 [] s) <;> simp only [hit,↓reduceIte] at a b
  ·
    by_cases zero : project 0 (forest (top 1 s J.cols.tail)) = Tree.empty <;> simp only [zero,↓reduceIte] at a b
    · exact a.trans b.symm
    obtain ⟨V,Y,d,l,rfl⟩ := a
    obtain ⟨V',Z,d',m,rfl⟩ := b
    obtain rfl := (drop_unique _ _ _ _).unique d d'
    by_cases cut : V = PhysBT.body 1 J.cols.tail <;> simp only [cut,↓reduceIte] at l m
    · rw [shift_inj _ _ (cols_inj (List.append_cancel_left (l.symm.trans m)))]
    rw [l,m]
  exact a.trans b.symm

theorem undo_unique (r : UndoRoot J D) (t : UndoRoot J W) : D = W := by
  have a := r.2.2
  have b := t.2.2
  cases gate : pureTop 0 [] (forest J.cols.tail) <;> rw [gate] at a b
  · exact a.trans b.symm
  obtain ⟨_,g,rfl⟩ := a
  obtain ⟨_,l,rfl⟩ := b
  rw [undo_single g l]

theorem crown_line (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (gate : pureTop 0 [] (forest (decodeHead d).cols.tail) = some s) :
    Line 1 (headColumn 0 1 [] s) ∧
    ∀ T, pureTop 0 [] (forest (headColumn 0 1 [] s :: T)) = some s := by
  have k := root_key u h f gate
  obtain ⟨c,T,e,_,data⟩ := first_gate u h f
  rcases data with ⟨_,off⟩|⟨Y,U,rfl,y,eq,_⟩
  · rw [off] at gate;contradiction
  rw [eq] at gate
  split at gate
  · rename_i pos
    obtain rfl := Option.some.inj gate
    have hd : headColumn 0 1 [] [relKey 1 Y] = [(0,Y)] := by
      apply (price_eq 1 _ _).mp
      exact congrArg tokens (root_price k [])
    have z := original_fit u h f
    rw [e] at z
    have m := (fit_cons.mp z).1
    rw [hd]
    have n : Noninc (tokens (priceRow 1 [(0,Y)])) := List.pairwise_singleton _ _
    refine ⟨⟨by simp,fun v g => m.ear v (by simp [List.mem_singleton.mp g]),n,
      fun v g => m.inner v (by simp [List.mem_singleton.mp g])⟩,?_⟩
    intro T
    rw [pure_first n y T,if_pos pos]
  contradiction

theorem body_end (sc : Scanned 1 s P) (f : Fit 1 W) (n : ℕ) :
    PhysBT.body 1 (P ++ (shift 1 n W).cols) = forest P ∧
    top 1 s (P ++ (shift 1 n W).cols) = P := by
  have g : PhysBT.body 1 (P ++ (shift 1 n W).cols) = forest P := by
    rw [PhysBT.body,List.takeWhile_append_of_pos (high_below sc),PhysBT.shift_cols]
    cases W with
    | node R =>
      cases R with
      | nil => simp [Tree.cols]
      | cons a T =>
        have y := (fit_cons.mp f).1
        obtain ⟨v,b,rfl⟩ := List.exists_cons_of_ne_nil y.live
        have e : v.1 < 1 := y.ear _ List.mem_cons_self
        simp [Tree.cols,move,mapCol_eq_map,PhysBT.below,shiftVal,show ¬1 ≤ v.1 by omega]
  let R := P ++ (shift 1 n W).cols
  have y := high_prefix 1 s R
  rw [show PhysBT.body 1 R = forest P from g] at y
  exact ⟨g,(List.prefix_iff_eq_take.mp y).trans
    (List.take_of_length_le (high_part sc (List.prefix_append _ _)).length_le)⟩

theorem stop_root (k : KeyOK 0 s) (T : Stack) : top 0 s (headColumn 0 1 [] s :: T) = [] :=
  (splitGate (P:=[]) (R:=T) (by simp [Scanned]) (root_low k [])).1.symm

theorem idle_undo (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (gate : pureTop 0 [] (forest (decodeHead d).cols.tail) = some s)
    (e : top 0 s (decodeHead d).cols.tail = []) :
    UndoShift s (forest (decodeHead d).cols.tail) (forest (decodeHead d).cols.tail) := by
  refine ⟨e,?_⟩
  split
  · rename_i hit
    obtain ⟨T,t⟩ := List.head?_eq_some_iff.mp hit
    have y := crown_upper u h f (root_key u h f gate) (P:=[]) (R:=T) t
    have r := (project_le 0 _ (forest [])).mpr y
    have off : project 0 (forest (top 1 s T)) = Tree.empty := le_antisymm r (empty_le_D3 _)
    dsimp only
    rw [t,List.tail_cons,if_pos off]
  rfl

theorem insert_undo (k : KeyOK 0 s) (fit : Fit 1 W) (sc : Scanned 1 s V.cols)
    (drop : Drops 0 s 2 (shift 0 1 (forest P)) V) (ne : P ≠ [])
    (lay : D.cols = P ++ (shift 1 P.length W).cols)
    (eq : J.cols = headColumn 0 1 [] s :: (V.cols ++ (shift 1 (V.cols.length+1) W).cols)) :
    UndoShift s J D := by
  obtain ⟨b,t⟩ := body_end sc fit (V.cols.length+1)
  rw [unpack] at b
  refine ⟨by rw [eq,stop_root k],?_⟩
  dsimp only
  rw [eq,List.head?_cons,if_pos rfl,List.tail_cons,t,unpack,drop.landing.cancel,
    if_neg (show forest P ≠ Tree.empty from fun g => ne (Tree.node.inj g))]
  exact ⟨V,W,drop,by rw [if_pos b.symm],cols_inj lay⟩

theorem shift_back (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (gate : pureTop 0 [] (forest (decodeHead d).cols.tail) = some s)
    (step : RootShift s (forest (decodeHead d).cols.tail) J) :
    pureTop 0 [] J = some s ∧ UndoShift s J (forest (decodeHead d).cols.tail) ∧ Fit 1 J := by
  have k := root_key u h f gate
  have fit := original_fit u h f
  obtain ⟨line,again⟩ := crown_line u h f gate
  simp only [RootShift,show (forest (decodeHead d).cols.tail).cols = (decodeHead d).cols.tail from rfl] at step
  split at step
  · rename_i e; subst J;exact ⟨gate,idle_undo u h f gate e,fit⟩
  rename_i ne
  obtain ⟨W,V,w,drop,v⟩ := step
  let P := top 0 s (decodeHead d).cols.tail
  have lay : (decodeHead d).cols.tail = P ++ (shift 1 P.length W).cols := by
    rw [w];exact (divide _ _ _).symm
  obtain ⟨pre,tail⟩ := suffix_fit (D:=forest (decodeHead d).cols.tail) fit lay
  rcases v with ⟨sup,rfl⟩|⟨_,rfl⟩
  · obtain ⟨T,t,lt,_,_,pr⟩ := suppressed_read u h f k rfl lay drop sup
    refine ⟨by rw [← unpack J,t];exact again _,⟨by rw [t,stop_root k],?_⟩,tail⟩
    dsimp only
    rw [t,List.head?_cons,if_pos rfl,List.tail_cons,pr,
      if_neg (show forest P ≠ Tree.empty from fun g => ne (Tree.node.inj g))]
    exact ⟨V,J,drop,by rw [if_neg lt.ne],congrArg forest lay⟩
  obtain ⟨vfit,sc⟩ := trial k pre (scanned _ _ _) drop
  refine ⟨again _,insert_undo k tail sc drop ne lay rfl,fit_append.mpr ⟨fit_cons.mpr ⟨line,?_⟩,?_⟩⟩
  · rw [unpack];exact vfit
  rw [unpack];exact (fit_shift le_rfl).mpr tail

theorem root_back (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (step : RootTop (decodeHead d) J) :
    UndoRoot J (decodeHead d) ∧ Fit 1 (forest J.cols.tail) := by
  have act := step.2.2
  cases gate : pureTop 0 [] (forest (decodeHead d).cols.tail) with
  | none =>
    rw [gate] at act
    change J = _ at act
    subst J
    exact ⟨⟨rfl,rfl,by rw [gate]⟩,original_fit u h f⟩
  | some s =>
    rw [gate] at act
    obtain ⟨G,g,rfl⟩ := act
    obtain ⟨a,b,c⟩ := shift_back u h f gate g
    refine ⟨⟨rfl,rfl,?_⟩,by change Fit 1 (forest G.cols);rw [unpack];exact c⟩
    rw [show (forest ([] :: G.cols)).cols.tail = G.cols from rfl,unpack,a]
    exact ⟨_,b,rfl⟩

theorem roundtrip (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d) :
    ∃! J, RootTop (decodeHead d) J ∧ Fit 1 (forest J.cols.tail) ∧
      ∀ E, UndoRoot J E ↔ E = decodeHead d := by
  obtain ⟨J,g,y⟩ := first_apply u h f
  obtain ⟨r,n⟩ := root_back u h f g
  exact ⟨J,⟨g,n,fun _ => ⟨fun t => undo_unique t r,by rintro rfl;exact r⟩⟩,fun _ t => y _ t.1⟩
end R5ZStableCrownBT

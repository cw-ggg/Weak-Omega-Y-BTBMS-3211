import R5ZHistEntrySource
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare
variable {m : ℕ} {L : List Patch}

/-- §5.3 的两支。若保护有改动，这里只收原低段为空的一支，允许任意长的保留段。 -/
def Put (A : Stack) (b : Column) (s : List Key) (D F : Forest) : Prop :=
  Allowed A.length b D s ∧ ∃ g : Port, g.x=A.length ∧ g.s=s ∧
    ((F = D ∧ Protected g (A ++ [b]) (forest (top A.length s D.cols)) (forest (top A.length s D.cols))) ∨
     (top A.length s D.cols = D.cols ∧ ∃ P V, forest P < D ∧ Protected g (A ++ [b]) D (forest P) ∧
       Introduce A b s D V ∧ F = forest (P ++ History.crown A.length b s P :: (shift (A.length+1) P.length V).cols)))

def Down (A : Stack) (b : Column) (D : Forest) (M : Menu) (F : Forest) : Prop :=
  M.foldr (fun s (h : Forest → Prop) Y => ∃ G, h G ∧ Put A b s G Y) (fun G => G = D) F

theorem downCons (h : Down A b D M G) (u : Put A b s G F) : Down A b D (s::M) F :=
  ⟨_,h,u⟩

/-- 删尽旧段时，从任意实际写回只需复查正向的首次纯口。 -/
theorem reverseWrite (w : Write A b t) (o : Current A b t.before) (fit : Fit (A.length+1) t.new)
    (empty : t.suffix = Tree.empty) (pure : rest (priceRow A.length b) t.fee = [] →
      pureTop A.length b t.new ≠ some t.fee) : Put A b t.fee (t.result A.length) t.before := by
  have y : t.result A.length = t.new := by
    rw [Patch.result,empty];exact cols_inj (List.append_nil _)
  rw [y]
  have u := high_result w.key.1 (w.read.formed o.fit.1) (w.read_band o.fit.2) w.close fit.2
  have eq := (highMono (List.prefix_refl _) u).eq_of_length (by
    exact le_antisymm (highMono (List.prefix_refl _) u).length_le (read_high _ _ _ _).1.length_le)
  obtain ⟨g,x,e,f⟩ := w.cover
  refine ⟨⟨w.read.openGate.1,pure⟩,g,x,e,.inr ⟨eq.symm,t.kept,t.trial,w.growth,f,w.introduce,?_⟩⟩
  have tail := w.tail
  rw [empty,show (shift (A.length+1) (t.cut A.length b).length Tree.empty).cols=[] by rfl,List.append_nil] at tail
  rw [Patch.cut] at tail
  split at tail
  · rename_i t0;rw [t0];exact cols_inj tail
  rw [w.read.layout] at tail
  have := congrArg List.length tail;simp at this

theorem blockPut (u : Blocks 0 (n+1) (k+1) R) (v : Blocks 2 (n+1) (k+1) T) :
    Put [] [] (fee (n+3)) (forest R) (forest ([(0,forest [bar 1 1])] :: bar 0 (n+3) :: T)) := by
  obtain ⟨V,y⟩ := existsBlocks 1 (n+1) (k+1)
  obtain ⟨g,x,e⟩ := port_exists (key_fee 0 n)
  refine ⟨?_,g,x,e,.inr ⟨u.high,[[(0,forest [bar 1 1])]],forest V,?_,?_,u.trial y,?_⟩⟩
  · obtain ⟨_,rfl,_⟩ := blocks_step.mp u;exact leafGate _ _
  · obtain ⟨_,rfl,_⟩ := blocks_step.mp u
    exact lt_of_le_of_ne (forest_prefix (List.prefix_append [[(0,forest [bar 1 1])]] _)) (by simp [forest])
  · rw [Protected,u.beta g x e]
    have fixed := leafFixed (x := 0) (A := [[]]) rfl g x e
    have q := beta_fixed g (forest R)
    rw [u.beta g x e] at q
    rw [Protected,q] at fixed;exact fixed
  rw [List.length_nil,leafCrown,List.length_singleton,y.lift (d := 1) v le_rfl];rfl
end R5Z.HistEntry

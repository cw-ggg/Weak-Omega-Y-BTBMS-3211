import R5ZFrontProtect
import R5ZHistEntryFamily
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
namespace R5ZFrontEqualFee.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
open R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistEntry
open R5Z.HistStart.Bare (bar fee)
open R5ZStableManyBT R5ZStableProtectBT
variable {x n k m : ℕ} {A R T : Stack} {b : Column} {D E : Forest} {s : List Key} {L : List Patch}

abbrev leaf (x : ℕ) : Column := [(x,forest [bar (x+1) 1])]
abbrev source (k : ℕ) := forest [leaf 0,bar 0 (k+3)]
abbrev rooted (D : Forest) := forest ([]::D.cols)

/-- 整段全高时原低段为空，排除抑制。 -/
theorem apply_put (f : Formed D) (p : Put A b s D E) : ApplyFee A b s D E := by
  obtain ⟨gate,g,x,y,⟨rfl,keep⟩|⟨high,P,V,lt,cover,intro0,rfl⟩⟩ := p
  · exact .inl ⟨.inr ⟨g,x,y,keep⟩,rfl⟩
  refine .inr ⟨f,gate,g,x,y,?_⟩
  dsimp only
  rw [high,R5Z.HistRun.unpack]
  refine ⟨P,V,Tree.empty,(List.append_nil _).symm,lt,cover,intro0,.inr ⟨?_,(List.append_nil _).symm⟩⟩
  rintro ⟨_,_,e,_⟩;contradiction

/-- 只要每次实写都耗尽原段，首次纯口排除与正向逐笔恢复可由日志本身给出。 -/
theorem reversible (run : execute A b D = some L) (tr : Trace A b D L)
    (all : ∀ t ∈ L, t.result A.length = t.new) : Reversible A b D L := by
  apply to_reversible run
  intro t m
  obtain ⟨w,o,f,u⟩ := tr.each _ m
  have empty := (R5ZFrontProtect.consumed w (all t m)).1
  exact apply_put u.fit.1 (reverseWrite w o f (cols_inj empty) (no_pure_write w f))


theorem idle_put (e : Put A b s D D) (short : top A.length s D.cols ≠ D.cols) : Idle A b s D := by
  obtain ⟨_,g,x,y,⟨_,u⟩|⟨high,_⟩⟩ := e
  · exact .inr ⟨g,x,y,u⟩
  exact (short high).elim

theorem listed_blocks (h : Blocks 0 0 (k+1) R) (f : Full 0 k L) (tr : Trace [] [] (forest R) L) :
    Listed [] [] (forest R) L (menu 0 (finalBody 0 (forest R) L)) := by
  refine ⟨fun _ m => seen_menu tr m (R5ZFrontProtect.block_source h f tr m),?_⟩
  have last : finalBody 0 (forest R) L = source k := by rw [lastBody h f tr,Nat.zero_add]
  intro s m off
  have maxFee (t : Patch) (a : t ∈ L) : t.fee ≤ fee (k+3) := by
    obtain ⟨j,_,l,e,_⟩ := f.2.1 t a
    rw [e];exact (strictMono_nat_of_lt_succ Bare.gt).monotone (by omega)
  rw [last,source,sourceMenu] at m
  rcases m with rfl|⟨j,l,rfl⟩
  · rw [List.length_nil,lastStamp (fun t a => (maxFee t a).trans (leafBig _).le),last]
    apply idle_put (leafKeep k).1
    have stop : test 0 [relKey 1 (forest [bar 1 1])] 1 (leaf 0) = false := by decide
    simp [top,spanHigh,forest,Tree.cols,stop]
  have eq : j = k := by
    by_contra ne
    obtain ⟨t,u,e,_⟩ := f.2.2 j (by omega) (by omega)
    exact off t u e
  subst j
  rw [List.length_nil,lastStamp maxFee,last]
  apply idle_put (leafKeep k).2
  have p := (Blocks.draw (n:=k) (k:=0) (R:=[]) (T:=[]) rfl rfl).first
  change top 0 _ (source k).cols ≠ _
  rw [show top 0 (fee (k+3)) (source k).cols = [leaf 0] from p.symm];simp [forest,Tree.cols]

/-- 末表的静态菜单来自原件。实写回执给出每一个正向动作，多出的两门按实时时点判定。 -/
theorem descend (h : Blocks 0 0 (k+1) R) (f : Full 0 k L) (tr : Trace [] [] (forest R) L)
    (run : execute [] [] (forest R) = some L) :
    Descend [] [] (source k) (menu 0 (source k)) (forest R) := by
  have all : ∀ t ∈ L, t.result 0 = t.new := by
    intro t m;obtain ⟨_,_,_,w⟩ := f.2.1 t m;exact w.2.2.1
  have res := expand (reversible run tr all) (strict_log tr) (menu_order _ _) (listed_blocks h f tr)
  rw [List.length_nil,lastBody h f tr,Nat.zero_add] at res;exact res

end R5ZFrontEqualFee.History

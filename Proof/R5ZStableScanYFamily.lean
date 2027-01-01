import R5ZStableScanYRead
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableScanY
open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces R5Z.Failure R5Z.Outer R5Z.Failure.FeeStar
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {w : Letter.Word} {x d : ℕ}

/-- 仅在读出的树域上解释。按首费里双宿主数和普通单位数恢复根数。 -/
def digit (t : YTree) : Option ℕ := do
  let (_,cs,_) ← join t
  let (_,price) ← cs.head?
  let u := count price
  return if u.2 = 0 then 8 else u.1 + 9

theorem root_digit (a : Input s) (v : Forest.Relative.Readable (code s) Forest.original)
    (r : Seen s x) {t : YTree} (run : child s.val x = some t) : digit t = some (num s.val x) := by
  simp only [child,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨u,g,p,_,rfl⟩ := run
  rw [digit,(split_back _ _ _).2,(amount_spec a r.root v g).2.1]
  change some (if (count (up u)).2 = 0 then 8 else (count (up u)).1+9) = _
  rw [count_up]

def line (d : ℕ) : Y := [4,d+9]
def tower (d : ℕ) : YTree := .mk (.odd 0 [(0,up (d,1))] []) empty

theorem line_ok (d : ℕ) : yFace.Fin (line d) ∧ stable (line d) = true := by
  have sh : Letter.Double (line d) := ⟨_,rfl,by simp⟩
  obtain ⟨s,e,_⟩ := R5ZRenameY.expr sh
  have m : RealHead (line d) := by
    refine ⟨⟨sh,s,e,?_⟩,_,rfl,by intro a k;simp at k;omega⟩
    intro i d j l t
    have := t.start;have := t.width
    have k := t.bound_end;rw [code_n,len,e] at k;change j+d < 4 at k;omega
  refine ⟨⟨m,?_⟩,(candidate m).mpr ?_⟩
  · intro z t
    change z ∈ supportLeaves [4,d+9] at t
    have a : owner [1,2,4] (d+9) = some 4 := by simp [owner]
    have n : names [4,d+9] = [] := by
      rw [names,at_four,List.length_singleton,sweep_cons,a]
      simp only [if_neg (show ¬d+9 ≤ R5ZZoneYRun.limit false 4 by change ¬d+9 ≤ 5;omega)]
      rfl
    rw [supportLeaves,n] at t
    exact (List.not_mem_nil t).elim
  · change Outer.Y.Candidate [d+9]
    have y : Outer.Y.delta Outer.Y.initial (d+9) = d+9-4 := by
      simp [Outer.Y.delta,Outer.Y.hidden,Outer.Y.initial,Outer.Y.owner_cons]
    simp [Outer.Y.Candidate,Outer.Y.good,y]

theorem line_read (d : ℕ) : read (line d) = some [tower d] := by
  have z : symbol (fullHead (line d)) 4 = [] := by
    unfold symbol
    have n (i) : pick (fullHead (line d)) 4 i = none := by
      rw [pick,cell,if_neg (by change ¬4 < 4;decide)];rfl
    simp [n,show List.range 4 = [0,1,2,3] from rfl]
  have k : full (fullHead (line d)) 3 = false := by
    rw [full,z];simp [copyRow]
  have q : copies (fullHead (line d)) (copyRow 3) 4 4 = ([],4) := by
    change (if symbol (fullHead (line d)) 4 = copyRow 3 then
      let p := copies (fullHead (line d)) (copyRow 3) 3 (ystop (fullHead (line d)) 4)
      ((4,ystop (fullHead (line d)) 4)::p.1,p.2) else ([],4)) = _
    rw [z,if_neg (by decide : ([] : Symbol) ≠ copyRow 3)]
  have b : num (fullHead (line d)) 3 = d+9 := rfl
  have o : outerStop (fullHead (line d)) 3 = 4 := by
    rw [outerStop,b,if_neg (by omega),if_neg (by simp [k])];exact congrArg Prod.snd q
  have j : segments (fullHead (line d)) 3 = [] := congrArg Prod.fst q
  have g : ystop (fullHead (line d)) 3 = 4 := rfl
  have l : lower (fullHead (line d)) 3 = some empty := by rw [lower,o,g,if_pos rfl]
  have a : amount (fullHead (line d)) 3 = some (d,1) := by
    rw [amount,simple,k,j,b,o,g];simp
  have v : visibleRoots (line d) = [3] := by
    obtain ⟨_,_,_,_,h,_,_⟩ := first_layer (line_ok d).1 (line_ok d).2
    change ([3].filter (fun x => !(omitRoot (line d) x))).head? = _ at h
    change ([3].filter (fun x => !(omitRoot (line d) x))) = _
    rw [List.filter_cons] at h ⊢
    split at h <;> simp_all only [ite_true,List.filter_nil,List.head?_nil,reduceCtorEq]
  rw [read,v,List.mapM_cons,child,a]
  simp only [Option.bind_eq_bind,Option.bind_some,l];rfl

def recover (t : YTree) : Option Y := (digit t).map (fun n => [4,n])

theorem line_back (d : ℕ) : (read (line d)).bind (fun ts => ts.head?.bind recover) = some (line d) := by
  rw [line_read]
  change some [4,if (count (up (d,1))).2 = 0 then 8 else (count (up (d,1))).1+9] = _
  rw [count_up];rfl

theorem line_injective : Function.Injective (fun d => read (line d)) := by
  intro i j e
  have k := line_back i
  rw [show read (line i) = read (line j) from e,line_back] at k
  simpa [line] using k.symm
end R5ZStableScanY
